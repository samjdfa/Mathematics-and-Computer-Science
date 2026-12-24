/-
The machine model (M-03, manuscript §2, first paragraph).

"Fix an optimal computer for plain binary programs.  The plain conditional
Kolmogorov complexity `C(b | v)` is the length in bits of a shortest program that
prints `b` with auxiliary input `v`.  The computer knows where its program ends.
It can simulate any fixed computable decoding rule with a constant overhead in
program length, and its running time is unrestricted."

The optimal computer is not constructed here; it is a structure whose field
`simulate` is exactly the stated simulation property.  All lemmas hold for every
such computer, with constants that may depend on the computer and on the rule.

STATUS: UNCHECKED — this file has not been compiled (the session has no shell).
-/
import Mathlib

namespace ConditionalKolmogorov

/-- Programs, auxiliary inputs and outputs are binary strings. -/
abbrev Str : Type := List Bool

/-- The plain conditional complexity of `b` given `v` for a computer `run`. -/
noncomputable def C (run : Str → Str → Option Str) (b v : Str) : ℕ :=
  sInf {n | ∃ p : Str, p.length = n ∧ run p v = some b}

lemma C_le {run : Str → Str → Option Str} {b v : Str} (p : Str) (h : run p v = some b) :
    C run b v ≤ p.length :=
  Nat.sInf_le ⟨p, rfl, h⟩

/-- A shortest program exists whenever some program exists. -/
lemma exists_program {run : Str → Str → Option Str} {b v : Str} (h : ∃ p, run p v = some b) :
    ∃ p : Str, run p v = some b ∧ p.length = C run b v := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨-, ⟨p', hp', hr⟩⟩ := Nat.sInf_mem (s := {n | ∃ p : Str, p.length = n ∧ run p v = some b})
    ⟨p.length, ⟨p, rfl, hp⟩⟩
  exact ⟨p', hr, hp'⟩

/-- An optimal plain computer: it simulates every computable decoding rule with a
constant overhead in program length. -/
structure OptimalComputer : Type where
  /-- The computer: `run p v` is the output of program `p` with auxiliary input `v`. -/
  run : Str → Str → Option Str
  /-- Simulation with constant overhead. -/
  simulate : ∀ d : Str → Str → Option Str, Computable₂ d → ∃ c : ℕ,
    ∀ (p v b : Str), d p v = some b → ∃ p' : Str, run p' v = some b ∧ p'.length ≤ p.length + c

lemma C_le_of_rule {U : OptimalComputer} {d : Str → Str → Option Str} (hd : Computable₂ d)
    {p v b : Str} (h : d p v = some b) : ∃ c : ℕ, C U.run b v ≤ p.length + c := by
  obtain ⟨c, hc⟩ := U.simulate d hd
  obtain ⟨p', hp', hlen⟩ := hc p v b h
  exact ⟨c, le_trans (C_le p' hp') hlen⟩

/-- **Literal description.**  `C(b | v) ≤ |b| + c`. -/
lemma C_le_length (U : OptimalComputer) (b v : Str) : ∃ c : ℕ, C U.run b v ≤ b.length + c := by
  refine C_le_of_rule (d := fun p _ => some p) (by computability) (p := b) (v := v) ?_
  rfl

/-- **The envelope effect** (manuscript §1).  "If a string starts with these eight
bits, a program describing it to this reader can skip the first eight bits and
give the rest literally.  The program reads the missing prefix from the list of
envelope numbers."  Here the reader's auxiliary input contains its name as a bit
string. -/
lemma C_le_of_name_prefix (U : OptimalComputer) (B name rest : Str) (h : B = name ++ rest) :
    ∃ c : ℕ, C U.run B name ≤ rest.length + c := by
  refine C_le_of_rule (d := fun p v => some (v ++ p)) (by computability) (p := rest)
    (v := name) ?_
  rw [h]

/-- In block form: a target of `M` bits whose first `q` bits are the reader's name
has complexity at most `M − q + c` given that name. -/
lemma C_le_of_name_prefix' (U : OptimalComputer) (B name : Str) (hq : name.length = q)
    (hM : B.length = M) (h : B.take q = name) : ∃ c : ℕ, C U.run B name ≤ M - q + c := by
  obtain ⟨rest, hrest⟩ := List.exists_eq_append_of_take h
  obtain ⟨c, hc⟩ := C_le_of_name_prefix U B name rest hrest
  refine ⟨c, ?_⟩
  have hlen := List.length_append name rest
  rw [← hrest, hM, hq] at hlen
  omega

/-- UNCHECKED. A computable translation of auxiliary strings costs a single
constant, uniformly over the translated views and all targets. -/
theorem C_le_of_translate_view (U V : OptimalComputer) (hV : Computable₂ V.run)
    (translate : Str → Str) (htranslate : Computable translate) :
    ∃ c : ℕ, ∀ b v, C U.run b v ≤ C V.run b (translate v) + c := by
  have hdec : Computable₂ (fun p v => V.run p (translate v)) := by
    exact hV.comp Computable.fst (htranslate.comp Computable.snd)
  obtain ⟨c, hc⟩ := U.simulate _ hdec
  obtain ⟨_, hliteral⟩ := V.simulate (fun p _ => some p) (by computability)
  refine ⟨c, fun b v => ?_⟩
  obtain ⟨p₀, hp₀, _⟩ := hliteral b (translate v) b rfl
  obtain ⟨p, hp, hmin⟩ := exists_program ⟨p₀, hp₀⟩
  obtain ⟨p', hp', hlen⟩ := hc p v b hp
  exact (C_le p' hp').trans (by simpa only [hmin] using hlen)

/-- UNCHECKED. Computably intertranslatable view encodings have uniformly
bounded complexity difference on every view where the round trip is exact. -/
theorem C_view_invariance (U : OptimalComputer) (hU : Computable₂ U.run)
    (encode decode : Str → Str) (he : Computable encode) (hd : Computable decode) :
    ∃ c : ℕ, ∀ b v, decode (encode v) = v →
      |(C U.run b (encode v) : ℤ) - (C U.run b v : ℤ)| ≤ c := by
  obtain ⟨c₁, h₁⟩ := C_le_of_translate_view U U hU encode he
  obtain ⟨c₂, h₂⟩ := C_le_of_translate_view U U hU decode hd
  refine ⟨max c₁ c₂, fun b v hv => ?_⟩
  have hforward := h₁ b v
  have hback := h₂ b (encode v)
  rw [hv] at hback
  have hmax₁ : c₁ ≤ max c₁ c₂ := le_max_left _ _
  have hmax₂ : c₂ ≤ max c₁ c₂ := le_max_right _ _
  rw [abs_le]
  omega

end ConditionalKolmogorov
