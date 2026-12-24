/-
Names that spell target bits (M-03, §5: Proposition `prop:names`, first estimate
eq. `names`; the lower bounds of Theorem `thm:cardinality`).

"Choose the name spelling the first `b` target bits.  With that name a program
needs only the remaining `M − b` bits and a fixed interpreter.  At the empty
view, which is fixed before the draw, fewer than `2^{M−u}` targets have a
program shorter than `M − u`.  ...  Subtraction gives (eq. names)."

"One fixed decoder must recover the word, including its length, from `q`, `L`
and its name."

A name is a subset of `[q]`; its view is its membership string.  The spelling
need not be literal: `C_le_of_decodable_prefix` requires only that one fixed
computable rule recovers the prefix from the view.  For the full catalogue the
view spells the prefix itself (`exists_name_full`); for the fixed-size
catalogues the names exist as soon as `2^b ≤ C(q,k)` (`exists_spelling_size_k`),
and the computable decoder is a hypothesis (the lexicographic numbering
provides one; its computability is not formalised here).

STATUS: UNCHECKED — this file has not been compiled (the session has no shell).
-/
import Mathlib
import ConditionalKolmogorov.Counting
import ConditionalKolmogorov.Envelope

namespace ConditionalKolmogorov

open scoped Classical

/-! ### Tapes and views -/

/-- The string spelled by a `b`-bit tape. -/
def tape {b : ℕ} (x : Fin b → Bool) : Str := List.finRange b |>.map x

lemma length_tape {b : ℕ} (x : Fin b → Bool) : (tape x).length = b := by
  simp [tape]

/-- A tape that agrees with a string on its first `q` bits spells the prefix. -/
lemma tape_eq_take (q : ℕ) (B : Str) (hq : q ≤ B.length) (x : Fin q → Bool)
    (hx : ∀ j : Fin q, x j = B[(j : ℕ)]'(lt_of_lt_of_le j.isLt hq)) : tape x = B.take q := by
  induction q generalizing B with
  | zero => rfl
  | succ q ih =>
      cases B with
      | nil => simp at hq
      | cons a B' =>
          have hq' : q ≤ B'.length := Nat.succ_le_succ_iff.mp hq
          have h0 : x ⟨0, Nat.succ_pos q⟩ = a := hx ⟨0, Nat.succ_pos q⟩
          have hx' : ∀ j : Fin q, x (Fin.succ j) = B'[(j : ℕ)]'(lt_of_lt_of_le j.isLt hq') := by
            intro j
            have h := hx (Fin.succ j)
            simp only [Fin.val_succ, List.getElem_cons_succ] at h
            exact h
          have ht : tape x = x ⟨0, Nat.succ_pos q⟩ :: tape (fun j => x (Fin.succ j)) := by
            simp [tape, List.finRange_succ]
          show tape x = (a :: B').take (q + 1)
          rw [List.take_succ_cons, ht, h0]
          exact congrArg _ (ih B' hq' _ hx')

/-- The view of a name: its membership string. -/
def view (q : ℕ) (A : Finset (Fin q)) : Str := tape (fun j : Fin q => decide (j ∈ A))

lemma length_view (q : ℕ) (A : Finset (Fin q)) : (view q A).length = q := length_tape _

/-! ### The estimate for one target -/

/-- The name of the view need not spell the prefix literally: it suffices that
one fixed computable rule recovers the prefix from the view. -/
lemma C_le_of_decodable_prefix (U : OptimalComputer) (dec : Str → Str) (hdec : Computable dec)
    {B w : Str} {b : ℕ} (h : dec w = B.take b) :
    ∃ c : ℕ, C U.run B w ≤ B.length - b + c := by
  obtain ⟨c, hc⟩ := C_le_of_rule (d := fun p w => some (dec w ++ p)) (by computability)
    (p := B.drop b) (v := w) (by simp only [h, List.take_append_drop])
  rw [List.length_drop] at hc
  exact ⟨c, hc⟩

/-- **Proposition `prop:names`, eq. `names`, for one target.**  If a fixed computable rule
recovers the first `b` bits of the target from its view, the view saves `b − c` bits; unless
the target has complexity below `M − u` at the fixed view `v0`, it saves at least `b − u − c`. -/
theorem saving_of_name (U : OptimalComputer) (dec : Str → Str) (hdec : Computable dec)
    {B w v0 : Str} {b M u : ℕ} (hM : B.length = M) (h : dec w = B.take b)
    (hu : M - u ≤ C U.run B v0) :
    ∃ c : ℕ, (b : ℤ) - u - c ≤ (C U.run B v0 : ℤ) - (C U.run B w) := by
  obtain ⟨c, hc⟩ := C_le_of_decodable_prefix U dec hdec h
  rw [hM] at hc
  exact ⟨c, by omega⟩

/-- **Counting the exceptions.**  Among the `2^M` targets of length `M`, fewer than `2^{M−u}`
(that is, a `2^{-u}` fraction) have a program shorter than `M − u` at the view `v0`. -/
theorem few_fail (U : OptimalComputer) (v0 : Str) (M u : ℕ) :
    ({B : Str | B.length = M ∧ C U.run B v0 < M - u} : Set Str).ncard < 2 ^ (M - u) := by
  have hsub : {B : Str | B.length = M ∧ C U.run B v0 < M - u} ⊆
      {b : Str | C U.run b v0 < M - u} := fun B ⟨-, hB⟩ => hB
  exact lt_of_le_of_lt (Set.ncard_le_ncard hsub (Set.toFinite _))
    (card_low_complexity U v0 (M - u))

/-! ### The full catalogue -/

/-- **Every `q`-bit prefix is spelled by a name of the full catalogue**: the name whose
membership string is the prefix. -/
lemma exists_name_full (q : ℕ) (B : Str) (hq : q ≤ B.length) :
    ∃ A : Finset (Fin q), view q A = B.take q := by
  obtain ⟨A, hA⟩ := exists_name (fun i : Fin q => B[(i : ℕ)]'(lt_of_lt_of_le i.isLt hq))
  refine ⟨A, ?_⟩
  calc view q A = tape (fun i : Fin q => B[(i : ℕ)]'(lt_of_lt_of_le i.isLt hq)) := by
        apply List.map_congr_left
        intro j _
        exact (hA j).symm
    _ = B.take q := tape_eq_take q B hq _ (fun j => rfl)

/-- **Theorem `thm:cardinality`, lower bound; full catalogue.**  Take `b = q` (there are
`2^q` names).  Unless the target is one of the fewer than `2^{M−u}` exceptions of `few_fail`,
some name of the full catalogue saves at least `q − u − c` bits of it. -/
theorem exists_saving_name_full (U : OptimalComputer) (q M u : ℕ) (B : Str) (hM : B.length = M)
    (hqM : q ≤ M) (v0 : Str) (hu : M - u ≤ C U.run B v0) :
    ∃ (c : ℕ) (A : Finset (Fin q)), (view q A).length = q ∧
      C U.run B (view q A) ≤ M - q + c ∧
      (q : ℤ) - u - c ≤ (C U.run B v0 : ℤ) - (C U.run B (view q A)) := by
  have hq : q ≤ B.length := by rw [hM]; exact hqM
  obtain ⟨A, hA⟩ := exists_name_full q B hq
  obtain ⟨c, hc⟩ := C_le_of_name_prefix U B (B.take q) (B.drop q) (List.take_append_drop B q)
  have hlen : (B.drop q).length = M - q := by rw [List.length_drop, hM]
  rw [hlen] at hc
  refine ⟨c, A, length_view q A, ?_, ?_⟩
  · rw [hA]
    exact hc
  · rw [hA]
    omega

/-! ### Fixed-size catalogues -/

/-- **Names for the fixed-size catalogue.**  If `2^b ≤ C(q,k)`, there are `2^b` distinct
names of size `k`, one for each `b`-bit word. -/
theorem exists_spelling_size_k (q k b : ℕ) (hb : 2 ^ b ≤ q.choose k) :
    ∃ f : (Fin b → Bool) → Finset (Fin q), Function.Injective f ∧ ∀ x, (f x).card = k := by
  have hcard : ((Finset.univ.powersetCard k : Finset (Finset (Fin q)))).card = q.choose k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (2 ^ b) (Finset.univ.powersetCard k)
    (by rw [hcard]; exact hb)
  let e : (Fin b → Bool) ≃ Fin T.card :=
    ((Fintype.equivFin (Fin b → Bool)).trans (finCongr (card_tapes b))).trans (finCongr hTc.symm)
  let f : (Fin b → Bool) → Finset (Fin q) :=
    fun x => ((T.equivFin.symm (e x) : ↥T) : Finset (Fin q))
  have hf : Function.Injective f := by
    intro x x' hxx
    apply e.injective
    apply T.equivFin.symm.injective
    exact Subtype.ext hxx
  refine ⟨f, hf, fun x => ?_⟩
  exact (Finset.mem_powersetCard.mp (hTS (T.equivFin.symm (e x)).2)).2

/-- **Theorem `thm:cardinality`, lower bound; fixed-size catalogue.**  Suppose `2^b ≤ C(q,k)`,
the names `A x` of size `k` are indexed by the `b`-bit words, and a fixed computable decoder
recovers the word `x` from the view of `A x`.  Unless the target is one of the exceptions of
`few_fail`, some size-`k` name saves at least `b − u − c` bits of it. -/
theorem exists_saving_name_size_k (U : OptimalComputer) (q k b u : ℕ) (B : Str)
    (hbM : b ≤ B.length) (names : (Fin b → Bool) → Finset (Fin q))
    (hsize : ∀ x, (names x).card = k) (dec : Str → Str) (hdec : Computable dec)
    (hspell : ∀ x, dec (view q (names x)) = tape x) (v0 : Str)
    (hu : B.length - u ≤ C U.run B v0) :
    ∃ (c : ℕ) (A : Finset (Fin q)), A.card = k ∧
      C U.run B (view q A) ≤ B.length - b + c ∧
      (b : ℤ) - u - c ≤ (C U.run B v0 : ℤ) - (C U.run B (view q A)) := by
  have hx : tape (fun i : Fin b => B[(i : ℕ)]'(lt_of_lt_of_le i.isLt hbM)) = B.take b :=
    tape_eq_take b B hbM _ (fun j => rfl)
  have hdec' : dec (view q (names (fun i : Fin b => B[(i : ℕ)]'(lt_of_lt_of_le i.isLt hbM)))) =
      B.take b := by rw [hspell _, hx]
  obtain ⟨c, hc⟩ := C_le_of_decodable_prefix U dec hdec hdec'
  obtain ⟨c', hsaving⟩ := saving_of_name U dec hdec rfl hdec' hu
  refine ⟨max c c', names (fun i : Fin b => B[(i : ℕ)]'(lt_of_lt_of_le i.isLt hbM)), hsize _, ?_, ?_⟩
  · calc C U.run B (view q (names (fun i : Fin b => B[(i : ℕ)]'(lt_of_lt_of_le i.isLt hbM)))) =
          B.length - b + c := hc
      _ ≤ B.length - b + max c c' := by omega
  · calc (b : ℤ) - u - max c c' ≤ (b : ℤ) - u - c' := by omega
      _ ≤ (C U.run B v0 : ℤ) -
          (C U.run B (view q (names (fun i : Fin b => B[(i : ℕ)]'(lt_of_lt_of_le i.isLt hbM))))) :=
        hsaving

/-- UNCHECKED. A fixed prefix decoder gives one overhead for all targets,
view strings, and prefix lengths. -/
theorem C_le_of_decodable_prefix_uniform (U : OptimalComputer)
    (dec : Str → Str) (hdec : Computable dec) :
    ∃ c : ℕ, ∀ (B w : Str) (b : ℕ), dec w = B.take b →
      C U.run B w ≤ B.length - b + c := by
  obtain ⟨c, hc⟩ := U.simulate (fun p w => some (dec w ++ p)) (by computability)
  refine ⟨c, fun B w b h => ?_⟩
  obtain ⟨p, hp, hlen⟩ := hc (B.drop b) w B (by rw [h, List.take_append_drop])
  rw [List.length_drop] at hlen
  exact (C_le p hp).trans hlen

/-- UNCHECKED. The full-catalogue saving in thm:cardinality has one constant
uniform in the dimensions and all targets. -/
theorem full_catalogue_saving_uniform (U : OptimalComputer) :
    ∃ c : ℕ, ∀ q u (B v₀ : Str), q ≤ B.length →
      B.length - u ≤ C U.run B v₀ →
      ∃ A : Finset (Fin q),
        (q : ℤ) - u - c ≤ (C U.run B v₀ : ℤ) - C U.run B (view q A) := by
  obtain ⟨c, hc⟩ := C_le_of_decodable_prefix_uniform U id (by computability)
  refine ⟨c, fun q u B v₀ hq hu => ?_⟩
  obtain ⟨A, hA⟩ := exists_name_full q B hq
  have hdesc := hc B (view q A) q hA
  exact ⟨A, by omega⟩

end ConditionalKolmogorov
