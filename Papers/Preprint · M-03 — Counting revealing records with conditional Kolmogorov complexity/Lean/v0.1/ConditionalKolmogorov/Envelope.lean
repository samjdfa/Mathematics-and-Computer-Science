/-
The envelope example (M-03, manuscript §1, first two paragraphs).

"For a set of envelopes fixed in advance, the chance that its membership bits
match a uniform eight-bit prefix is one in 256.  Now require a comparison to work
for *every* subset on the same draw.  Whatever the first eight bits turn out to
be, one of the subsets spells precisely that prefix."

The uniform law is modelled by counting: the tape set is `Fin q → Bool`, and a
name is a bit string of length `q` (the membership indicator of the set).

STATUS: UNCHECKED — this file has not been compiled (the session has no shell).
-/
import Mathlib
import ConditionalKolmogorov.Model

namespace ConditionalKolmogorov

/-- Uniform tapes of length `q`: there are `2^q` of them. -/
lemma card_tapes (q : ℕ) : Fintype.card (Fin q → Bool) = 2 ^ q := by
  classical
  simp only [Fintype.card_fun, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- **One in `2^q`.**  For a name fixed in advance, exactly one uniform `q`-bit
tape equals it, so the chance of a match is `1 / 2^q` (`1/256` for `q = 8`). -/
lemma chance_eq (q : ℕ) (name : Fin q → Bool) :
    ((univ.filter fun r : Fin q → Bool => r = name).card : ℚ) /
        Fintype.card (Fin q → Bool) = 1 / (2 ^ q : ℚ) := by
  classical
  rw [card_tapes]
  have h1 : (univ.filter fun r : Fin q → Bool => r = name).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨name, ?_⟩
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [h1]
  simp only [Nat.cast_one, Nat.cast_pow]

/-- **Every prefix is spelled by some set.**  Whatever the `q` bits turn out to
be, one of the subsets spells precisely that prefix: the set of positions where
the prefix is `1`. -/
lemma exists_name (b : Fin q → Bool) :
    ∃ A : Finset (Fin q), ∀ j : Fin q, decide (j ∈ A) = b j := by
  refine ⟨Finset.univ.filter fun j => b j = true, fun j => ?_⟩
  by_cases hb : b j = true
  · rw [hb, decide_eq_true (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hb⟩)]
  · rw [decide_eq_false (fun h => hb (Finset.mem_filter.mp h).2)]
    exact (Bool.not_eq_true.mp hb).symm

/-- In the notation of the envelope paragraph: a string whose first `q` bits are
the name `b` is `b ++ rest`. -/
lemma take_name (b rest : List Bool) (hb : b.length = q) :
    (b ++ rest).take q = b := List.take_append (le_of_eq hb)

end ConditionalKolmogorov
