import Mathlib.Data.Finset.Card

/-! P2, §1. The finite cyclic lower-bound example in residue notation.
The uniform bases are exactly the subsets of the prescribed cardinality. -/
namespace BasisExchange.P2

/-- Coordinate i starts at zero and represents reduction modulo 2^(i+1). -/
theorem forbidden_residue {k n : ℕ} (pos : 0 < n) (lt : n < 2 ^ k) :
    ∃ i < k, n % 2^(i+1) = 2^i := by
  induction k generalizing n with
  | zero => simp at lt; omega
  | succ k ih =>
    rw [Nat.pow_succ] at lt
    rcases lt_trichotomy n (2^k) with h|h|h
    · obtain ⟨i,hi,he⟩ := ih pos h
      exact ⟨i,Nat.lt_succ_of_lt hi,he⟩
    · subst n
      exact ⟨k,Nat.lt_succ_self k,Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; exact lt)⟩
    · obtain ⟨i,hi,he⟩ := ih (n := n - 2^k) (by omega) (by omega)
      refine ⟨i,Nat.lt_succ_of_lt hi,?_⟩
      have div : 2^(i+1) ∣ (2:ℕ)^k := Nat.pow_dvd_pow 2 hi
      have eq : n = (n-2^k) + 2^k := by omega
      obtain ⟨t,ht⟩ := div
      calc
        _ = (n - 2^k + 2^(i+1)*t) % 2^(i+1) := by rw [← ht,← eq]
        _ = _ := by rw [Nat.add_mul_mod_self_left,he]

open Finset
variable {E : Type} [DecidableEq E]

/-- On A give every element value 1, on B give value 0. For a uniform
basis T the integer before reduction is |T ∩ A|. -/
def CyclicFeasible (k : ℕ) (A T : Finset E) : Prop :=
  ∀ i < k, (T ∩ A).card % 2^(i+1) ≠ 2^i

/-- The unique feasible r-subset is B, and it lies at distance r from A. -/
theorem uniform_example (k : ℕ) (A B : Finset E) (hd : Disjoint A B)
    (ha : A.card = 2^k-1) (hb : B.card = 2^k-1) :
    (A \ B).card = 2^k-1 ∧ CyclicFeasible k A B ∧
    ∀ T : Finset E, T ⊆ A ∪ B → T.card = 2^k-1 → CyclicFeasible k A T → T = B := by
  refine ⟨by rwa [sdiff_eq_self_of_disjoint hd],?_,?_⟩
  · intro i _
    rw [disjoint_iff_inter_eq_empty.mp hd.symm,card_empty,Nat.zero_mod]
    exact (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2) (n := i))).symm
  · intro T hT ht ok
    apply eq_of_subset_of_card_le _ (by omega)
    intro x hx
    rcases mem_union.mp (hT hx) with a|b
    · have hpos : 0 < (T ∩ A).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,a⟩⟩
      have hu := card_le_card (inter_subset_right (s₁ := T) (s₂ := A))
      obtain ⟨i,hi,he⟩ := forbidden_residue (k := k) hpos (by omega)
      exact False.elim (ok i hi he)
    · exact b
end BasisExchange.P2
