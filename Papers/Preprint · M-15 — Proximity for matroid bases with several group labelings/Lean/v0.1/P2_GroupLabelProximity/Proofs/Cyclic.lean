import Mathlib
import P2_GroupLabelProximity.Proofs.SpanTest
import P2_GroupLabelProximity.Proofs.Sharpness

namespace BasisExchange.P2

open Finset

/-- The smallest power of two strictly above a positive integer is at
most twice that integer. -/
theorem small_power_two (q : ℕ) (hq : 0 < q) :
    ∃ k : ℕ, 0 < k ∧ q < 2 ^ k ∧ 2 ^ k ≤ 2 * q := by
  classical
  have possible : ∃ k : ℕ, q < 2 ^ k := by
    refine ⟨q + 1, ?_⟩
    have growth (n : ℕ) : n < 2 ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        have pos : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
        omega
    exact (Nat.lt_succ_self q).trans (growth (q + 1))
  let k := Nat.find possible
  have upper : q < 2 ^ k := Nat.find_spec possible
  have kpos : 0 < k := by
    by_contra! h
    have eq : k = 0 := by omega
    rw [eq, pow_zero] at upper
    omega
  have below : 2 ^ (k - 1) ≤ q := by
    by_contra! h
    have min : k ≤ k - 1 := Nat.find_min' possible h
    omega
  have half : 2 ^ k = 2 * 2 ^ (k - 1) := by
    calc
      _ = 2 ^ ((k - 1) + 1) := by congr 1; omega
      _ = _ := by rw [pow_succ, Nat.mul_comm]
  exact ⟨k, kpos, upper, by rw [half]; exact Nat.mul_le_mul_left _ below⟩

/-- The final step of the out-of-rational-span case of Theorem 5.2:
reduce the separating integral form modulo a small power of two. -/
theorem small_cyclic_separator {E : Type} {L : Submodule ℤ (E → ℤ)} {v : E → ℤ}
    (φ : (E → ℤ) →+ ℤ) (annihilates : ∀ x ∈ L, φ x = 0)
    (nonzero : φ v ≠ 0) (D : ℕ) (detBound : (φ v).natAbs ≤ D) :
    ∃ k : ℕ, 0 < k ∧ 2 ^ k ≤ 2 * D ∧
      ∃ map : (E → ℤ) →+ ZMod (2 ^ k), (∀ x ∈ L, map x = 0) ∧ map v ≠ 0 := by
  have pos : 0 < (φ v).natAbs := Int.natAbs_pos.mpr nonzero
  obtain ⟨k, hk, qlt, ub⟩ := small_power_two _ pos
  let m := (2 : ℕ) ^ k
  haveI : NeZero m := ⟨pow_ne_zero _ (by decide)⟩
  let map : (E → ℤ) →+ ZMod m := (Int.castAddHom (ZMod m)).comp φ
  refine ⟨k, hk, ub.trans (Nat.mul_le_mul_left _ detBound), map, ?_, ?_⟩
  · intro x hx
    change ((φ x : ℤ) : ZMod m) = 0
    simp [annihilates x hx]
  · intro eq
    have intZero : ((φ v : ℤ) : ZMod m) = 0 := eq
    have hdiv : (m : ℤ) ∣ φ v := by
      first | exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp intZero | exact?
    obtain ⟨a, ha⟩ := hdiv
    have ne : a ≠ 0 := by
      intro h
      exact nonzero (by simp [ha, h])
    have apos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ne
    have bound : m ≤ (φ v).natAbs := by
      rw [ha, Int.natAbs_mul, Int.natAbs_natCast]
      simpa using Nat.mul_le_mul_left m apos
    exact (not_lt_of_ge bound) qlt

variable {E : Type} [DecidableEq E]

def cyclicLabels (k : ℕ) (A : Finset E) (e : E) (i : Fin k) : ZMod (2 ^ (i.val + 1)) :=
  if e ∈ A then 1 else 0

def cyclicForbidden (k : ℕ) (i : Fin k) : ZMod (2 ^ (i.val + 1)) := (2 ^ i.val : ℕ)

theorem cyclic_label_sum (k : ℕ) (A T : Finset E) (i : Fin k) :
    (∑ e ∈ T, cyclicLabels k A e i) = ((T ∩ A).card : ZMod (2 ^ (i.val + 1))) := by
  classical
  unfold cyclicLabels
  rw [← sum_filter]
  have eq : T.filter (fun e => e ∈ A) = T ∩ A := by ext e; simp
  simp [eq]

theorem cyclicLabels_avoid_iff (k : ℕ) (A T : Finset E) :
    (∀ i : Fin k, (∑ e ∈ T, cyclicLabels k A e i) ≠ cyclicForbidden k i) ↔
      CyclicFeasible k A T := by
  classical
  have atIndex (i : Fin k) :
      (∑ e ∈ T, cyclicLabels k A e i) = cyclicForbidden k i ↔
        (T ∩ A).card % (2 ^ (i.val + 1)) = 2 ^ i.val := by
    haveI : NeZero ((2 : ℕ) ^ (i.val + 1)) := ⟨pow_ne_zero _ (by decide)⟩
    have lt : (2 : ℕ) ^ i.val < 2 ^ (i.val + 1) := by
      rw [pow_succ]
      have h : 0 < (2 : ℕ) ^ i.val := pow_pos (by decide) _
      omega
    rw [cyclic_label_sum, cyclicForbidden]
    constructor
    · intro h
      have v := congrArg ZMod.val h
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt lt] using v
    · intro h
      apply ZMod.val_injective _
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt lt] using h
  constructor
  · intro avoids i hi hit
    exact avoids ⟨i, hi⟩ ((atIndex ⟨i, hi⟩).mpr hit)
  · intro avoids i hit
    exact avoids i.val i.isLt ((atIndex i).mp hit)

/-- The residue witness of §1 realized by actual cyclic group labels on
the rank-2^k-1 uniform bases. -/
theorem cyclic_uniform_feasibility {M : Matroid E} (k : ℕ) (A B : Finset E)
    (disj : Disjoint A B) (hA : A.card = 2 ^ k - 1) (hB : B.card = 2 ^ k - 1)
    (uniform : ∀ T : Finset E, M.IsBase (T : Set E) ↔
      T ⊆ A ∪ B ∧ T.card = 2 ^ k - 1) :
    M.IsBase (A : Set E) ∧
      Feasible M univ (cyclicLabels k A) (cyclicForbidden k) B ∧
      (∀ T, Feasible M univ (cyclicLabels k A) (cyclicForbidden k) T → T = B) ∧
      (A \ B).card = 2 ^ k - 1 := by
  obtain ⟨distance, ok, only⟩ := uniform_example k A B disj hA hB
  refine ⟨(uniform A).mpr ⟨subset_union_left, hA⟩,
    ⟨(uniform B).mpr ⟨subset_union_right, hB⟩, ?_⟩, ?_, distance⟩
  · exact fun i _ => (cyclicLabels_avoid_iff k A B).mpr ok i
  · intro T ht
    obtain ⟨sub, size⟩ := (uniform T).mp ht.1
    exact only T sub size ((cyclicLabels_avoid_iff k A T).mp (fun i => ht.2 i (mem_univ _)))

end BasisExchange.P2
