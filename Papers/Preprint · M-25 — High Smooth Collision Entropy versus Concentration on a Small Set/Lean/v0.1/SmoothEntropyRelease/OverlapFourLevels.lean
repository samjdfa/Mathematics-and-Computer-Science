import SmoothEntropyRelease.SeparatedDecision
import SmoothEntropyRelease.BalancedSampler

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

def residueAllocation {s k : ℕ} (a : Fin k) : ℕ :=
  s/k + if a.val < s%k then 1 else 0

theorem residue_allocation_sum {A : Type*} [AddCommMonoid A] {s k : ℕ} (hk : 0 < k)
    (f : ℕ → A) :
    (∑ i : Fin k, f (residueAllocation (s := s) i)) =
      (s%k) • f (s/k+1) + (k-s%k) • f (s/k) := by
  classical
  let P := ((univ : Finset (Fin k)).filter fun i => i.val < s%k)
  let Q := ((univ : Finset (Fin k)).filter fun i => ¬ i.val < s%k)
  have hp : P.card = s%k := prefix_rank_card (Nat.mod_lt s hk).le
  have hq : Q.card = k-s%k := by
    have h := filter_card_add_filter_neg_card_eq_card
      (s := (univ : Finset (Fin k))) (p := fun i => i.val < s%k)
    change P.card+Q.card = Fintype.card (Fin k) at h
    rw [hp,Fintype.card_fin] at h
    omega
  have he (i : Fin k) :
      f (residueAllocation (s := s) i) =
        (if i.val < s%k then f (s/k+1) else 0) +
          (if ¬ i.val < s%k then f (s/k) else 0) := by
    by_cases h : i.val < s%k <;> simp [residueAllocation,h]
  simp_rw [he,sum_add_distrib,← sum_filter]
  change (∑ _ ∈ P, f (s/k+1)) + (∑ _ ∈ Q, f (s/k)) = _
  simp [hp,hq]

/-- The two-interval sampler's count function evaluates any
separable statistic by four terms, regardless of the alphabet size. -/
theorem balanced_candidate_four_levels {A : Type*} [AddCommMonoid A] {s t k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (f : ℕ → A) :
    (∑ x : Fin (k+l), f (Fintype.card {i : Fin (s+t) //
      balancedTwoGroupSampler hk hl i = x})) =
      (s%k) • f (s/k+1) + (k-s%k) • f (s/k) +
      ((t%l) • f (t/l+1) + (l-t%l) • f (t/l)) := by
  rw [Fin.sum_univ_add]
  simp_rw [balanced_first_group_counts,balanced_second_group_counts]
  exact congrArg₂ HAdd.hAdd (residue_allocation_sum hk f) (residue_allocation_sum hl f)

def clippedFourSum (v : Fin 4 → ℝ) (multiplicity : Fin 4 → ℕ) (l u : ℝ) : ℝ :=
  ∑ i, (multiplicity i : ℝ)*(clip l u (v i))^2

def countLevelExcess (v : Fin 4 → ℝ) (multiplicity : Fin 4 → ℕ) (u : ℝ) : ℝ :=
  ∑ i, (multiplicity i : ℝ)*pos (v i-u)

def countLevelDeficit (v : Fin 4 → ℝ) (multiplicity : Fin 4 → ℕ) (l : ℝ) : ℝ :=
  ∑ i, (multiplicity i : ℝ)*pos (l-v i)

/-- Within any declared interval for the clipping height, the
nonempty upper-level multiplicities give the exact affine slope. -/
theorem countLevelExcess_affine (v : Fin 4 → ℝ) (multiplicity : Fin 4 → ℕ)
    (A : Finset (Fin 4)) {u : ℝ}
    (hA : ∀ i ∈ A, u ≤ v i) (hC : ∀ i ∉ A, v i ≤ u) :
    countLevelExcess v multiplicity u =
      (∑ i ∈ A, (multiplicity i : ℝ)*v i) -
        u*(∑ i ∈ A, (multiplicity i : ℝ)) := by
  classical
  unfold countLevelExcess
  rw [← sum_filter_add_sum_filter_not (s := (univ : Finset (Fin 4))) (p := fun i => i ∈ A)]
  simp only [filter_mem_eq_inter,univ_inter]
  have hnear : (∑ i ∈ A, (multiplicity i : ℝ)*pos (v i-u)) =
      ∑ i ∈ A, (multiplicity i : ℝ)*(v i-u) := by
    apply sum_congr rfl
    intro i hi
    rw [pos,max_eq_left (sub_nonneg.mpr (hA i hi))]
  have hfar : (∑ i ∈ (univ : Finset (Fin 4)).filter (· ∉ A), (multiplicity i : ℝ)*pos (v i-u)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [pos,max_eq_right (sub_nonpos.mpr (hC i (mem_filter.mp hi).2)),mul_zero]
  rw [hnear,hfar,add_zero]
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul]
  ring

theorem countLevelDeficit_affine (v : Fin 4 → ℝ) (multiplicity : Fin 4 → ℕ)
    (A : Finset (Fin 4)) {l : ℝ} (hA : ∀ i ∈ A, v i ≤ l)
    (hC : ∀ i ∉ A, l ≤ v i) :
    countLevelDeficit v multiplicity l =
      l*(∑ i ∈ A, (multiplicity i : ℝ)) -
        ∑ i ∈ A, (multiplicity i : ℝ)*v i := by
  have h := countLevelExcess_affine (fun i => -v i) multiplicity A (u := -l)
    (fun i hi => neg_le_neg (hA i hi)) (fun i hi => neg_le_neg (hC i hi))
  simp_rw [neg_sub_neg_eq,mul_neg,sum_neg_distrib,neg_mul,sub_neg_eq_add] at h
  unfold countLevelDeficit
  unfold countLevelExcess at h
  linarith only [h]

theorem countLevelHeight_solve (v : Fin 4 → ℝ) (multiplicity : Fin 4 → ℕ)
    (A : Finset (Fin 4)) {u l ρ : ℝ}
    (hN : (∑ i ∈ A, (multiplicity i : ℝ)) ≠ 0) :
    ((∀ i ∈ A, u ≤ v i) → (∀ i ∉ A, v i ≤ u) →
      (countLevelExcess v multiplicity u = ρ ↔
        u = ((∑ i ∈ A, (multiplicity i : ℝ)*v i)-ρ)/(∑ i ∈ A, (multiplicity i : ℝ)))) ∧
    ((∀ i ∈ A, v i ≤ l) → (∀ i ∉ A, l ≤ v i) →
      (countLevelDeficit v multiplicity l = ρ ↔
        l = ((∑ i ∈ A, (multiplicity i : ℝ)*v i)+ρ)/(∑ i ∈ A, (multiplicity i : ℝ)))) := by
  constructor
  · intro hA hC
    rw [countLevelExcess_affine v multiplicity A hA hC,eq_div_iff hN]
    constructor <;> intro h <;> linarith only [h]
  · intro hA hC
    rw [countLevelDeficit_affine v multiplicity A hA hC,eq_div_iff hN]
    constructor <;> intro h <;> linarith only [h]

end
end SmoothEntropyRelease
