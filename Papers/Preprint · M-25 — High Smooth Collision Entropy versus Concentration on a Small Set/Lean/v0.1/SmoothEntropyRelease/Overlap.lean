import SmoothEntropyRelease.Clipping

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

def groupCollision (K L x : ℝ) : ℝ :=
  x ^ 2 / K + (1 - x) ^ 2 / L

def largestHighMass (K L : ℝ) : ℝ :=
  (K + Real.sqrt (L * (L - 3 * K)) / 2) / (K + L)

/-- Completing the square gives the exact criterion for a two-group
collision objective to be at most 1/(4K). -/
theorem groupCollision_le_iff {K L x : ℝ} (hK : 0 < K) (hL : 0 < L) :
    groupCollision K L x ≤ 1 / (4 * K) ↔
      (2 * ((K + L) * x - K)) ^ 2 ≤ L * (L - 3 * K) := by
  have hp : 0 < 4 * K * L := by positivity
  have hd : 0 < K + L := by positivity
  have hc : (4 * K * L) * groupCollision K L x -
      (4 * K * L) * (1 / (4 * K)) = 4 * L * x ^ 2 + 4 * K * (1 - x) ^ 2 - L := by
    unfold groupCollision
    field_simp [hK.ne', hL.ne'] <;> ring
  have he : (K + L) * (4 * L * x ^ 2 + 4 * K * (1 - x) ^ 2 - L) =
      (2 * ((K + L) * x - K)) ^ 2 - L * (L - 3 * K) := by ring
  constructor
  · intro h
    have hp' := mul_le_mul_of_nonneg_left h hp.le
    have hneg : 4 * L * x ^ 2 + 4 * K * (1 - x) ^ 2 - L ≤ 0 := by linarith
    have := mul_nonpos_of_nonneg_of_nonpos hd.le hneg
    linarith
  · intro h
    have hneg : (K + L) * (4 * L * x ^ 2 + 4 * K * (1 - x) ^ 2 - L) ≤ 0 := by
      rw [he]
      linarith
    have hneg' : 4 * L * x ^ 2 + 4 * K * (1 - x) ^ 2 - L ≤ 0 :=
      nonpos_of_mul_nonpos_right hneg hd
    apply le_of_mul_le_mul_left _ hp
    linarith

/-- The larger root lies in [0,1], is itself high, and bounds every
possible high witness mass on the designated group. -/
theorem largestHighMass_spec {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hD : 3 * K ≤ L) :
    0 ≤ largestHighMass K L ∧ largestHighMass K L ≤ 1 ∧
      groupCollision K L (largestHighMass K L) ≤ 1 / (4 * K) ∧
      ∀ x, groupCollision K L x ≤ 1 / (4 * K) → x ≤ largestHighMass K L := by
  let r := Real.sqrt (L * (L - 3 * K))
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrad : 0 ≤ L * (L - 3 * K) := mul_nonneg hL.le (sub_nonneg.mpr hD)
  have hrsq : r ^ 2 = L * (L - 3 * K) := Real.sq_sqrt hrad
  have hsum : 0 < K + L := by positivity
  have hrL : r ≤ 2 * L := by
    by_contra! hh
    have hp := mul_pos (sub_pos.mpr hh) (show 0 < r + 2 * L by positivity)
    have hk := mul_pos hK hL
    nlinarith only [hp, hrsq, hk, sq_nonneg L]
  have he : 2 * ((K + L) * largestHighMass K L - K) = r := by
    change 2 * ((K + L) * ((K + r / 2) / (K + L)) - K) = r
    field_simp [hsum.ne'] <;> ring
  refine ⟨div_nonneg (by positivity) hsum.le, ?_, ?_, ?_⟩
  · apply (div_le_iff₀ hsum).2
    linarith
  · rw [groupCollision_le_iff hK hL, he, hrsq]
  · intro x hx
    have h := (groupCollision_le_iff hK hL).1 hx
    have hx' : 2 * ((K + L) * x - K) ≤ r := by
      by_contra! hh
      have hpos := mul_pos (sub_pos.mpr hh)
        (show 0 < 2 * ((K + L) * x - K) + r by linarith)
      nlinarith only [hpos, hrsq, h]
    apply le_of_mul_le_mul_left _ hsum
    linarith

section Alphabet

variable {X : Type*} [Fintype X] [DecidableEq X]

def probability (q : X → ℝ) : Prop := (∀ x, 0 ≤ q x) ∧ (∑ x, q x) = 1

def groupMass (A : Finset X) (q : X → ℝ) : ℝ := ∑ x ∈ A, q x

def twoGroup (A : Finset X) (x : ℝ) : X → ℝ :=
  fun i => if i ∈ A then x / (A.card : ℝ) else (1 - x) / (Aᶜ.card : ℝ)

private theorem twoGroup_mass (A : Finset X) (x : ℝ)
    (hA : 0 < A.card) (hAc : 0 < Aᶜ.card) :
    groupMass A (twoGroup A x) = x ∧ groupMass Aᶜ (twoGroup A x) = 1 - x := by
  have hA' : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
  have hAc' : (Aᶜ.card : ℝ) ≠ 0 := by exact_mod_cast hAc.ne'
  have oneGroup (B : Finset X) (z : ℝ) (hB : (B.card : ℝ) ≠ 0) :
      (∑ _i ∈ B, z / (B.card : ℝ)) = z := by
    simp only [sum_const, nsmul_eq_mul]
    field_simp
  constructor
  · calc
      _ = ∑ _i ∈ A, x / (A.card : ℝ) :=
        sum_congr rfl (fun i hi => if_pos hi)
      _ = _ := oneGroup A x hA'
  · calc
      _ = ∑ _i ∈ Aᶜ, (1 - x) / (Aᶜ.card : ℝ) :=
        sum_congr rfl (fun i hi => if_neg (mem_compl.mp hi))
      _ = _ := oneGroup Aᶜ (1 - x) hAc'

theorem twoGroup_probability (A : Finset X) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hA : 0 < A.card) (hAc : 0 < Aᶜ.card) : probability (twoGroup A x) := by
  refine ⟨?_, ?_⟩
  · intro i
    unfold twoGroup
    split
    · exact div_nonneg hx (by positivity)
    · exact div_nonneg (sub_nonneg.mpr hx') (by positivity)
  · have h := sum_compl_add_sum A (twoGroup A x)
    have hm := twoGroup_mass A x hA hAc
    change groupMass Aᶜ (twoGroup A x) + groupMass A (twoGroup A x) = _ at h
    rw [hm.1, hm.2] at h
    linarith

theorem sum_square_ge_mean (A : Finset X) (q : X → ℝ)
    (hA : 0 < A.card) :
    (groupMass A q) ^ 2 / (A.card : ℝ) ≤ ∑ i ∈ A, q i ^ 2 := by
  let r := groupMass A q / (A.card : ℝ)
  have hc : 0 < (A.card : ℝ) := by exact_mod_cast hA
  have hr : r * A.card = groupMass A q := (div_mul_cancel₀ _ hc.ne')
  have hn : 0 ≤ ∑ i ∈ A, (q i - r) ^ 2 := sum_nonneg fun i _ => sq_nonneg (q i - r)
  have he :
      (∑ i ∈ A, (q i - r) ^ 2) = (∑ i ∈ A, q i ^ 2) -
        (2 * r) * groupMass A q + (A.card : ℝ) * r ^ 2 := by
    unfold groupMass
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    have hconst : (A.card : ℝ) * r ^ 2 = ∑ _i ∈ A, r ^ 2 := by simp
    rw [hconst, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [he, ← hr] at hn
  have hr' : (r * A.card) ^ 2 / (A.card : ℝ) = (A.card : ℝ) * r ^ 2 := by
    field_simp [hc.ne'] <;> ring
  rw [← hr, hr']
  nlinarith only [hn]

theorem joint_group_collision_bound (A : Finset X) (q : X → ℝ)
    (hq : probability q) (hA : 0 < A.card) (hAc : 0 < Aᶜ.card) :
    groupCollision (A.card : ℝ) (Aᶜ.card : ℝ) (groupMass A q) ≤ collisionMass q := by
  have hc := sum_compl_add_sum A q
  change groupMass Aᶜ q + groupMass A q = _ at hc
  rw [hq.2] at hc
  have hz : groupMass Aᶜ q = 1 - groupMass A q := by linarith
  have he := add_le_add (sum_square_ge_mean A q hA) (sum_square_ge_mean Aᶜ q hAc)
  rw [hz, add_comm (∑ i ∈ A, q i ^ 2), sum_compl_add_sum] at he
  exact he

theorem twoGroup_collision (A : Finset X) (x : ℝ)
    (hA : 0 < A.card) (hAc : 0 < Aᶜ.card) :
    collisionMass (twoGroup A x) = groupCollision (A.card : ℝ) (Aᶜ.card : ℝ) x := by
  have hc := sum_compl_add_sum A (fun i => twoGroup A x i ^ 2)
  change (∑ i, twoGroup A x i ^ 2) = _
  rw [← hc]
  have inside : (∑ i ∈ A, twoGroup A x i ^ 2) = ∑ _i ∈ A, (x / (A.card : ℝ)) ^ 2 := by
    exact sum_congr rfl fun i hi => by simp [twoGroup, hi]
  have outside : (∑ i ∈ Aᶜ, twoGroup A x i ^ 2) =
      ∑ _i ∈ Aᶜ, ((1 - x) / (Aᶜ.card : ℝ)) ^ 2 := by
    exact sum_congr rfl fun i hi => by simp [twoGroup, mem_compl.mp hi]
  rw [inside, outside]
  have hA' : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
  have hAc' : (Aᶜ.card : ℝ) ≠ 0 := by exact_mod_cast hAc.ne'
  simp only [sum_const, nsmul_eq_mul, groupCollision]
  field_simp [hA', hAc'] <;> ring

theorem group_mass_le_variation (A : Finset X) {p q : X → ℝ}
    (hp : probability p) (hq : probability q) :
    groupMass A p - groupMass A q ≤ totalVariationMass p q := by
  have hm := mass_difference p q
  rw [hp.2, hq.2, sub_self] at hm
  have he : raiseMass p q = lowerMass p q := sub_eq_zero.mp hm.symm
  rw [variation_eq_average, he]
  have ha : groupMass A p - groupMass A q ≤ lowerMass p q := by
    unfold groupMass lowerMass
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ A, pos (p i - q i) :=
        sum_le_sum fun i _ => le_max_left _ _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_right _ _
  linarith

theorem twoGroup_variation (A : Finset X) {x y : ℝ} (hxy : x ≤ y)
    (hA : 0 < A.card) (hAc : 0 < Aᶜ.card) :
    totalVariationMass (twoGroup A y) (twoGroup A x) = y - x := by
  let p := twoGroup A y
  let q := twoGroup A x
  have hx := twoGroup_mass A x hA hAc
  have hy := twoGroup_mass A y hA hAc
  have hc : (∑ i ∈ A, |q i - p i|) = groupMass A p - groupMass A q := by
    unfold groupMass
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have he : q i ≤ p i := by
      simp only [q, p, twoGroup, if_pos hi]
      exact div_le_div_of_nonneg_right hxy (by positivity)
    exact (abs_of_nonpos (sub_nonpos.mpr he)).trans (neg_sub _ _)
  have hcc : (∑ i ∈ Aᶜ, |q i - p i|) = groupMass Aᶜ q - groupMass Aᶜ p := by
    unfold groupMass
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have he : p i ≤ q i := by
      simp only [q, p, twoGroup, if_neg (mem_compl.mp hi)]
      exact div_le_div_of_nonneg_right (sub_le_sub_left hxy 1) (by positivity)
    exact abs_of_nonneg (sub_nonneg.mpr he)
  unfold totalVariationMass
  change (∑ i, |q i - p i|) / 2 = _
  rw [← sum_compl_add_sum A (fun i => |q i - p i|), hc, hcc]
  change (groupMass Aᶜ (twoGroup A x) - groupMass Aᶜ (twoGroup A y) +
    (groupMass A (twoGroup A y) - groupMass A (twoGroup A x))) / 2 = _
  rw [hx.1, hx.2, hy.1, hy.2]
  ring

/-- Exact real-probability overlap boundary on a fixed candidate set.
The cardinality hypothesis is (D \ge 4K). -/
theorem real_overlap_iff (A : Finset X) {ρ η : ℝ}
    (hA : 0 < A.card) (hAc : 3 * A.card ≤ Aᶜ.card)
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) :
    (∃ p q : X → ℝ, probability p ∧ probability q ∧
      1 - η ≤ groupMass A p ∧ totalVariationMass p q ≤ ρ ∧
      collisionMass q ≤ 1 / (4 * (A.card : ℝ))) ↔
    1 - η ≤ min 1 (largestHighMass (A.card : ℝ) (Aᶜ.card : ℝ) + ρ) := by
  have hAc' : 0 < Aᶜ.card := by omega
  have hK : 0 < (A.card : ℝ) := by exact_mod_cast hA
  have hL : 0 < (Aᶜ.card : ℝ) := by exact_mod_cast hAc'
  have hD : 3 * (A.card : ℝ) ≤ (Aᶜ.card : ℝ) := by exact_mod_cast hAc
  let root := largestHighMass (A.card : ℝ) (Aᶜ.card : ℝ)
  obtain ⟨hroot0, hroot1, hrootHigh, hMax⟩ := largestHighMass_spec hK hL hD
  constructor
  · rintro ⟨p, q, hp, hq, hLow, hTV, hHigh⟩
    have hcap := hMax (groupMass A q) ((joint_group_collision_bound A q hq hA hAc').trans hHigh)
    have hv := (group_mass_le_variation A hp hq).trans hTV
    exact le_min (by linarith) (by linarith)
  · intro hl
    let y := max (1 - η) root
    have hy0 : 0 ≤ y := hroot0.trans (le_max_right _ _)
    have hy1 : y ≤ 1 := max_le (hl.trans (min_le_left _ _)) hroot1
    have hyρ : y - root ≤ ρ := by
      have h : 1 - η ≤ ρ + root := by
        rw [add_comm ρ root]
        exact hl.trans (min_le_right _ _)
      exact sub_le_iff_le_add.mpr (max_le h (le_add_of_nonneg_left hρ))
    refine ⟨twoGroup A y, twoGroup A root, twoGroup_probability A hy0 hy1 hA hAc',
      twoGroup_probability A hroot0 hroot1 hA hAc', ?_, ?_, ?_⟩
    · rw [(twoGroup_mass A y hA hAc').1]
      exact le_max_left _ _
    · rw [twoGroup_variation A (le_max_right (1 - η) root) hA hAc']
      exact hyρ
    · rw [twoGroup_collision A root hA hAc']
      exact hrootHigh

end Alphabet

end
end SmoothEntropyRelease
