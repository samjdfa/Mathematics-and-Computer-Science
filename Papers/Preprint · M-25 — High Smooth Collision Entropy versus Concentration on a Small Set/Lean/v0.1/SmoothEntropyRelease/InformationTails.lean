import SmoothEntropyRelease.BoundedMoment
import SmoothEntropyRelease.ProductHashGap

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

variable {X : Type*} [Fintype X]

def totalInformation {r : ℕ} (I : X → ℝ) (x : Fin r → X) : ℝ := ∑ i, I (x i)

private theorem tensor_centered_moment (p I : X → ℝ) (r : ℕ) (t : ℝ) :
    (∑ x : Fin r → X, tensorLaw p x *
      Real.exp (t * (totalInformation I x - (r : ℝ) * ∑ y, p y * I y))) =
      (∑ x, p x * Real.exp (t * (I x - ∑ y, p y * I y))) ^ r := by
  let m := ∑ y, p y * I y
  have point (x : Fin r → X) :
      tensorLaw p x * Real.exp (t * (totalInformation I x - (r : ℝ) * m)) =
        ∏ j, p (x j) * Real.exp (t * (I (x j) - m)) := by
    rw [prod_mul_distrib, ← Real.exp_sum]
    unfold tensorLaw totalInformation
    congr 2
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [point, sum_product_coordinates, prod_const, card_univ, Fintype.card_fin]

/-- Exact finite Hoeffding upper tail for the average of r independent
bounded observables. Strictness matches the information typical sets. -/
theorem product_upper_information_tail (p I : X → ℝ) (hp : probability p)
    (r : ℕ) {B a : ℝ} (hB : 0 < B) (ha : 0 < a)
    (hI : ∀ x, 0 ≤ I x ∧ I x ≤ B) :
    (∑ z : Fin r → X, if (r : ℝ) * ((∑ y, p y * I y) + a) < totalInformation I z
      then tensorLaw p z else 0) ≤ Real.exp (-2 * (r : ℝ) * a ^ 2 / B ^ 2) := by
  let m := ∑ y, p y * I y
  let t := 4 * a / B ^ 2
  have ht : 0 < t := by dsimp [t]; positivity
  have he :=
    bounded_centered_moment p I hp.1 hp.2 hB.le hI t
  have hmoment :
      (∑ z : Fin r → X, tensorLaw p z * Real.exp (t * (totalInformation I z - (r : ℝ) * m))) ≤
        Real.exp ((r : ℝ) * t ^ 2 * B ^ 2 / 8) := by
    rw [tensor_centered_moment, show (r : ℝ) * t ^ 2 * B ^ 2 / 8 = r * (t ^ 2 * B ^ 2 / 8) by ring,
      Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (hp.1 x) (Real.exp_pos _).le) he r
  have htail :
      (∑ z : Fin r → X, if (r : ℝ) * (m + a) < totalInformation I z
        then tensorLaw p z else 0) * Real.exp (t * (r : ℝ) * a) ≤
        ∑ z : Fin r → X, tensorLaw p z * Real.exp (t * (totalInformation I z - (r : ℝ) * m)) := by
    rw [sum_mul]
    apply sum_le_sum
    intro z _
    have h := (tensor_probability hp r).1 z
    split
    · rename_i hc
      apply mul_le_mul_of_nonneg_left _ h
      apply Real.exp_le_exp.mpr
      have ha' : (r : ℝ) * a ≤ totalInformation I z - (r : ℝ) * m := by linarith
      nlinarith only [mul_le_mul_of_nonneg_left ha' ht.le]
    · simpa using mul_nonneg h (Real.exp_pos _).le
  have hbound := (le_div_iff₀ (Real.exp_pos _)).2 (htail.trans hmoment)
  rw [← Real.exp_sub] at hbound
  have hid : (r : ℝ) * t ^ 2 * B ^ 2 / 8 - t * (r : ℝ) * a =
      -2 * (r : ℝ) * a ^ 2 / B ^ 2 := by dsimp [t]; field_simp; ring
  simpa only [m, hid] using hbound

theorem product_lower_information_tail (p I : X → ℝ) (hp : probability p)
    (r : ℕ) {B a : ℝ} (hB : 0 < B) (ha : 0 < a)
    (hI : ∀ x, 0 ≤ I x ∧ I x ≤ B) :
    (∑ z : Fin r → X, if totalInformation I z < (r : ℝ) * ((∑ y, p y * I y) - a)
      then tensorLaw p z else 0) ≤ Real.exp (-2 * (r : ℝ) * a ^ 2 / B ^ 2) := by
  let J (x : X) := B - I x
  have hJ (x : X) : 0 ≤ J x ∧ J x ≤ B := ⟨sub_nonneg.mpr (hI x).2, sub_le_self _ (hI x).1⟩
  have ht := product_upper_information_tail p J hp r hB ha hJ
  have hmean : (∑ y, p y * J y) = B - ∑ y, p y * I y := by
    simp [J, mul_sub, sum_sub_distrib, ← sum_mul, hp.2]
  have hsum (z : Fin r → X) : totalInformation J z = (r : ℝ) * B - totalInformation I z := by
    simp [totalInformation, J, sum_sub_distrib]
  rw [hmean] at ht
  simp_rw [hsum] at ht
  have he (z : Fin r → X) :
      (r : ℝ) * (B - (∑ y, p y * I y) + a) < (r : ℝ) * B - totalInformation I z ↔
        totalInformation I z < (r : ℝ) * ((∑ y, p y * I y) - a) := by
    constructor <;> intro h <;> linarith
  simpa only [he] using ht

private theorem positive_tensor_atom {p : X → ℝ} {r : ℕ} (hp : probability p)
    (x : Fin r → X) (hx : 0 < tensorLaw p x) :
    tensorLaw p x = (2 : ℝ) ^ (- totalInformation (information p) x) := by
  have hn (i : Fin r) : p (x i) ≠ 0 := by
    intro he
    have h : tensorLaw p x = 0 := prod_eq_zero (mem_univ i) he
    linarith
  have hlog : Real.log (tensorLaw p x) = ∑ i, Real.log (p (x i)) := by
    unfold tensorLaw
    exact Real.log_prod (fun i _ => hn i)
  have hln : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log hx, hlog]
  congr 1
  unfold totalInformation information
  rw [← mul_neg, ← sum_neg_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  field_simp
  ring

/-- The two typical sets in the finite-product lemma, with exact atom
and size bounds and each exceptional mass at most exp(-r/(32B²)). -/
theorem product_typical_sets (p : X → ℝ) (hp : probability p) (r : ℕ)
    {B : ℝ} (hB : 0 < B) (hI : ∀ x, 0 ≤ information p x ∧ information p x ≤ B) :
    let H := shannonEntropy p
    let ξ := Real.exp (-(r : ℝ) / (32 * B ^ 2))
    ∃ A T : Finset (Fin r → X),
      (1 - ξ ≤ groupMass A (tensorLaw p)) ∧
      (∀ x ∈ A, tensorLaw p x ≤ (2 : ℝ) ^ (-(r : ℝ) * H + r / 8)) ∧
      (1 - ξ ≤ groupMass T (tensorLaw p)) ∧
      (T.card : ℝ) ≤ (2 : ℝ) ^ ((r : ℝ) * H + r / 8) := by
  intro H ξ
  let lo : ℝ := (r : ℝ) * (H - 1 / 8)
  let hi : ℝ := (r : ℝ) * (H + 1 / 8)
  let I := totalInformation (information p)
  let A : Finset (Fin r → X) := univ.filter fun z => lo ≤ I z
  let T : Finset (Fin r → X) := univ.filter fun z => I z ≤ hi ∧ 0 < tensorLaw p z
  have hcut : -2 * (r : ℝ) * (1 / 8 : ℝ) ^ 2 / B ^ 2 = -(r : ℝ) / (32 * B ^ 2) := by ring
  have hlow := product_lower_information_tail p (information p) hp r hB
    (by norm_num : (0 : ℝ) < 1 / 8) hI
  have hhigh := product_upper_information_tail p (information p) hp r hB
    (by norm_num : (0 : ℝ) < 1 / 8) hI
  rw [hcut] at hlow hhigh
  change (∑ z, if I z < lo then tensorLaw p z else 0) ≤ ξ at hlow
  change (∑ z, if hi < I z then tensorLaw p z else 0) ≤ ξ at hhigh
  have norm := (tensor_probability hp r).2
  have hA :
      groupMass A (tensorLaw p) + (∑ z, if I z < lo then tensorLaw p z else 0) = 1 := by
    unfold groupMass A
    rw [sum_filter, ← sum_add_distrib, ← norm]
    apply sum_congr rfl
    intro z _
    by_cases h : lo ≤ I z
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  have hT :
      groupMass T (tensorLaw p) + (∑ z, if hi < I z then tensorLaw p z else 0) = 1 := by
    unfold groupMass T
    rw [sum_filter, ← sum_add_distrib, ← norm]
    apply sum_congr rfl
    intro z _
    by_cases h : I z ≤ hi
    · by_cases hz : 0 < tensorLaw p z
      · simp [h, hz, not_lt.mpr h]
      · have h0 := le_antisymm (le_of_not_gt hz) ((tensor_probability hp r).1 z)
        simp [h, not_lt.mpr h, h0]
    · simp [h, lt_of_not_ge h]
  refine ⟨A, T, by linarith, ?_, by linarith, ?_⟩
  · intro z hz
    have hh := (mem_filter.mp hz).2
    by_cases hpos : 0 < tensorLaw p z
    · rw [positive_tensor_atom hp z hpos]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [lo] at hh; linarith)
    · exact (le_of_not_gt hpos).trans (by positivity)
  · have hpoint (z : Fin r → X) (hz : z ∈ T) :
        (2 : ℝ) ^ (-hi) ≤ tensorLaw p z := by
      obtain ⟨hle, hpos⟩ := (mem_filter.mp hz).2
      rw [positive_tensor_atom hp z hpos]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hle)
    have hb : (T.card : ℝ) * (2 : ℝ) ^ (-hi) ≤ 1 := by
      have h₁ := sum_le_sum (s := T) hpoint
      have h₂ := sum_le_sum_of_subset_of_nonneg (subset_univ T) (f := tensorLaw p)
        (fun z _ _ => (tensor_probability hp r).1 z)
      simpa [norm] using h₁.trans h₂
    have hpos : 0 < (2 : ℝ) ^ hi := by positivity
    have hm := mul_le_mul_of_nonneg_right hb hpos.le
    have hh : (2 : ℝ) ^ (-hi) * (2 : ℝ) ^ hi = 1 := by rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
    rw [mul_assoc, hh, mul_one, one_mul] at hm
    convert hm using 2
    dsimp [hi]
    ring

end
end SmoothEntropyRelease
