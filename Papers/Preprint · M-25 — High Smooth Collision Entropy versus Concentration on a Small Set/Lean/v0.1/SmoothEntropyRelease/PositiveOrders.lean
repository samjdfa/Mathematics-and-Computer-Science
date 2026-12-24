import SmoothEntropyRelease.HashDeficit
import SmoothEntropyRelease.ConvexClipping
import Mathlib.Analysis.Calculus.MeanValue

namespace SmoothEntropyRelease

open Finset Set
open scoped BigOperators

noncomputable section

/-- An increasing derivative on the positive axis is a supporting
slope also against competitors at zero, by the closed-interval
mean-value theorem. -/
theorem supporting_from_derivative (f slope : ℝ → ℝ)
    (continuity : ContinuousOn f (Ici 0))
    (derivative : ∀ x, 0 < x → HasDerivAt f (slope x) x)
    (mono : MonotoneOn slope (Ioi 0)) : SupportingSlopes f slope := by
  refine ⟨?_, mono⟩
  intro x y hx hy
  rcases lt_trichotomy x y with h | rfl | h
  · have hcont : ContinuousOn f (Icc x y) :=
      continuity.mono fun z hz => hx.le.trans hz.1
    have hdiff : DifferentiableOn ℝ f (Ioo x y) :=
      fun z hz => (derivative z (hx.trans hz.1)).differentiableAt.differentiableWithinAt
    obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope f h hcont hdiff
    rw [(derivative z (hx.trans hz.1)).deriv] at he
    have hs := mono hx (hx.trans hz.1) hz.1.le
    have hm := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h.le)
    have he' := (eq_div_iff (sub_ne_zero.mpr h.ne')).1 he
    linarith only [hm, he']
  · simp
  · have hcont : ContinuousOn f (Icc y x) :=
      continuity.mono fun z hz => hy.trans hz.1
    have hdiff : DifferentiableOn ℝ f (Ioo y x) := fun z hz =>
      (derivative z (hy.trans_lt hz.1)).differentiableAt.differentiableWithinAt
    obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope f h hcont hdiff
    rw [(derivative z (hy.trans_lt hz.1)).deriv] at he
    have hs := mono (hy.trans_lt hz.1) hx hz.2.le
    have hm := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h.le)
    have he' := (eq_div_iff (sub_ne_zero.mpr h.ne')).1 he
    nlinarith only [hm, he']

theorem power_supporting {α : ℝ} (hα : 1 < α) :
    SupportingSlopes (fun x => x ^ α) (fun x => α * x ^ (α - 1)) := by
  apply supporting_from_derivative
  · exact (Real.continuous_rpow_const (show 0 ≤ α by linarith)).continuousOn
  · intro x hx
    exact Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  · intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx.le hxy (sub_nonneg.mpr hα.le)) (by linarith)

theorem negative_power_supporting {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    SupportingSlopes (fun x => -(x ^ α)) (fun x => -(α * x ^ (α - 1))) := by
  apply supporting_from_derivative
  · exact (Real.continuous_rpow_const hα.le).continuousOn.neg
  · intro x hx
    exact (Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.ne')).neg
  · intro x hx y hy hxy
    apply neg_le_neg
    apply mul_le_mul_of_nonneg_left _ hα.le
    exact Real.rpow_le_rpow_of_nonpos hx hxy (sub_nonpos.mpr hα'.le)

theorem shannon_cost_supporting :
    SupportingSlopes (fun x => x * Real.log x) (fun x => Real.log x + 1) := by
  apply supporting_from_derivative
  · exact Real.continuous_mul_log.continuousOn
  · intro x hx
    have hd := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')
    convert hd using 1
    field_simp [hx.ne'] <;> ring
  · intro x hx y hy hxy
    exact add_le_add_right (Real.log_le_log hx hxy) 1

theorem shannon_cost_identity {X : Type*} [Fintype X] (p : X → ℝ) :
    shannonEntropy p = -(∑ x, p x * Real.log (p x)) / Real.log 2 := by
  unfold shannonEntropy information
  simp only [mul_div_assoc, mul_neg, sum_div, sum_neg_distrib]

/-- The positive interior clipping law maximizes Shannon entropy among
all feasible competitors on the same labels. -/
theorem clipped_shannon_ge {X : Type*} [Fintype X] (p y : X → ℝ) {l u ρ : ℝ}
    (hl : 0 < l) (hlu : l ≤ u) (hJ : deficit p l = ρ) (hE : excess p u = ρ)
    (hy0 : ∀ x, 0 ≤ y x) (hm : (∑ x, y x) = (∑ x, p x))
    (hTV : totalVariationMass p y ≤ ρ) :
    shannonEntropy y ≤ shannonEntropy (fun x => clip l u (p x)) := by
  have h := clipped_cost_le shannon_cost_supporting p y hl hlu hJ hE hy0 hm hTV
  simp only [shannon_cost_identity]
  exact div_le_div_of_nonneg_right (neg_le_neg h) ((Real.log_pos (by norm_num)).le)

theorem power_sum_pos {X : Type*} [Fintype X] (z : X → ℝ)
    (α : ℝ) (hn : ∀ x, 0 ≤ z x) (hs : ∑ x, z x = 1) :
    0 < ∑ x, z x ^ α := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, 0 < z x := by
    by_contra! h
    have he : ∑ x, z x = 0 := sum_eq_zero fun i _ => le_antisymm (h i) (hn i)
    linarith
  exact sum_pos' (fun i _ => Real.rpow_nonneg (hn i) _) ⟨x, mem_univ _, Real.rpow_pos_of_pos hx _⟩

/-- The same interior law maximizes every positive Rényi order,
including the orders below one covered by the manuscript convention. -/
theorem clipped_renyi_ge {X : Type*} [Fintype X] (p y : X → ℝ) {l u ρ α : ℝ}
    (hl : 0 < l) (hlu : l ≤ u) (hJ : deficit p l = ρ) (hE : excess p u = ρ)
    (hy0 : ∀ x, 0 ≤ y x) (hp : ∑ x, p x = 1) (hy : ∑ x, y x = 1)
    (hTV : totalVariationMass p y ≤ ρ) (hα : 0 < α) (hα1 : α ≠ 1) :
    renyiEntropy α y ≤ renyiEntropy α (fun x => clip l u (p x)) := by
  let q := fun x => clip l u (p x)
  obtain ⟨hq0, hqMass, _⟩ := clipped_feasible p hl.le hlu hJ hE
  have hq : ∑ x, q x = 1 := hqMass.trans hp
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hP := power_sum_pos q α hq0 hq
  have hY := power_sum_pos y α hy0 hy
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hn := clipped_cost_le (negative_power_supporting hα hlt) p y hl hlu hJ hE
      hy0 (hy.trans hp.symm) hTV
    simp only [sum_neg_distrib] at hn
    have hpow : (∑ x, y x ^ α) ≤ ∑ x, q x ^ α := neg_le_neg_iff.mp hn
    have h := div_le_div_of_nonneg_right (Real.log_le_log hY hpow) hlog.le
    unfold renyiEntropy
    have hd : 0 < 1 - α := sub_pos.mpr hlt
    rw [show α - 1 = -(1 - α) by ring]
    simpa only [neg_div_neg_eq] using div_le_div_of_nonneg_right h hd.le
  · have hpow := clipped_cost_le (power_supporting hgt) p y hl hlu hJ hE
      hy0 (hy.trans hp.symm) hTV
    have h := div_le_div_of_nonneg_right (Real.log_le_log hP hpow) hlog.le
    unfold renyiEntropy
    exact div_le_div_of_nonneg_right (neg_le_neg h) (sub_nonneg.mpr hgt.le)

end
end SmoothEntropyRelease
