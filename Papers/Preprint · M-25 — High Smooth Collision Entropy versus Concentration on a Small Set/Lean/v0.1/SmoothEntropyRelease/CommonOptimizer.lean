import SmoothEntropyRelease.NearOne

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

def orderedEntropy {X : Type*} [Fintype X] (α : ℝ) (p : X → ℝ) : ℝ :=
  if α = 1 then shannonEntropy p else renyiEntropy α p

def MaximizesSmoothOrders {X : Type*} [Fintype X] (p : X → ℝ) (ρ : ℝ) (q : X → ℝ) : Prop :=
  probability q ∧ totalVariationMass p q ≤ ρ ∧
    ∀ α > 0, ∀ y : X → ℝ, probability y → totalVariationMass p y ≤ ρ →
      orderedEntropy α y ≤ orderedEntropy α q

variable {X : Type*} [Fintype X] [Nonempty X]

private theorem uniform_support_bound (f slope : ℝ → ℝ) (hs : SupportingSlopes f slope)
    (y : X → ℝ) (hy : probability y) :
    (∑ _ : X, f (uniformHeight X)) ≤ ∑ x, f (y x) := by
  have hpos : 0 < uniformHeight X := by
    have hcard : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
    exact one_div_pos.mpr hcard
  have huniform : ∑ _ : X, uniformHeight X = 1 := (uniformLaw_probability X).2
  have h := sum_le_sum (s := (univ : Finset X)) (fun x _ =>
    hs.support _ _ hpos (hy.1 x))
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,hy.2,huniform,sub_self,mul_zero,add_zero] at h
  exact h

theorem uniform_maximizes_order (y : X → ℝ) (hy : probability y) {α : ℝ} (hα : 0 < α) :
    orderedEntropy α y ≤ orderedEntropy α (uniformLaw X) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases he : α = 1
  · subst α
    simp only [orderedEntropy,if_pos rfl,shannon_cost_identity]
    have h := uniform_support_bound _ _ shannon_cost_supporting y hy
    exact div_le_div_of_nonneg_right (neg_le_neg h) hlog.le
  · rw [orderedEntropy,if_neg he,orderedEntropy,if_neg he]
    have hw := uniformLaw_probability X
    have hW := power_sum_pos (uniformLaw X) α hw.1 hw.2
    have hY := power_sum_pos y α hy.1 hy.2
    rcases lt_or_gt_of_ne he with hlt | hgt
    · have h := uniform_support_bound _ _ (negative_power_supporting hα hlt) y hy
      simp only [sum_neg_distrib,neg_le_neg_iff] at h
      have hl := div_le_div_of_nonneg_right (Real.log_le_log hY h) hlog.le
      unfold renyiEntropy
      rw [show α-1 = -(1-α) by ring]
      simpa only [neg_div_neg_eq] using div_le_div_of_nonneg_right hl (sub_nonneg.mpr hlt.le)
    · have h := uniform_support_bound _ _ (power_supporting hgt) y hy
      have hl := div_le_div_of_nonneg_right (Real.log_le_log hW h) hlog.le
      unfold renyiEntropy
      exact div_le_div_of_nonneg_right (neg_le_neg hl) (sub_nonneg.mpr hgt.le)

theorem lower_clip_probability_floor {p : X → ℝ} (hp : probability p) {ρ l u : ℝ}
    (hl : 0 ≤ l) (hlu : l ≤ u) (hdef : deficit p l = ρ) :
    ∀ x, ρ / (Fintype.card X : ℝ) ≤ clip l u (p x) := by
  have hD : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hr : ρ ≤ (Fintype.card X : ℝ) * l := by
    rw [← hdef]
    unfold deficit raiseMass
    calc
      _ ≤ ∑ _ : X, l := sum_le_sum fun x _ => max_le (sub_le_self _ (hp.1 x)) hl
      _ = _ := by simp [nsmul_eq_mul]
  intro x
  exact ((div_le_iff₀ hD).2 (by simpa [mul_comm] using hr)).trans
    (le_min hlu (le_max_left _ _))

/-- Both positive-radius clipping branches give a common optimizer
for Shannon entropy and every positive Rényi order, with the exact
positive floor used in the near-one comparison. -/
theorem common_smooth_optimizer (p : X → ℝ) (hp : probability p)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ q, MaximizesSmoothOrders p ρ q ∧ ∀ x, ρ / (Fintype.card X : ℝ) ≤ q x := by
  let w := uniformHeight X
  have hw := uniformLaw_probability X
  have hw0 : 0 ≤ w := hw.1 (Classical.choice inferInstance)
  have hW : ∑ _ : X, w = 1 := hw.2
  have hw1 : w ≤ 1 := by
    rw [← hW]
    exact single_le_sum (fun x _ => hw0) (mem_univ (Classical.choice inferInstance))
  have hh := smoothing_clipping p hp.1 hp.2 hW hw0 hw1 (R := ρ)
  by_cases h : excess p w ≤ ρ
  · have hu := (hh.2.1 h).1
    refine ⟨uniformLaw X,⟨hw,hu.2.2.1,fun α ha y hy _ => uniform_maximizes_order y hy ha⟩,fun x => ?_⟩
    unfold uniformLaw uniformHeight
    exact div_le_div_of_nonneg_right hρ' (by positivity)
  · obtain ⟨⟨l,⟨hl,hlw,hdef⟩,_⟩,⟨u,⟨huw,hu,hE⟩,_⟩,hopt⟩ := hh.2.2 hρ (lt_of_not_ge h)
    have hlu : l ≤ u := (hlw.trans huw).le
    let q (x : X) := clip l u (p x)
    have hq := hopt l u hl hlw huw hdef hE
    refine ⟨q,⟨⟨hq.1,hq.2.1⟩,hq.2.2.1,?_⟩,lower_clip_probability_floor hp hl.le hlu hdef⟩
    intro α ha y hy hTV
    by_cases he : α = 1
    · simp only [orderedEntropy,if_pos he]
      exact clipped_shannon_ge p y hl hlu hdef hE hy.1 (hy.2.trans hp.2.symm) hTV
    · simp only [orderedEntropy,if_neg he]
      exact clipped_renyi_ge p y hl hlu hdef hE hy.1 hp.2 hy.2 hTV ha he

theorem near_one_common_optimizer [DecidableEq X] (p : X → ℝ) (hp : probability p)
    {N m : ℕ} (hN : 64 ≤ N) (hm : m ≤ 3*N) (hD : Fintype.card X = 2^m) (hm0 : 0 < m) :
    ∃ q, MaximizesSmoothOrders p (inverseSquare N) q ∧
      ∀ α : ℝ, 1-inverseSquare N ≤ α → α ≤ 1+inverseSquare N →
        |orderedEntropy α q - shannonEntropy p| < 31/32 := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hρ : 0 < inverseSquare N := by unfold inverseSquare; positivity
  have hρ' : inverseSquare N ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith : (1 : ℝ) ≤ (N : ℝ)^2)
  obtain ⟨q,hq,hfloor⟩ := common_smooth_optimizer p hp hρ hρ'
  refine ⟨q,hq,fun α hlo hhi => ?_⟩
  have hv : |α-1| ≤ inverseSquare N := abs_le.mpr ⟨by linarith,by linarith⟩
  have hf (x : X) : inverseSquare N / (2 : ℝ)^m ≤ q x := by
    simpa [hD] using hfloor x
  have h := near_one_entropy_comparison p q hp hq.1 hN hm hD hm0 hq.2.1 hf hv
  have he : 1+(α-1) = α := by ring
  simpa [orderedEntropy,sub_eq_zero,he] using h

end
end SmoothEntropyRelease
