import SmoothEntropyRelease.InformationTails

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

private theorem collision_positive {X : Type*} [Fintype X] {p : X → ℝ}
    (hp : probability p) : 0 < collisionMass p := by
  have hsome : ∃ x, 0 < p x := by
    by_contra! h
    have hz : (∑ x, p x) = 0 := sum_eq_zero fun x _ => le_antisymm (h x) (hp.1 x)
    linarith [hp.2]
  obtain ⟨x, hx⟩ := hsome
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨x, mem_univ _, sq_pos_of_pos hx⟩

def collisionEntropy {X : Type*} [Fintype X] (p : X → ℝ) : ℝ :=
  -Real.logb 2 (collisionMass p)

theorem collisionEntropy_eq_renyi {X : Type*} [Fintype X] (p : X → ℝ) (hp : probability p) :
    collisionEntropy p = renyiEntropy 2 p := by
  unfold collisionEntropy renyiEntropy
  norm_num [collisionMass, Real.rpow_natCast, Real.logb]

private theorem collision_entropy_from_upper {X : Type*} [Fintype X] {p : X → ℝ}
    (hp : probability p) {L : ℝ} (h : collisionMass p ≤ (2 : ℝ) ^ (-L)) :
    L ≤ collisionEntropy p := by
  have hl := Real.log_le_log (collision_positive hp) h
  rw [Real.log_rpow (by norm_num : 0 < (2 : ℝ))] at hl
  unfold collisionEntropy Real.logb
  rw [le_neg, le_div_iff₀ (Real.log_pos (by norm_num))]
  linarith

private theorem collision_entropy_from_lower {X : Type*} [Fintype X] {p : X → ℝ}
    {L : ℝ} (h : (2 : ℝ) ^ (-L) ≤ collisionMass p) :
    collisionEntropy p ≤ L := by
  have hl := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) _) h
  rw [Real.log_rpow (by norm_num : 0 < (2 : ℝ))] at hl
  unfold collisionEntropy Real.logb
  rw [neg_le, le_div_iff₀ (Real.log_pos (by norm_num))]
  linarith

/-- The finite-product entropy window. The hypotheses on r and N are
the explicit numerical estimates proved by the padding parameters. -/
theorem finite_product_entropy_window {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}
    (p : X → ℝ) (hp : probability p) (u : (Fin r → X) → ℝ) (hu : probability u)
    {N : ℕ} (hN : 0 < N) (hr : 8 ≤ r)
    {B θ ρ : ℝ} (hB : 0 < B) (hI : ∀ x, 0 ≤ information p x ∧ information p x ≤ B)
    (hθ : 0 ≤ θ) (hθhi : θ ≤ (((N : ℝ) ^ 2)⁻¹) / 8)
    (htail : Real.exp (-(r : ℝ) / (32 * B ^ 2)) ≤ ((N : ℝ) ^ 2)⁻¹ / 4)
    (hlog : 2 + 4 * Real.logb 2 (N : ℝ) ≤ (r : ℝ) / 8)
    (hρ : ((N : ℝ) ^ 2)⁻¹ ≤ ρ) (hρ' : ρ ≤ 1 - ((N : ℝ) ^ 2)⁻¹)
    (q : (Fin r → X) → ℝ) (hq : IsSmoothMinimum (mixLaw θ (tensorLaw p) u) ρ q) :
    (r : ℝ) * shannonEntropy p - r / 4 ≤ collisionEntropy q ∧
      collisionEntropy q ≤ (r : ℝ) * shannonEntropy p + r / 4 := by
  let H := shannonEntropy p
  let ε := ((N : ℝ) ^ 2)⁻¹
  let ξ := Real.exp (-(r : ℝ) / (32 * B ^ 2))
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε' : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN1)
  have hξ : 0 ≤ ξ := (Real.exp_pos _).le
  have hξhalf : ξ ≤ 1 / 2 := by linarith
  have hθ' : θ ≤ 1 := by linarith
  obtain ⟨A, T, hAm, hAa, hTm, hTc⟩ := product_typical_sets p hp r hB hI
  obtain ⟨witness, hw, hwTV, hwColl⟩ := product_high_witness (tensor_probability hp r) hu A hξ
    (show ξ < 1 by linarith) hθ (show ξ + θ ≤ ε by linarith) hAm hAa
  have hqprob : probability q := ⟨hq.1, hq.2.1⟩
  have hqColl := hq.2.2.2 witness hw.1 hw.2 (hwTV.trans hρ)
  have hhigh : collisionMass q ≤ (2 : ℝ) ^ (-((r : ℝ) * H - r / 4)) := by
    apply hqColl.trans (hwColl.trans ?_)
    calc
      _ ≤ (2 : ℝ) ^ (-(r : ℝ) * H + r / 8) / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ (-(r : ℝ) * H + r / 8 + 1) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
        ring
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith [show (8 : ℝ) ≤ r by exact_mod_cast hr]
  have hlow := product_low_collision (tensor_probability hp r) hu hqprob T hθ hθ' hε
    (show ξ + θ ≤ ε / 2 by linarith) hTm hTc (hq.2.2.1.trans hρ')
  have hnorm :
      (ε / 2) ^ 2 / (2 : ℝ) ^ ((r : ℝ) * H + r / 8) =
        (2 : ℝ) ^ (-((r : ℝ) * H + r / 8 + (2 + 4 * Real.logb 2 (N : ℝ)))) := by
    have hpN : (2 : ℝ) ^ (Real.logb 2 (N : ℝ)) = N := by
      rw [Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ))]
      unfold Real.logb
      rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne', Real.exp_log hN0]
    rw [neg_add, sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num)]
    rw [show - (2 + 4 * Real.logb 2 (N : ℝ)) = -2 + Real.logb 2 (N : ℝ) * (-4) by ring]
    rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), hpN, Real.rpow_neg (by positivity)]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_ofNat]
    dsimp [ε]
    field_simp
    ring
  have hlower : (2 : ℝ) ^ (-((r : ℝ) * H + r / 4)) ≤ collisionMass q := by
    apply le_trans _ hlow
    rw [hnorm]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact ⟨collision_entropy_from_upper hqprob hhigh, collision_entropy_from_lower hlower⟩

end
end SmoothEntropyRelease
