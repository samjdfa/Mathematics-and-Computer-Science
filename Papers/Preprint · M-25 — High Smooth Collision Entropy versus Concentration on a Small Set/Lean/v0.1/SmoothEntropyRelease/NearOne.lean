import SmoothEntropyRelease.BoundedMoment
import SmoothEntropyRelease.LeakageSchedules
import SmoothEntropyRelease.PositiveOrders

namespace SmoothEntropyRelease

open Finset Set
open scoped BigOperators

noncomputable section

private theorem log_two_lower : (1/2 : ℝ) < Real.log 2 := by
  have h := Real.log_lt_sub_one_of_pos (show 0 < (1/2 : ℝ) by norm_num)
    (show (1/2 : ℝ) ≠ 1 by norm_num)
  rw [one_div, Real.log_inv] at h
  linarith

theorem log_le_symmetric_secant {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (x - x⁻¹) / 2 := by
  let f (y : ℝ) := (y - y⁻¹) / 2 - Real.log y
  have he (y : ℝ) (hy : y ∈ Set.Ici (1 : ℝ)) :
      HasDerivAt f ((1 + y⁻¹^2) / 2 - y⁻¹) y := by
    have h0 : y ≠ 0 := by have : 1 ≤ y := hy; positivity
    have h := (((hasDerivAt_id y).sub (hasDerivAt_inv h0)).div_const 2).sub (Real.hasDerivAt_log h0)
    convert h using 1
    field_simp [h0] <;> ring
  have hm : MonotoneOn f (Set.Ici (1 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro y hy
      exact (he y hy).continuousAt.continuousWithinAt
    · intro y hy
      have hh : y ∈ Set.Ici (1 : ℝ) := interior_subset hy
      exact (he y hh).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(he y (interior_subset hy)).deriv]
      nlinarith only [sq_nonneg (1-y⁻¹)]
  have h := hm (show (1 : ℝ) ∈ Set.Ici 1 from le_rfl) hx hx
  simp [f] at h
  linarith

theorem near_one_log_two_upper : Real.log 2 ≤ 7/10 := by
  have ha := log_le_symmetric_secant (show (1 : ℝ) ≤ 5/4 by norm_num)
  have hb := log_le_symmetric_secant (show (1 : ℝ) ≤ 6/5 by norm_num)
  have hc := log_le_symmetric_secant (show (1 : ℝ) ≤ 4/3 by norm_num)
  have he : Real.log (5/4 : ℝ) + Real.log (6/5 : ℝ) + Real.log (4/3 : ℝ) = Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  norm_num at ha hb hc
  linarith only [he,ha,hb,hc]

theorem near_one_log_seed {N : ℕ} (hN : 64 ≤ N) :
    2 * Real.logb 2 (N : ℝ) ≤ (N : ℝ) / 5 := by
  have hn : (64 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : 0 < (N : ℝ) := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr := Real.log_le_sub_one_of_pos (show 0 < (N : ℝ)/64 by positivity)
  rw [Real.log_div h0.ne' (by norm_num), show (64 : ℝ) = 2^6 by norm_num,Real.log_pow] at hr
  have hm : (N : ℝ) / 64 - 1 ≤ ((N : ℝ) / 10 - 6) * Real.log 2 := by
    have he : (N : ℝ)/64 - 1 ≤ ((N : ℝ)/10-6) / 2 := by linarith only [hn]
    exact he.trans (by
      have := mul_le_mul_of_nonneg_left log_two_lower.le (show 0 ≤ (N : ℝ)/10-6 by linarith)
      nlinarith)
  have hh : Real.log (N : ℝ) ≤ (N : ℝ)/10 * Real.log 2 := by linarith only [hr,hm]
  unfold Real.logb
  have := (div_le_iff₀ hlog).mpr hh
  linarith

def inverseSquare (N : ℕ) : ℝ := ((N : ℝ)^2)⁻¹

theorem near_one_shannon_budget {N m : ℕ} (hN : 64 ≤ N) (hm : m ≤ 3*N) :
    binaryEntropy (inverseSquare N) + (m : ℝ)*inverseSquare N < 1/16 := by
  let ρ := inverseSquare N
  have hn : (64 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : 0 < (N : ℝ) := by linarith
  have hρ : 0 < ρ := by dsimp [ρ,inverseSquare]; positivity
  have hρ1 : ρ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith : (1 : ℝ) < (N : ℝ)^2)
  have h2 : 1 / Real.log 2 ≤ 2 := (div_le_iff₀ (Real.log_pos (by norm_num))).2 (by linarith [log_two_lower])
  have hlog : Real.logb 2 (1/ρ) ≤ (N : ℝ)/5 := by
    dsimp [ρ,inverseSquare]
    rw [one_div,inv_inv]
    unfold Real.logb
    rw [Real.log_pow]
    have h := near_one_log_seed hN
    unfold Real.logb at h
    linarith
  have he := (binary_entropy_small hρ hρ1).trans
    (mul_le_mul_of_nonneg_left (add_le_add hlog h2) hρ.le)
  have hm' : (m : ℝ) ≤ 3*N := by exact_mod_cast hm
  have hsum := add_le_add he (mul_le_mul_of_nonneg_right hm' hρ.le)
  have hconst : ρ*((N : ℝ)/5+2) + 3*N*ρ < 1/16 := by
    have hnum : (N : ℝ)/5 + 2 + 3*N < (N : ℝ)^2 / 16 := by
      have hq : (64 : ℝ) * N ≤ (N : ℝ)^2 := by
        nlinarith only [mul_nonneg h0.le (sub_nonneg.mpr hn)]
      linarith only [hq, hn]
    have hE : ρ*((N : ℝ)/5+2) + 3*N*ρ = ((N : ℝ)/5+2+3*N) / (N : ℝ)^2 := by
      dsimp [ρ,inverseSquare]
      field_simp [h0.ne'] <;> ring
    rw [hE,div_lt_iff₀ (sq_pos_of_pos h0)]
    linarith only [hnum]
  exact hsum.trans_lt hconst

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The quantitative near-Shannon comparison at the constructed
positive-floor optimizer. The input law may contain zero atoms. -/
theorem near_one_entropy_comparison (p q : X → ℝ) (hp : probability p) (hq : probability q)
    {N m : ℕ} (hN : 64 ≤ N) (hm : m ≤ 3*N) (hD : Fintype.card X = 2^m) (hm0 : 0 < m)
    (htv : totalVariationMass p q ≤ inverseSquare N)
    (hfloor : ∀ x, inverseSquare N / (2 : ℝ)^m ≤ q x)
    {v : ℝ} (hv : |v| ≤ inverseSquare N) :
    |(if v = 0 then shannonEntropy q else renyiEntropy (1+v) q) - shannonEntropy p| < 31/32 := by
  let ρ := inverseSquare N
  have hn : (64 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : 0 < (N : ℝ) := by linarith
  have hρ : 0 < ρ := by dsimp [ρ,inverseSquare]; positivity
  have hρhalf : ρ ≤ 1/2 := by
    dsimp [ρ,inverseSquare]
    exact (inv_le_div₀ (sq_pos_of_pos h0) (by norm_num : (0 : ℝ) < 2)).2 (by nlinarith)
  have ht0 : 0 ≤ totalVariationMass p q := by
    unfold totalVariationMass
    positivity
  have hl0 : 0 ≤ Real.logb 2 (Fintype.card X - 1 : ℕ) := by
    apply Real.logb_nonneg (by norm_num)
    have hc : 2 ≤ Fintype.card X := by rw [hD]; simpa using pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) hm0
    exact_mod_cast (show 1 ≤ Fintype.card X-1 by omega)
  have hl : Real.logb 2 (Fintype.card X - 1 : ℕ) ≤ (m : ℝ) := by
    unfold Real.logb
    apply (div_le_iff₀ (Real.log_pos (by norm_num))).2
    have hd : (0 : ℝ) < (Fintype.card X - 1 : ℕ) := by
      have h₂ : 2 ≤ Fintype.card X := by rw [hD]; simpa using pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) hm0
      exact_mod_cast (show 0 < Fintype.card X - 1 by omega)
    have hu : ((Fintype.card X - 1 : ℕ) : ℝ) ≤ (2 : ℝ)^m := by exact_mod_cast (Nat.sub_le _ 1 |>.trans_eq hD)
    simpa [Real.log_pow] using Real.log_le_log hd hu
  have hS := shannon_variation_continuity hp hq
  rw [abs_sub_comm] at hS
  have hSh : |shannonEntropy q - shannonEntropy p| < 1/16 := by
    have hb := binary_entropy_monotone_half ht0 htv hρhalf
    have hh := (mul_le_mul_of_nonneg_right htv hl0).trans (mul_le_mul_of_nonneg_left hl hρ.le)
    have hc := near_one_shannon_budget hN hm
    linarith only [hS,hb,hh,hc]
  by_cases hz : v = 0
  · rw [if_pos hz]
    exact hSh.trans (by norm_num)
  rw [if_neg hz]
  let B := m + 2 * Real.logb 2 (N : ℝ)
  have hB : 0 ≤ B := by
    have hh := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show (1 : ℝ) ≤ N by linarith)
    dsimp [B]
    positivity
  have hB' : B ≤ 16*(N : ℝ)/5 := by
    have hh := near_one_log_seed hN
    have hm' : (m : ℝ) ≤ 3*N := by exact_mod_cast hm
    dsimp [B]
    linarith only [hh,hm']
  have he : (2 : ℝ)^(-B) = ρ / (2 : ℝ)^m := by
    dsimp [B,ρ,inverseSquare]
    rw [show -((m : ℝ)+2*Real.logb 2 (N : ℝ)) = -(m : ℝ) + -(Real.logb 2 N * 2) by ring,
      Real.rpow_add (by norm_num),Real.rpow_neg (by norm_num),Real.rpow_neg (by norm_num),
      Real.rpow_mul (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) h0,
      Real.rpow_natCast,Real.rpow_two,div_eq_mul_inv,mul_comm]
  have hinfo := information_bound_from_floor
    (fun x => he ▸ hfloor x) (fun x => by rw [← hq.2]; exact single_le_sum (fun j _ => hq.1 j) (mem_univ x))
  have hpos (x : X) := (div_pos hρ (by positivity : (0 : ℝ) < 2^m)).trans_le (hfloor x)
  have hR := renyi_shannon_bounded_information hpos hq.2 hB hz hinfo
  have hsq := pow_le_pow_left₀ hB hB' 2
  have hconst : Real.log 2/8 * |v| * B^2 ≤ 112/125 := by
    have hln : 0 ≤ Real.log 2 / 8 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hv hln
    have h2 := mul_le_mul h1 hsq (sq_nonneg B) (mul_nonneg hln hρ.le)
    have hh : Real.log 2/8 * ρ * (16*(N : ℝ)/5)^2 = (32/25)*Real.log 2 := by
      dsimp [ρ,inverseSquare]
      field_simp [h0.ne'] <;> ring
    rw [hh] at h2
    linarith only [h2,near_one_log_two_upper]
  have htriangle := abs_sub_le (renyiEntropy (1+v) q) (shannonEntropy q) (shannonEntropy p)
  linarith only [htriangle,hR,hconst,hSh]

end
end SmoothEntropyRelease
