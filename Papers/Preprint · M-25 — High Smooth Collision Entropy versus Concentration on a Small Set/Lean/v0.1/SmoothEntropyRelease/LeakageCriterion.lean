import SmoothEntropyRelease.MajorityReduction

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Shannon entropy dominates collision entropy for normalized laws,
including laws with zero probabilities. -/
theorem shannon_ge_collision {p : X → ℝ} (hp : probability p) :
    -(Real.log (collisionMass p) / Real.log 2) ≤ shannonEntropy p := by
  classical
  let C := collisionMass p
  have hC : 0 < C := by
    obtain ⟨x, hx⟩ : ∃ x, 0 < p x := by
      by_contra! h
      have hz : ∑ x, p x = 0 := sum_eq_zero fun x _ => le_antisymm (h x) (hp.1 x)
      linarith [hp.2]
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨x, mem_univ _, sq_pos_of_pos hx⟩
  have point (x : X) :
      p x * Real.log (p x) ≤ p x * Real.log C + (p x ^ 2 / C - p x) := by
    rcases eq_or_lt_of_le (hp.1 x) with hx | hx
    · simp [← hx]
    · have hl := Real.log_le_sub_one_of_pos (div_pos hx hC)
      rw [Real.log_div hx.ne' hC.ne'] at hl
      have hm := mul_le_mul_of_nonneg_left hl hx.le
      have hr : p x * (p x / C - 1) = p x ^ 2 / C - p x := by
        field_simp [hC.ne'] <;> ring
      rw [hr] at hm
      linarith only [hm]
  have hsum := sum_le_sum (s := (univ : Finset X)) (fun x _ => point x)
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_div, hp.2, one_mul] at hsum
  change _ ≤ Real.log C + (C / C - 1) at hsum
  rw [div_self hC.ne', sub_self, add_zero] at hsum
  rw [shannon_cost_identity, neg_div]
  exact div_le_div_of_nonneg_right (neg_le_neg hsum) ((Real.log_pos (by norm_num)).le)

theorem relative_uniform_eq_deficit [Nonempty X] {p : X → ℝ} (hp : probability p) :
    relativeEntropyNat p (fun _ => uniformHeight X) / Real.log 2 =
      Real.logb 2 (Fintype.card X : ℝ) - shannonEntropy p := by
  let D := (Fintype.card X : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoint (x : X) :
      p x * Real.log (p x / uniformHeight X) =
        p x * Real.log (p x) + p x * Real.log D := by
    rcases eq_or_lt_of_le (hp.1 x) with hx | hx
    · simp [← hx]
    · unfold uniformHeight
      change p x * Real.log (p x / (1 / D)) = _
      rw [div_div_eq_mul_div, div_one, Real.log_mul hx.ne' hD.ne', mul_add]
  unfold relativeEntropyNat
  simp_rw [hpoint, sum_add_distrib, ← sum_mul, hp.2, one_mul]
  rw [shannon_cost_identity]
  unfold Real.logb
  ring

private theorem ln_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.log_lt_sub_one_of_pos (show 0 < (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) ≠ 1 by norm_num)
  rw [one_div, Real.log_inv] at h
  linarith

/-- The high-side public hash deficit is at most log₂(1+z) before
accounting for the coupling's entropy loss. -/
theorem high_hash_deficit_bound [Nonempty X] {p : X → ℝ} {z : ℝ}
    (hp : probability p) (hz : 0 ≤ z)
    (collision : (Fintype.card X : ℝ) * collisionMass p ≤ 1 + z) :
    Real.logb 2 (Fintype.card X : ℝ) - shannonEntropy p ≤ Real.logb 2 (1 + z) := by
  let D := (Fintype.card X : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hc : 0 < collisionMass p := by
    obtain ⟨x, hx⟩ : ∃ x, 0 < p x := by
      by_contra! h
      have hz : ∑ x, p x = 0 := sum_eq_zero fun x _ => le_antisymm (h x) (hp.1 x)
      linarith [hp.2]
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨x, mem_univ _, sq_pos_of_pos hx⟩
  have h := Real.log_le_log (mul_pos hD hc) collision
  rw [Real.log_mul hD.ne' hc.ne'] at h
  have hd := div_le_div_of_nonneg_right h (Real.log_pos (by norm_num)).le
  have hshannon := shannon_ge_collision hp
  unfold Real.logb
  dsimp [D] at hd
  rw [add_div] at hd
  linarith only [hd, hshannon]

/-- The grouped low-side bound applies from a lower event mass p₀ and
an upper uniform mass z, rather than requiring the exact two masses. -/
theorem low_hash_deficit_bound [Nonempty X] {p : X → ℝ}
    (hp : probability p) (A : Finset X) (ha : A.Nonempty) (hac : Aᶜ.Nonempty)
    {p₀ z : ℝ} (hp₀ : 0 < p₀) (hz : 0 < z) (hgap : 8 * z ≤ p₀)
    (mass : p₀ ≤ groupMass A p)
    (small : groupMass A (fun _ => uniformHeight X) ≤ z) :
    p₀ * (Real.logb 2 (p₀ / z) - 1 / Real.log 2) ≤
      Real.logb 2 (Fintype.card X : ℝ) - shannonEntropy p := by
  let u : X → ℝ := fun _ => uniformHeight X
  have hD : (Fintype.card X : ℝ) ≠ 0 := by positivity
  have hU : probability u := by
    refine ⟨fun _ => by unfold u uniformHeight; positivity, ?_⟩
    simp [u, uniformHeight, hD]
  have hu : ∀ x, 0 < u x := fun _ => by unfold u uniformHeight; positivity
  let a := groupMass A p
  let b := groupMass A u
  have ha0 : 0 < a := hp₀.trans_le mass
  have hb0 : 0 < b := by
    obtain ⟨x, hx⟩ := ha
    exact sum_pos' (fun i _ => (hu i).le) ⟨x, hx, hu x⟩
  have ha1 : a ≤ 1 := (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun i _ _ => hp.1 i)).trans_eq hp.2
  have hbc : 0 < groupMass Aᶜ u := by
    obtain ⟨x, hx⟩ := hac
    exact sum_pos' (fun i _ => (hu i).le) ⟨x, hx, hu x⟩
  have hb1 : b < 1 := by
    have h := sum_compl_add_sum A u
    change groupMass Aᶜ u + b = _ at h
    rw [hU.2] at h
    linarith
  have hratio : p₀ / z ≤ a / b := by
    exact (div_le_div_of_nonneg_right mass hz.le).trans (div_le_div_of_nonneg_left ha0.le hb0 small)
  have hlog := Real.log_le_log (div_pos hp₀ hz) hratio
  have h8 : (8 : ℝ) ≤ p₀ / z := (le_div_iff₀ hz).2 (by linarith)
  have hlog8 := Real.log_le_log (by norm_num : (0 : ℝ) < 8) h8
  rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow] at hlog8
  have hlogPos : 0 ≤ Real.log (p₀ / z) - 1 := by linarith [ln_two_gt_half]
  have hmul : p₀ * (Real.log (p₀ / z) - 1) ≤ a * (Real.log (a / b) - 1) :=
    (mul_le_mul_of_nonneg_right mass hlogPos).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hlog 1) ha0.le)
  have hbin := binary_deficit_lower ha0.le ha1 hb0 hb1
  have hgroup := relative_entropy_binary_group hp hU hu A ha hac
  have h := div_le_div_of_nonneg_right (hmul.trans (hbin.trans hgroup)) ((Real.log_pos (by norm_num)).le)
  rw [relative_uniform_eq_deficit hp] at h
  unfold Real.logb
  exact h.trans' (by ring_nf; exact le_rfl)

theorem coupling_failure_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (b : ℕ) :
    1 - (1 - ρ) ^ b ≤ b * ρ := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith only [ih, mul_nonneg hρ (sub_nonneg.mpr
        (pow_le_one₀ (sub_nonneg.mpr hρ') (sub_le_self _ hρ) b))]

/-- Exact numeric gap of Proposition leak-criterion after the
coupling term has been bounded by one normalized hash unit. -/
theorem leakage_amplification {z p highDef lowDef R L k : ℝ}
    (hz : 0 < z) (hpz : 8 * z ≤ p) (hR : 0 < R) (units : R * z = 1)
    (high : highDef ≤ Real.logb 2 (1 + z) + z)
    (low : p * (Real.logb 2 (p / z) - 1 / Real.log 2) ≤ lowDef)
    (threshold : k = R * L - 5) :
    k + 1 < R * (L - highDef) ∧ R * (L - lowDef) < k - 1 := by
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 < p := by linarith
  have hh : Real.logb 2 (1 + z) < 2 * z := by
    unfold Real.logb
    apply (div_lt_iff₀ hln).2
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + z by linarith)
    have hs := mul_pos (show 0 < 2 * z by linarith)
      (sub_pos.mpr ln_two_gt_half)
    nlinarith only [hl, hs]
  have hi : 3 ≤ Real.logb 2 (p / z) := by
    unfold Real.logb
    apply (le_div_iff₀ hln).2
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 8) ((le_div_iff₀ hz).2 (by linarith : 8 * z ≤ p))
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow] at h
    exact_mod_cast h
  have hc : 1 / Real.log 2 < 2 := (div_lt_iff₀ hln).2 (by linarith [ln_two_gt_half])
  have hlow : 8 * z ≤ lowDef := by
    have he := mul_le_mul_of_nonneg_left
      (show 1 ≤ Real.logb 2 (p / z) - 1 / Real.log 2 by linarith) hp.le
    linarith
  have H := mul_lt_mul_of_pos_left (show highDef < 3 * z by linarith) hR
  have N := mul_le_mul_of_nonneg_left hlow hR.le
  rw [threshold]
  constructor <;> nlinarith only [H, N, units]

end
end SmoothEntropyRelease
