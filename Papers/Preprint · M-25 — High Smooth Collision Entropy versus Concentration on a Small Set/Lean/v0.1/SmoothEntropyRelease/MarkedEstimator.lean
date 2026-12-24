import SmoothEntropyRelease.TrimmedCollision

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

def markError (p u : ℝ) (marked : Bool) : ℝ :=
  (if marked then (p - u) ^ 2 else 0) - pos (p - u) ^ 2

theorem markError_absolute {p u : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (b : Bool) :
    -1 ≤ markError p u b ∧ markError p u b ≤ 1 := by
  have hsq : (p - u) ^ 2 ≤ 1 := by
    have hlo : 0 ≤ 1 - (p - u) := by linarith
    have hhi : 0 ≤ 1 + (p - u) := by linarith
    nlinarith only [mul_nonneg hlo hhi]
  have hpos : (pos (p - u)) ^ 2 ≤ 1 := by
    unfold pos
    rcases le_total p u with h | h
    · rw [max_eq_right (sub_nonpos.mpr h)]
      norm_num
    · simpa [max_eq_left (sub_nonneg.mpr h)] using hsq
  cases b <;> simp only [markError, if_true, Bool.false_eq_true, if_false] <;>
    constructor <;> nlinarith only [hsq, hpos, sq_nonneg (p - u), sq_nonneg (pos (p - u))]

/-- A good multiplicative estimate never misses a mass above u, and a
false-positive mark can subtract only a bounded square below u. -/
theorem markError_good {p u est γ : ℝ} (hp : 0 ≤ p) (hγ : 1 ≤ γ)
    (lo : p / γ ≤ est) (hi : est ≤ γ * p) :
    0 ≤ markError p u (decide (u / γ ≤ est)) ∧
    markError p u (decide (u / γ ≤ est)) ≤
      if p < u then (γ ^ 2 - 1) ^ 2 * p ^ 2 else 0 := by
  have hγ0 : 0 < γ := by linarith
  rcases lt_or_ge p u with h | h
  · simp only [if_pos h, markError, pos, max_eq_right (sub_nonpos.mpr h.le), zero_pow,
      Nat.reduceEqDiff, sub_zero]
    by_cases marked : u / γ ≤ est
    · simp only [decide_eq_true_eq.mpr marked, if_true]
      refine ⟨sq_nonneg _, ?_⟩
      have hup := (div_le_iff₀ hγ0).1 (marked.trans hi)
      have hineq : u - p ≤ (γ ^ 2 - 1) * p := by nlinarith only [hup]
      have hs := pow_le_pow_left₀ (sub_nonneg.mpr h.le) hineq 2
      rw [mul_pow] at hs
      simpa only [neg_sub, neg_sq] using hs
    · simp only [decide_eq_false_iff_not.mpr marked, Bool.false_eq_true, if_false, le_refl, true_and]
      positivity
  · have hm : u / γ ≤ est := (div_le_div_of_nonneg_right h hγ0.le).trans lo
    simp [not_lt.mpr h, markError, hm, pos, max_eq_left (sub_nonneg.mpr h)]

/-- The admissible mark error on the good outcomes is controlled by the
trimmed mass at the optimal height. -/
theorem near_height_mark_error {p u w est γ : ℝ} (hp : 0 ≤ p) (hw : 0 ≤ w)
    (hγ : 1 ≤ γ) (hu : u ≤ γ * w) (lo : p / γ ≤ est) (hi : est ≤ γ * p) :
    0 ≤ markError p u (decide (u / γ ≤ est)) ∧
    markError p u (decide (u / γ ≤ est)) ≤
      (γ ^ 2 * (γ ^ 2 - 1) ^ 2) * (min p w) ^ 2 := by
  obtain ⟨h₀, h₁⟩ := markError_good hp hγ lo hi
  refine ⟨h₀, h₁.trans ?_⟩
  split
  · rename_i hpu
    have hmul : p ≤ γ * min p w := by
      rcases le_total p w with h | h
      · rw [min_eq_left h]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hγ) hp]
      · rw [min_eq_right h]
        exact hpu.le.trans hu
    have hs := pow_le_pow_left₀ hp hmul 2
    rw [mul_pow] at hs
    calc
      _ ≤ (γ ^ 2 - 1) ^ 2 * (γ ^ 2 * (min p w) ^ 2) :=
        mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ = _ := by ring
  · positivity

/-- The exact constant margin for the oracle estimator at gamma = 9/8. -/
theorem mark_constant :
    1 - ((9 / 8 : ℝ) - 1) ^ 2 -
      (9 / 8 : ℝ) ^ 2 * ((9 / 8 : ℝ) ^ 2 - 1) ^ 2 ≥ 7 / 8 := by
  norm_num

theorem marked_oracle_gap {G τ error : ℝ} {B : Type*} (value : B → ℝ) (best : B)
    (hτ : 0 < τ) (err : error ≤ τ / 64)
    (upper : ∀ u, value u ≤ G + error)
    (near : 7 / 8 * G - error ≤ value best) :
    (G ≤ τ / 2 → ∀ u, ¬ τ < value u) ∧
      (3 * τ / 2 ≤ G → ∃ u, τ < value u) := by
  constructor
  · intro h u
    have hu := upper u
    linarith
  · intro h
    exact ⟨best, by linarith⟩

end
end SmoothEntropyRelease
