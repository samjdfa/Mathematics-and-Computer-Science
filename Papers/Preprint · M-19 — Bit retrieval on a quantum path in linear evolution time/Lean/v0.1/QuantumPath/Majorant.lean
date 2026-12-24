import Mathlib

namespace QuantumPath

/-- The pointwise quartic majorant in `lem:majorant`. -/
theorem sqrt_abs_majorant (y : ℝ) :
    Real.sqrt |1 - y| ≤ 1 - y / 2 - y ^ 2 / 16 + y ^ 4 / 4 := by
  by_cases hy : y ≤ 1
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - y)]
    let s := Real.sqrt (1 - y)
    change s ≤ _
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = 1 - y := Real.sq_sqrt (by linarith)
    have tangent : s ≤ 1 - y / 2 := by
      nlinarith [sq_nonneg (s - 1)]
    by_cases small : -(1 / 2 : ℝ) ≤ y ∧ y ≤ 1 / 2
    · have bs : s ≤ 3 / 2 := by
        by_contra! h
        nlinarith [mul_pos (sub_pos.mpr h) (show 0 < s + 3 / 2 by linarith)]
      let D : ℝ := 2 * (1 + s) ^ 2
      have hD : 0 < D := by dsimp [D]; positivity
      have upperD : D ≤ 16 := by
        dsimp [D]
        nlinarith [mul_nonneg (show 0 ≤ 3 / 2 - s by linarith)
          (show 0 ≤ 7 / 2 + s by linarith)]
      have identity : D * (1 - y / 2 - s) = y ^ 2 := by
        calc
          _ = (1 + s) ^ 2 * (1 - s) ^ 2 := by
            have hy' : y = 1 - s ^ 2 := by linarith
            rw [hy']
            dsimp [D]
            ring
          _ = (1 - s ^ 2) ^ 2 := by ring
          _ = y ^ 2 := by rw [hs2]; ring
      have gain : y ^ 2 / 16 ≤ 1 - y / 2 - s := by
        by_contra! gap
        have h₁ := mul_lt_mul_of_pos_left gap hD
        have h₂ := mul_le_mul_of_nonneg_right upperD
          (show 0 ≤ y ^ 2 / 16 by positivity)
        rw [identity] at h₁
        nlinarith
      linarith [show 0 ≤ y ^ 4 / 4 by positivity]
    · have large : 1 / 4 ≤ y ^ 2 := by
        rcases not_and_or.mp small with left | right
        · have hl : y < -(1 / 2 : ℝ) := lt_of_not_ge left
          nlinarith [mul_nonneg (show 0 ≤ -y - 1 / 2 by linarith)
            (show 0 ≤ -y + 1 / 2 by linarith)]
        · have hr : 1 / 2 < y := lt_of_not_ge right
          nlinarith [mul_nonneg (show 0 ≤ y - 1 / 2 by linarith)
            (show 0 ≤ y + 1 / 2 by linarith)]
      have correction := mul_nonneg (sq_nonneg y) (show 0 ≤ 4 * y ^ 2 - 1 by linarith)
      nlinarith only [correction, tangent]
  · have hy' : 1 ≤ y := le_of_lt (lt_of_not_ge hy)
    rw [abs_of_nonpos (by linarith : 1 - y ≤ 0), neg_sub]
    let s := Real.sqrt (y - 1)
    change s ≤ _
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = y - 1 := Real.sq_sqrt (by linarith)
    have bound : s ≤ y / 2 := by
      by_contra! h
      nlinarith [sq_nonneg (y - 2),
        mul_pos (sub_pos.mpr h) (show 0 < s + y / 2 by linarith)]
    by_cases middle : y ≤ 2
    · have y4 : 4 * y - 3 ≤ y ^ 4 := by
        have h := mul_nonneg (sq_nonneg (y - 1))
          (show 0 ≤ y ^ 2 + 2 * y + 3 by nlinarith [sq_nonneg y])
        nlinarith only [h]
      have y2 : y ^ 2 ≤ 4 := by
        nlinarith [mul_nonneg (show 0 ≤ 2 - y by linarith) (show 0 ≤ 2 + y by linarith)]
      linarith
    · have large : 2 < y := lt_of_not_ge middle
      have y2 : 2 * y ≤ y ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ y by linarith) (show 0 ≤ y - 2 by linarith)]
      have y4 : y ^ 2 ≤ y ^ 4 / 4 := by
        nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ y ^ 2 - 4 by linarith)]
      linarith

open scoped BigOperators

/-- Averaging the majorant retains the first, second, and fourth moments. -/
theorem mean_sqrt_abs_majorant {S : Type} [Fintype S] (p y : S → ℝ)
    (nonneg : ∀ j, 0 ≤ p j) (mass : ∑ j, p j = 1) :
    (∑ j, p j * Real.sqrt |1 - y j|) ≤
      1 - (∑ j, p j * y j) / 2 - (∑ j, p j * (y j)^2) / 16 +
        (∑ j, p j * (y j)^4) / 4 := by
  calc
    _ ≤ ∑ j, p j * (1 - y j / 2 - (y j)^2 / 16 + (y j)^4 / 4) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sqrt_abs_majorant (y j)) (nonneg j)
    _ = _ := by
      simp only [mul_add, mul_sub, mul_one, ← mul_div_assoc, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_div, mass]

end QuantumPath
