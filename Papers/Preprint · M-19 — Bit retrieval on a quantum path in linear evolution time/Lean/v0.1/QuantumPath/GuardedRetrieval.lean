import QuantumPath.FeedbackCaps

namespace QuantumPath

open scoped BigOperators

noncomputable def noHit {N : ℕ} (target : Site N) : ℕ → Site N → ℝ
  | 0, x => if x=target then 0 else 1
  | n+1, x => ∑ y, feedbackStep N target x y * noHit target n y

theorem noHit_eq_remaining {N : ℕ} (target : Site N) (n : ℕ) (x : Site N) :
    noHit target n x = remainingProbability N target x n := by
  induction n generalizing x with
  | zero =>
    by_cases done : x=target
    · simp [noHit, remainingProbability, positionLaw, done]
    · simp [noHit, remainingProbability, positionLaw, done]
  | succ n ih =>
    simp only [noHit, ih, remainingProbability, positionLaw_first]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases done : y=target
    · simp [done]
    · simp [done]

theorem noHit_nonnegative {N : ℕ} (target : Site N) (n : ℕ) (x : Site N) :
    0 ≤ noHit target n x := by
  rw [noHit_eq_remaining, remainingProbability]
  exact Finset.sum_nonneg fun y _ => by
    split
    · exact le_rfl
    · exact positionLaw_nonneg _ _ _ _ _

/-- Failure probability of the actual two-counter guard. Its
recursive calls use the same transition rows as the exact policy. -/
noncomputable def guardedFailure {N : ℕ} (target : Site N) : ℕ → ℕ → Site N → ℝ
  | 0, _, x => if x=target then 0 else 1
  | n+1, b, x =>
    if x=target then 0
    else if b < tickCharge target x then 1
    else ∑ y, feedbackStep N target x y * guardedFailure target n (b-tickCharge target x) y

/-- The exact guard priority is reflected in this failure comparison.
The last allowed measurement can reach the target regardless of
which counter would otherwise be exhausted next. -/
theorem guardedFailure_union {N : ℕ} (target : Site N) (m b : ℕ) (x : Site N) :
    guardedFailure target m b x ≤ chargeTail target (m+1) b x+noHit target m x := by
  induction m generalizing b x with
  | zero => simpa only [guardedFailure, noHit] using
      le_add_of_nonneg_left (chargeTail_bounds target 1 b x).1
  | succ m ih =>
    rw [guardedFailure]
    by_cases done : x=target
    · rw [if_pos done]
      exact add_nonneg (chargeTail_bounds _ _ _ _).1 (noHit_nonnegative _ _ _)
    · rw [if_neg done, chargeTail]
      by_cases stop : b < tickCharge target x
      · rw [if_pos stop, if_pos stop]
        exact le_add_of_nonneg_right (noHit_nonnegative _ _ _)
      · rw [if_neg stop, if_neg stop, noHit, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro y _
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (ih _ y) (feedbackStep_nonneg _ _ _ _)

theorem guarded_retrieval_failure {N : ℕ} (Np : 0 < N) (target start : Site N) (h L : ℕ)
    (address : N ≤ 2^L) :
    guardedFailure target (2^26*(h+1+(L+1)/2)) ((h+1)*(2^31+16)*N) start ≤ (1/2 : ℝ)^h := by
  have h := guardedFailure_union target (2^26*(h+1+(L+1)/2)) ((h+1)*(2^31+16)*N) start
  rw [noHit_eq_remaining] at h
  exact guard_failure_union _ _ _ _ (capped_tick_tail Np target start _ _)
    (measurement_budget_tail N target start _ L address) h

end QuantumPath
