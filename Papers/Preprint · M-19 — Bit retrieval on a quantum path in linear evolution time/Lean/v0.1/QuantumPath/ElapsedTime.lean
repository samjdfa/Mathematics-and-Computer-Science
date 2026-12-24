import QuantumPath.InitializedController

namespace QuantumPath

open scoped BigOperators

/-- Expected paused-device overhead at observation `n`. The
conditioning on position can average any history-dependent
measurement and update latency with the stated bound. -/
noncomputable def meanLatency (N : ℕ) (target start : Site N)
    (latency : ℕ → Site N → ℝ) (n : ℕ) : ℝ :=
  ∑ j, if j=target then 0 else positionLaw N target start n j*latency n j

theorem meanLatency_bounds (N : ℕ) (target start : Site N)
    (latency : ℕ → Site N → ℝ) (ℓ : ℝ)
    (bounds : ∀ n j, 0≤latency n j ∧ latency n j≤ℓ) (n : ℕ) :
    0≤meanLatency N target start latency n ∧
      meanLatency N target start latency n≤ℓ*remainingProbability N target start n := by
  constructor
  · apply Finset.sum_nonneg
    intro j _
    split
    · exact le_rfl
    · exact mul_nonneg (positionLaw_nonneg N target start n j) (bounds n j).1
  · unfold meanLatency remainingProbability
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    split
    · simp
    · rw [mul_comm ℓ]
      exact mul_le_mul_of_nonneg_left (bounds n j).2 (positionLaw_nonneg N target start n j)

theorem feedback_remaining_summable (N : ℕ) (target start : Site N) :
    Summable (remainingProbability N target start) := by
  have ρ0 : 0≤feedbackRho := by norm_num [feedbackRho,feedbackAlpha]
  have ρ1 : feedbackRho<1 := by norm_num [feedbackRho,feedbackAlpha]
  have geom := (summable_geometric_of_lt_one ρ0 ρ1).mul_right
    (Real.sqrt (displacement start.val target.val))
  refine Summable.of_nonneg_of_le ?_ (feedback_measurement_tail N target start) geom
  intro n
  apply Finset.sum_nonneg
  intro j _
  split
  · exact le_rfl
  · exact positionLaw_nonneg N target start n j

/-- Constant per-observation overhead adds at most the latency times
the exact observation-count estimate, with the original
distance-dependent evolution cost. -/
theorem feedback_elapsed_bound (N : ℕ) (target start : Site N) (a ℓ : ℝ)
    (a0 : 0<a) (ell : 0≤ℓ) (L : ℕ)
    (addr : displacement start.val target.val≤(2 : ℝ)^L)
    (latency : ℕ → Site N → ℝ) (bounds : ∀ n j, 0≤latency n j ∧ latency n j≤ℓ) :
    (∑' n, meanWait N target start a n+meanLatency N target start latency n) ≤
      (2 : ℝ)^24*Real.sqrt N*Real.sqrt (displacement start.val target.val)/a+
        ℓ*((2 : ℝ)^26*((L+1)/2+1 : ℕ)) := by
  have evolution := (feedback_expected_time N target start a0).1
  have sr := feedback_remaining_summable N target start
  have sl := (sr.mul_left ℓ)
  have latencySum : Summable (meanLatency N target start latency) :=
    Summable.of_nonneg_of_le (fun n => (meanLatency_bounds N target start latency ℓ bounds n).1)
      (fun n => (meanLatency_bounds N target start latency ℓ bounds n).2) sl
  have h := latencySum.tsum_le_tsum (fun n => (meanLatency_bounds N target start latency ℓ bounds n).2) sl
  rw [tsum_mul_left] at h
  rw [evolution.tsum_add latencySum]
  exact add_le_add (feedback_expected_time_distance N target start a0)
    (h.trans (mul_le_mul_of_nonneg_left (feedback_measurements_distance N target start L addr) ell))

private theorem delay_list_bound (delays : List ℝ) (ℓ : ℝ)
    (bound : ∀ t∈delays, t≤ℓ) : delays.sum≤(delays.length : ℝ)*ℓ := by
  induction delays with
  | nil => simp
  | cons t delays ih =>
    have e := add_le_add (bound t List.mem_cons_self)
      (ih (fun u hu => bound u (List.mem_cons_of_mem _ hu)))
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.sum_cons,add_mul,one_mul]
    exact e.trans_eq (add_comm _ _)

/-- The tracewise bound counts the actual completed measurements.
The measured position remains fixed throughout these delays. -/
theorem guarded_elapsed_bound {N : ℕ} (target start : Site N)
    (ys : List (Site N)) (B M : ℕ) (a ℓ : ℝ) (a0 : 0<a) (ell : 0≤ℓ)
    (delays : List ℝ)
    (count : delays.length≤(runGuardTrace target start ys B M).measurements)
    (bound : ∀ t∈delays, t≤ℓ) :
    ((runGuardTrace target start ys B M).charged : ℝ)/(64*a)+delays.sum≤
      (B : ℝ)/(64*a)+ℓ*M := by
  have cap := runGuardTrace_cost target start ys B M
  have obs : (delays.length : ℝ)≤M := by exact_mod_cast count.trans cap.2.2.1
  have ticks := runGuardTrace_elapsed target start ys a a0 B M
  exact add_le_add ticks ((delay_list_bound delays ℓ bound).trans
    ((mul_le_mul_of_nonneg_right obs ell).trans_eq (mul_comm _ _)))

end QuantumPath
