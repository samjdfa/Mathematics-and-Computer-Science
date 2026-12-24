import QuantumPath.ShortContraction
import QuantumPath.TimeBounds

namespace QuantumPath

open Filter
open scoped BigOperators Topology

noncomputable def feedbackStep (N : ℕ) (target : Site N) (from to : Site N) : ℝ :=
  if from = target then (if to = target then 1 else 0)
  else ‖spectralFlow N (feedbackWait ((from.val : ℤ)-target.val).natAbs) to from‖^2

theorem feedbackStep_nonneg (N : ℕ) (target from to : Site N) :
    0 ≤ feedbackStep N target from to := by
  unfold feedbackStep
  split
  · split <;> norm_num
  · positivity

theorem feedbackStep_total (N : ℕ) (target from : Site N) : ∑ to, feedbackStep N target from to = 1 := by
  by_cases eq : from = target
  · simp [feedbackStep, eq]
  · simp only [feedbackStep, if_neg eq, ← amplitudeSeries_spectral, amplitudeSeries_mass]

noncomputable def positionLaw (N : ℕ) (target start : Site N) : ℕ → Site N → ℝ
  | 0, site => if site = start then 1 else 0
  | n+1, site => ∑ before, positionLaw N target start n before * feedbackStep N target before site

theorem positionLaw_nonneg (N : ℕ) (target start : Site N) (n : ℕ) (site : Site N) :
    0 ≤ positionLaw N target start n site := by
  induction n generalizing site with
  | zero => unfold positionLaw; split <;> norm_num
  | succ n ih => exact Finset.sum_nonneg fun j _ => mul_nonneg (ih j) (feedbackStep_nonneg N target j site)

theorem positionLaw_total (N : ℕ) (target start : Site N) (n : ℕ) :
    ∑ site, positionLaw N target start n site = 1 := by
  induction n with
  | zero => simp [positionLaw]
  | succ n ih =>
    simp only [positionLaw]
    rw [Finset.sum_comm]
    simpa only [← Finset.mul_sum, feedbackStep_total, mul_one] using ih

noncomputable def meanPotential (N : ℕ) (target start : Site N) (n : ℕ) : ℝ :=
  ∑ j, positionLaw N target start n j * Real.sqrt (displacement j.val target.val)

noncomputable def remainingProbability (N : ℕ) (target start : Site N) (n : ℕ) : ℝ :=
  ∑ j, if j = target then 0 else positionLaw N target start n j

noncomputable def meanWait (N : ℕ) (target start : Site N) (a : ℝ) (n : ℕ) : ℝ :=
  ∑ j, positionLaw N target start n j * nominalWait a ((j.val : ℤ)-target.val).natAbs

noncomputable def feedbackAlpha : ℝ := (2 : ℝ)^(-(26 : ℤ))
noncomputable def feedbackRho : ℝ := 1-feedbackAlpha

theorem distance_as_natAbs (x y : ℕ) :
    displacement x y = (((x : ℤ)-y).natAbs : ℝ) := by
  rw [displacement, Int.cast_natAbs]
  push_cast
  rfl

theorem feedback_one_step (N : ℕ) (target from : Site N) :
    (∑ to, feedbackStep N target from to * Real.sqrt (displacement to.val target.val)) ≤
      feedbackRho * Real.sqrt (displacement from.val target.val) := by
  by_cases eq : from = target
  · subst from
    rw [show displacement target.val target.val = 0 by simp [displacement], Real.sqrt_zero, mul_zero]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro i _
    by_cases at : i = target
    · simp [feedbackStep, at, displacement]
    · simp [feedbackStep, at]
  · simpa only [feedbackStep, if_neg eq, feedbackRho, feedbackAlpha, pathPotential, mul_comm] using
      finite_feedback_contraction N from target eq

theorem meanPotential_step (N : ℕ) (target start : Site N) (n : ℕ) :
    meanPotential N target start (n+1) ≤ feedbackRho * meanPotential N target start n := by
  unfold meanPotential
  simp only [positionLaw, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Finset.mul_sum (a := feedbackRho)]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (feedback_one_step N target j) (positionLaw_nonneg N target start n j)

theorem remaining_le_potential (N : ℕ) (target start : Site N) (n : ℕ) :
    remainingProbability N target start n ≤ meanPotential N target start n := by
  unfold remainingProbability meanPotential
  apply Finset.sum_le_sum
  intro j _
  by_cases done : j = target
  · simp only [done, if_true]
    positivity [positionLaw_nonneg N target start n target]
  · rw [if_neg done]
    have one : 1 ≤ Real.sqrt (displacement j.val target.val) := by
      rw [distance_as_natAbs, ← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      have nz : ((j.val : ℤ)-target.val) ≠ 0 := fun eq => done (Fin.ext (by omega))
      exact_mod_cast (Int.natAbs_pos.mpr nz)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left one (positionLaw_nonneg N target start n j)

theorem feedback_measurement_tail (N : ℕ) (target start : Site N) (n : ℕ) :
    remainingProbability N target start n ≤ feedbackRho^n * Real.sqrt (displacement start.val target.val) := by
  have init : meanPotential N target start 0 = Real.sqrt (displacement start.val target.val) := by
    simp only [meanPotential, positionLaw, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single start]
    · simp
    · intro j _ ne; simp [ne]
    · simp
  rw [← init]
  exact (geometric_potential feedbackRho (by unfold feedbackRho feedbackAlpha; norm_num)
    (meanPotential N target start) (remainingProbability N target start) (meanPotential_step N target start)
    (remaining_le_potential N target start) n).2

theorem feedback_almost_sure (N : ℕ) (target start : Site N) :
    Tendsto (remainingProbability N target start) atTop (𝓝 0) := by
  have p : Tendsto (fun n : ℕ => feedbackRho^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (by unfold feedbackRho feedbackAlpha; norm_num)
      (by unfold feedbackRho feedbackAlpha; norm_num)
  have upper : Tendsto (fun n => feedbackRho^n * Real.sqrt (displacement start.val target.val))
      atTop (𝓝 0) := by simpa only [zero_mul] using p.mul_const (Real.sqrt (displacement start.val target.val))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun n => Finset.sum_nonneg fun j _ => by split
      · exact le_rfl
      · exact positionLaw_nonneg N target start n j) (feedback_measurement_tail N target start)

theorem feedback_truncated_time (N : ℕ) (target start : Site N) {a : ℝ} (ha : 0 < a) (K : ℕ) :
    (∑ n ∈ Finset.range K, meanWait N target start a n) ≤
      Real.sqrt N * Real.sqrt (displacement start.val target.val)/(4*a*feedbackAlpha) := by
  have charge (n : ℕ) : meanWait N target start a n ≤
      (Real.sqrt N/(4*a)) * meanPotential N target start n := by
    simp only [meanWait, meanPotential, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_left_comm]
    have dN : ((j.val : ℤ)-target.val).natAbs ≤ N := by
      have j' := j.isLt
      have t' := target.isLt
      omega
    rw [distance_as_natAbs]
    exact mul_le_mul_of_nonneg_left (nominalWait_le_sqrt a ha dN) (positionLaw_nonneg N target start n j)
  have init : meanPotential N target start 0 = Real.sqrt (displacement start.val target.val) := by
    simp only [meanPotential, positionLaw, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single start]
    · simp
    · intro j _ ne; simp [ne]
    · simp
  simpa only [init] using truncated_mean_time a feedbackAlpha ha
    (by unfold feedbackAlpha; positivity) N (meanPotential N target start) K
    (fun n => Finset.sum_nonneg fun j _ =>
      mul_nonneg (positionLaw_nonneg N target start n j) (Real.sqrt_nonneg _))
    (meanPotential_step N target start) (meanWait N target start a) charge

theorem feedback_expected_time (N : ℕ) (target start : Site N) {a : ℝ} (ha : 0 < a) :
    Summable (meanWait N target start a) ∧
      (∑' n, meanWait N target start a n) ≤ (2 : ℝ)^24 * N / a := by
  have nonneg (n : ℕ) : 0 ≤ meanWait N target start a n := by
    apply Finset.sum_nonneg
    intro j _
    have wait : 0 ≤ nominalWait a ((j.val : ℤ)-target.val).natAbs := by
      unfold nominalWait
      split <;> try split <;> positivity
    exact mul_nonneg (positionLaw_nonneg N target start n j) wait
  have cap (n : ℕ) : (∑ j ∈ Finset.range n, meanWait N target start a j) ≤
      (2 : ℝ)^24*N/a := by
    have dN : displacement start.val target.val ≤ N := by
      rw [distance_as_natAbs]
      exact_mod_cast (show ((start.val : ℤ)-target.val).natAbs ≤ N by
        have s := start.isLt; have t := target.isLt; omega)
    have mul := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt dN) (Real.sqrt_nonneg (N : ℝ))
    rw [Real.mul_self_sqrt (by positivity : 0 ≤ (N : ℝ))] at mul
    refine (feedback_truncated_time N target start ha n).trans
      ((div_le_div_of_nonneg_right mul (by unfold feedbackAlpha; positivity)).trans_eq ?_)
    unfold feedbackAlpha
    norm_num
    field_simp [ha.ne'] <;> ring
  have sums : Summable (meanWait N target start a) := by
    first | exact summable_of_sum_range_le nonneg cap | exact?
  exact ⟨sums, le_of_tendsto sums.hasSum.tendsto_sum_nat (Eventually.of_forall cap)⟩

end QuantumPath
