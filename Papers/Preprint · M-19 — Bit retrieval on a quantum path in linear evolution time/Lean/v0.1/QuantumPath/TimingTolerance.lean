import QuantumPath.GuardedRetrieval

namespace QuantumPath

open Set
open scoped BigOperators

theorem potential_time_lipschitz (N : ℕ) (b : Site N) (target : ℕ) (s t : ℝ) :
    |pathPotential N b target s-pathPotential N b target t| ≤ |s-t| := by
  let A := potentialMatrix N target
  let B := observableRate A
  let f (t : ℝ) := (evolvedObservable N A b t).re
  have f_eq (v : ℝ) : f v = pathPotential N b target v := by
    simp [f, A, potentialMatrix, evolvedObservable_diagonal, pathPotential,
      Complex.re_sum, Complex.mul_re]
  have d (v : ℝ) : HasDerivAt f ((evolvedObservable N B b v).re) v := by
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt v
      (restrict_complex_curve (evolvedObservable_derivative N A b (v : ℂ)))
  have Schur : SchurBound B 1 := potential_rate_schur N target
  have neg : SchurBound (-B) 1 := by
    exact ⟨fun j => by simpa [RowBound] using Schur.1 j,
      fun j => by simpa [Matrix.transpose_apply, RowBound] using Schur.2 j⟩
  have absD (v : ℝ) : |(evolvedObservable N B b v).re| ≤ 1 := by
    apply abs_le.mpr
    refine ⟨?_, evolved_schur_real_le N B 1 one_pos Schur b v⟩
    have h := evolved_schur_real_le N (-B) 1 one_pos neg b v
    simp only [evolvedObservable, mul_neg, neg_mul, Matrix.neg_apply, Complex.neg_re] at h
    linarith
  have lipschitz : LipschitzWith 1 f := by
    first
    | exact lipschitzWith_of_nnnorm_deriv_le (fun x => (d x).differentiableAt) (fun x => by
        rw [(d x).deriv]
        exact_mod_cast absD x)
    | exact?
  simpa [Real.dist_eq, f_eq] using lipschitz.dist_le_mul s t

theorem perturbed_feedback_contraction (N : ℕ) (b target : Site N) (ne : b ≠ target)
    (actual : ℝ)
    (error : |actual-feedbackWait ((b.val : ℤ)-target.val).natAbs| ≤ feedbackAlpha/2) :
    pathPotential N b target.val actual ≤
      (1-feedbackAlpha/2) * Real.sqrt (displacement b.val target.val) := by
  have stable := potential_time_lipschitz N b target.val actual
    (feedbackWait ((b.val : ℤ)-target.val).natAbs)
  have nominal := finite_feedback_contraction N b target ne
  have pos : (0 : ℝ) < feedbackAlpha := by unfold feedbackAlpha; positivity
  have one : 1 ≤ Real.sqrt (displacement b.val target.val) := by
    rw [distance_as_natAbs, ← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    have d : ((b.val : ℤ)-target.val) ≠ 0 := fun h => ne (Fin.ext (by omega))
    exact_mod_cast (Int.natAbs_pos.mpr d)
  change pathPotential N b target.val _ ≤ (1-feedbackAlpha)*_ at nominal
  have errorBound := (le_abs_self _).trans (stable.trans error)
  have scale := mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ feedbackAlpha/2)
  linarith

/-- The perturbed charge q+1 is at most 32d at every non-target site,
or zero if the guard has already reached the target. -/
theorem perturbed_tick_charge_bound {N : ℕ} (target from : Site N) (ne : from ≠ target) :
    tickCharge target from+1 ≤ 32*((from.val : ℤ)-target.val).natAbs := by
  unfold tickCharge
  rw [if_neg ne]
  have distinct : ((from.val : ℤ)-target.val) ≠ 0 := fun h => ne (Fin.ext (by omega))
  have d := Int.natAbs_pos.mpr distinct
  split <;> omega

end QuantumPath
