import QuantumPath.FixedPeriodSystem

namespace QuantumPath

open scoped BigOperators

private theorem one_edge_hit : feedbackStep 1 1 0 1=Real.sin (1/128)^2 := by
  have eq : ((0 : Site 1).val - (1 : Site 1).val : ℤ).natAbs=1 := by decide
  have ne : (0 : Site 1)≠1 := by decide
  simp only [feedbackStep,if_neg ne,eq,feedbackWait,if_pos (by decide : (1 : ℕ)≤15)]
  change bornPosition 1 0 1 (1/64)=_
  rw [one_edge_hit_probability]
  norm_num

theorem one_edge_noHit (n : ℕ) :
    noHit (1 : Site 1) n (0 : Site 1)=(1-Real.sin (1/128)^2)^n := by
  have at (n : ℕ) : noHit (1 : Site 1) n 1=0 := by
    induction n with
    | zero => simp [noHit]
    | succ n ih =>
      rw [noHit,Fin.sum_univ_two]
      simp [feedbackStep,ih]
  have row := feedbackStep_total 1 (1 : Site 1) 0
  rw [Fin.sum_univ_two,one_edge_hit] at row
  have stay : feedbackStep 1 (1 : Site 1) 0 0 = 1-Real.sin (1/128)^2 := by linarith
  induction n with
  | zero => simp [noHit]
  | succ n ih =>
    rw [noHit,Fin.sum_univ_two,at,ih,stay,mul_zero,add_zero,pow_succ',mul_comm]

/-- The exact geometric mean count on the one-edge path. -/
theorem one_edge_mean_measurements :
    (∑' n, remainingProbability 1 1 0 n)=1/(Real.sin (1/128)^2) := by
  have q0 : 0 ≤ 1-Real.sin (1/128)^2 := by
    have h := Real.sin_sq_add_cos_sq (1/128)
    nlinarith [sq_nonneg (Real.cos (1/128))]
  have q1 : 1-Real.sin (1/128)^2 < 1 := by
    have sin : 0 < Real.sin (1/128) := Real.sin_pos_of_pos_of_lt_pi (by norm_num)
      ((by norm_num : (1/128 : ℝ)<3).trans Real.pi_gt_three)
    nlinarith [sq_pos_of_pos sin]
  simp_rw [← noHit_eq_remaining,one_edge_noHit]
  rw [tsum_geometric_of_lt_one q0 q1]
  ring

theorem one_edge_mean_evolution (a : ℝ) (a0 : 0 < a) :
    (∑' n, meanWait 1 1 0 a n) = (1/(64*a))/(Real.sin (1/128)^2) := by
  have h (n : ℕ) : meanWait 1 1 0 a n = (1/(64*a))*remainingProbability 1 1 0 n := by
    unfold meanWait remainingProbability
    rw [Fin.sum_univ_two,Fin.sum_univ_two]
    have eq : ((0 : Site 1).val - (1 : Site 1).val : ℤ).natAbs=1 := by decide
    simp [eq,nominalWait,mul_comm]
  simp_rw [h]
  rw [tsum_mul_left,one_edge_mean_measurements]
  ring

end QuantumPath
