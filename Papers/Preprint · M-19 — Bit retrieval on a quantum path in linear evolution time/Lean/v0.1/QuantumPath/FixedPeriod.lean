import QuantumPath.GuardedRetrieval
import QuantumPath.AdaptiveExposure

namespace QuantumPath

open scoped BigOperators

theorem one_edge_amplitude (t : ℝ) :
    spectralFlow 1 t (1 : Site 1) (0 : Site 1) =
      -Complex.I * (Real.sin (t/2) : ℂ) := by
  have a0 : modeAngle 1 (0 : Site 1) = Real.pi/3 := by simp [modeAngle]; ring
  have a1 : modeAngle 1 (1 : Site 1) = 2*Real.pi/3 := by norm_num [modeAngle]; ring
  have sin2 : Real.sin (2*Real.pi/3) = Real.sqrt 3/2 := by
    rw [show 2*Real.pi/3 = Real.pi-Real.pi/3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have sin4 : Real.sin (4*Real.pi/3) = -(Real.sqrt 3/2) := by
    rw [show 4*Real.pi/3 = Real.pi/3+Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  have cos2 : Real.cos (2*Real.pi/3) = -1/2 := by
    rw [show 2*Real.pi/3 = Real.pi-Real.pi/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have b0 : (sineMatrix 1 1 0 : ℂ) * sineMatrix 1 0 0 = 1/2 := by
    simp only [sineMatrix, a0]
    norm_num
    rw [Real.sin_pi_div_three, sin2, ← Complex.ofReal_mul]
    have sq := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
    have sq' := Real.sq_sqrt (by norm_num : 0 ≤ (2/3 : ℝ))
    exact_mod_cast (show _ = (1/2 : ℝ) by nlinarith)
  have b1 : (sineMatrix 1 1 1 : ℂ) * sineMatrix 1 0 1 = -1/2 := by
    simp only [sineMatrix, a1]
    norm_num
    rw [show 2*(2*Real.pi/3)=4*Real.pi/3 by ring, sin2, sin4, ← Complex.ofReal_mul]
    have sq := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
    have sq' := Real.sq_sqrt (by norm_num : 0 ≤ (2/3 : ℝ))
    exact_mod_cast (show _ = (-1/2 : ℝ) by nlinarith)
  unfold spectralFlow
  rw [Fin.sum_univ_two, b0, b1]
  simp only [modeEigenvalue, a0, a1, Real.cos_pi_div_three, cos2, ← Complex.ofReal_sin,
    Complex.sin, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_neg]
  rw [show (-Complex.I*(t : ℂ))*(1/2) = -((t : ℂ)/2)*Complex.I by ring,
    show (-Complex.I*(t : ℂ))*(-1/2) = ((t : ℂ)/2)*Complex.I by ring]
  linear_combination (Complex.exp (-((t : ℂ)/2)*Complex.I)-Complex.exp (((t : ℂ)/2)*Complex.I)) *
    Complex.I_mul_I / 2

theorem one_edge_hit_probability (t : ℝ) :
    bornPosition 1 0 1 t = Real.sin (t/2)^2 := by
  simp [bornPosition, one_edge_amplitude, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]

private theorem adjacent_power_two_zero (N : ℕ) (i j : Site N) (edge : separation i j = 1) :
    (generator N^2) i j = 0 := by
  rw [pow_two, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases ik : separation i k = 1
  · have forbid : separation k j ≠ 1 := by
      intro kj
      rcases separation_eq_one.mp ik with a|a <;>
        rcases separation_eq_one.mp kj with b|b <;>
        rcases separation_eq_one.mp edge with c|c <;> omega
    simp [generator, forbid]
  · simp [generator, ik]

private theorem factorial_shift_four (n : ℕ) : 6 * 4^n ≤ (n+3).factorial := by
  induction n with
  | zero => norm_num [Nat.factorial]
  | succ n ih =>
    rw [Nat.succ_add, Nat.factorial_succ, pow_succ]
    rw [Nat.mul_assoc, Nat.mul_comm _ 4]
    exact Nat.mul_le_mul (by omega) ih

/-- At the fixed-period wait z=1, every available neighbor has
positive transition probability. The proof also gives a uniform
amplitude bound using the vanishing quadratic term. -/
theorem fixed_period_neighbor_amplitude (N : ℕ) (i j : Site N) (adj : separation i j = 1) :
    (5/18 : ℝ) ≤ ‖spectralFlow N 1 i j‖ := by
  let a (n : ℕ) := exponentialCoeff 1 n * (generator N^n) i j
  have magnitude (n : ℕ) : ‖a n‖ ≤ 1/(n.factorial : ℝ) := by
    have entry := paddedPower_norm N n i.val j.val
    rw [paddedPower, dif_pos ⟨Nat.le_of_lt_succ i.isLt, Nat.le_of_lt_succ j.isLt⟩] at entry
    have ac : ‖exponentialCoeff 1 n‖ = 1/(n.factorial : ℝ) := by
      simp [exponentialCoeff, norm_div, norm_pow, Complex.norm_I]
    rw [show ‖a n‖ = ‖exponentialCoeff 1 n‖*‖(generator N^n) i j‖ by simp [a,norm_mul], ac]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left entry (by positivity)
  have summable : Summable a :=
    Summable.of_norm_bounded (by
      first | simpa using (Real.summable_pow_div_factorial (1 : ℝ)) | exact?) magnitude
  have a0 : a 0 = 0 := by
    have ne : i ≠ j := by intro same; subst j; simp [separation] at adj
    simp [a, Matrix.one_apply, ne]
  have a1 : a 1 = -Complex.I/2 := by simp [a, exponentialCoeff, generator, adj]; ring
  have a2 : a 2 = 0 := by rw [show a 2 = exponentialCoeff 1 2 * (generator N^2) i j from rfl,
    adjacent_power_two_zero N i j adj, mul_zero]
  have eq : spectralFlow N 1 i j = -Complex.I/2 + ∑' n, a (n+3) := by
    rw [← amplitudeSeries_spectral]
    change (∑' n, a n) = _
    have h := summable.sum_add_tsum_nat_add 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at h
    simpa [a0,a1,a2] using h.symm
  have tail : ‖∑' n, a (n+3)‖ ≤ 2/9 := by
    let g (n : ℕ) := (1/6 : ℝ)*(1/4 : ℝ)^n
    have gs : Summable g := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have b (n : ℕ) : ‖a (n+3)‖ ≤ g n := by
      apply (magnitude (n+3)).trans
      have h : (6 : ℝ)*4^n ≤ ((n+3).factorial : ℝ) := by exact_mod_cast factorial_shift_four n
      calc
        _ ≤ 1/((6 : ℝ)*4^n) := one_div_le_one_div_of_le (by positivity) h
        _ = _ := by unfold g; rw [div_pow, one_pow]; field_simp <;> ring
    have hs := Summable.of_nonneg_of_le (fun n => norm_nonneg (a (n+3))) b gs
    have bound := norm_tsum_le_tsum_norm hs
    apply bound.trans ((hs.tsum_le_tsum b gs).trans_eq ?_)
    unfold g
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have reverse := norm_sub_le (spectralFlow N 1 i j) (∑' n, a (n+3))
  rw [show spectralFlow N 1 i j-(∑' n, a (n+3)) = -Complex.I/2 by rw [eq]; ring,
    show ‖-Complex.I/2‖ = (1/2 : ℝ) by norm_num] at reverse
  linarith only [reverse,tail]

theorem fixed_period_neighbor_positive (N : ℕ) (i j : Site N) (adj : separation i j = 1) :
    0 < bornPosition N i j 1 := by
  unfold bornPosition
  have h := fixed_period_neighbor_amplitude N j i (by simpa [separation_comm] using adj)
  exact sq_pos_of_pos ((by norm_num : (0 : ℝ) < 5/18).trans_le h)

end QuantumPath
