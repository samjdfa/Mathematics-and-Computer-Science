import QuantumPath.FinitePropagation

namespace QuantumPath

open MeasureTheory

private theorem sin_multiple_pi (n : ℕ) : Real.sin ((n : ℝ) * Real.pi) = 0 := by
  first | exact Real.sin_nat_mul_pi n | simpa [mul_comm] using Real.sin_nat_mul_pi n | exact?

private theorem cosine_integral (n : ℕ) (positive : 0 < n) :
    (∫ x in -Real.pi..Real.pi, Real.cos ((n : ℝ) * x)) = 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt positive)
  have derivative (x : ℝ) :
      HasDerivAt (fun x : ℝ => Real.sin ((n : ℝ) * x) / n) (Real.cos ((n : ℝ) * x)) x := by
    have inner : HasDerivAt (fun x : ℝ => (n : ℝ) * x) n x := by
      simpa using (hasDerivAt_id x).const_mul (n : ℝ)
    have composed := ((Real.hasDerivAt_sin ((n : ℝ) * x)).comp x inner).div_const (n : ℝ)
    convert composed using 1
    · rfl
    · field_simp [hn]
  have old : (∫ x in -Real.pi..Real.pi, Real.cos ((n : ℝ) * x)) =
      Real.sin ((n : ℝ) * Real.pi) / n - Real.sin ((n : ℝ) * -Real.pi) / n := by
    have cont : Continuous (fun x : ℝ => Real.cos ((n : ℝ) * x)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    first
    | exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => derivative x) cont.intervalIntegrable
    | exact?
  rw [old, mul_neg, Real.sin_neg, sin_multiple_pi]
  simp

theorem cos_sq_integral :
    (∫ x in -Real.pi..Real.pi, (Real.cos x) ^ 2) = Real.pi := by
  have hc (x : ℝ) : (Real.cos x) ^ 2 = (1 + Real.cos (2 * x)) / 2 := by
    rw [two_mul, Real.cos_add]
    nlinarith [Real.sin_sq_add_cos_sq x]
  simp only [hc, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add]
  · rw [cosine_integral 2 (by decide)]
    simp [intervalIntegral.integral_const, smul_eq_mul]
  · exact continuous_const.intervalIntegrable
  · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable

private theorem sin_four_expansion (x : ℝ) :
    (Real.sin x) ^ 4 = (3 - 4 * Real.cos (2 * x) + Real.cos (4 * x)) / 8 := by
  have one : Real.cos (2 * x) = 1 - 2 * (Real.sin x) ^ 2 := by
    rw [two_mul, Real.cos_add]
    nlinarith [Real.sin_sq_add_cos_sq x]
  have two : Real.cos (4 * x) = 2 * (Real.cos (2 * x)) ^ 2 - 1 := by
    rw [show 4 * x = (2 * x) + (2 * x) by ring, Real.cos_add]
    nlinarith [Real.sin_sq_add_cos_sq (2 * x)]
  rw [two, one]
  ring

theorem sin_four_integral :
    (∫ x in -Real.pi..Real.pi, (Real.sin x) ^ 4) = 3 * Real.pi / 4 := by
  have cosine2 : Continuous (fun x : ℝ => Real.cos (2 * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have cosine4 : Continuous (fun x : ℝ => Real.cos (4 * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  simp only [sin_four_expansion]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add,
    intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    show (∫ x in -Real.pi..Real.pi, Real.cos (2 * x)) = 0 by simpa using cosine_integral 2 (by decide),
    show (∫ x in -Real.pi..Real.pi, Real.cos (4 * x)) = 0 by simpa using cosine_integral 4 (by decide)]
  · simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero, sub_zero, add_zero]
    ring
  · exact continuous_const.intervalIntegrable
  · exact (continuous_const.mul cosine2).intervalIntegrable
  · exact (continuous_const.sub (continuous_const.mul cosine2)).intervalIntegrable
  · exact cosine4.intervalIntegrable

/-- The final Fourier integral in (eq:fourthline). Its identification
with the lattice fourth moment uses the derivative and Parseval. -/
theorem fourth_line_integral (z : ℝ) :
    (1 / (2 * Real.pi)) *
      (∫ x in -Real.pi..Real.pi, z ^ 2 * (Real.cos x) ^ 2 + z ^ 4 * (Real.sin x) ^ 4) =
        z ^ 2 / 2 + 3 * z ^ 4 / 8 := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, cos_sq_integral, sin_four_integral]
  · field_simp [Real.pi_ne_zero] <;> ring
  · exact (continuous_const.mul (Real.continuous_cos.pow _)).intervalIntegrable
  · exact (continuous_const.mul (Real.continuous_sin.pow _)).intervalIntegrable

/-- The real and imaginary terms of the second Fourier derivative
contribute separate squares. -/
theorem fourth_fourier_integrand (z x : ℝ) :
    ‖Complex.I * (z * Real.cos x : ℝ) -
      (z ^ 2 * Real.sin x ^ 2 : ℝ)‖ ^ 2 =
      z ^ 2 * Real.cos x ^ 2 + z ^ 4 * Real.sin x ^ 4 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq, Complex.mul_re, Complex.mul_im, pow_two]
  ring

end QuantumPath
