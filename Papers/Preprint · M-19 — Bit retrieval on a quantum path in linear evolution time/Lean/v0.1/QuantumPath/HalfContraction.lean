import QuantumPath.LineFourthMoment
import QuantumPath.CutDuhamel
import QuantumPath.ContractionArithmetic

namespace QuantumPath

open MeasureTheory Set Filter
open scoped BigOperators Topology

noncomputable def centeredMoment (p b : ℕ) (z : ℝ) : ℝ :=
  ∑' u : ℕ, ((u : ℝ)-b)^p * ‖halfAmplitude z u b‖^2

private theorem polynomial_summable (p b : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    Summable (fun u : ℕ => ((u : ℝ)-b)^p * ‖halfAmplitude z u b‖^2) := by
  obtain ⟨m, sum, bound⟩ := padded_polynomial_majorant p hz b
  apply Summable.of_norm_bounded sum
  intro u
  have lim := ((paddedAmplitude_tendsto z u b).norm.pow 2).mul_const (displacement u b^p)
  have h := le_of_tendsto lim (Eventually.of_forall fun N => bound N u)
  simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg _), displacement, mul_comm]
    using h

private theorem real_moment (p b : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (halfMoment b z (fun u => ((u : ℂ)-b)^p)).re = centeredMoment p b z := by
  unfold halfMoment centeredMoment
  have eq (u : ℕ) : ((u : ℂ)-b)^p*(‖halfAmplitude z u b‖^2 : ℝ) =
      ↑(((u : ℝ)-b)^p*‖halfAmplitude z u b‖^2) := by push_cast; rfl
  simp only [eq]
  have cast : (∑' u : ℕ, (↑(((u : ℝ)-b)^p*‖halfAmplitude z u b‖^2) : ℂ)) =
       ↑(∑' u : ℕ, ((u : ℝ)-b)^p*‖halfAmplitude z u b‖^2) := by
    first | exact (Complex.ofRealCLM.map_tsum (polynomial_summable p b hz)).symm | exact?
  rw [cast, Complex.ofReal_re]

theorem real_centered_virial (b : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    centeredMoment 1 b z = (leftBoundary b z).re/2 ∧
    centeredMoment 2 b z + 2*((b : ℝ)+1)*centeredMoment 1 b z = virialConstant b * z^2 := by
  obtain ⟨one, two⟩ := half_centered_virial b hz
  have one' := congrArg Complex.re one
  have two' := congrArg Complex.re two
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, Complex.ofNat_re, Complex.ofNat_im,
    Complex.one_re, Complex.one_im, mul_zero, zero_mul, add_zero, sub_zero,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    show (z : ℂ)^2 = (↑(z^2) : ℂ) by push_cast; rfl,
    show (leftBoundary b z / 2).re = (leftBoundary b z).re/2 by
      rw [Complex.div_ofReal_re]; norm_num] at one' two'
  rw [← real_moment 1 b hz, pow_one, one']
  constructor
  · rfl
  · simpa only [real_moment 2 b hz] using two'

private theorem left_boundary_integrable (b : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    IntervalIntegrable (fun t : ℝ => (z-t : ℝ) •
      (↑(‖halfAmplitude t 0 b‖^2 : ℝ) : ℂ)) volume 0 z := by
  let f (t : ℝ) := (z-t : ℝ) • (↑(‖halfAmplitude t 0 b‖^2 : ℝ) : ℂ)
  have mf : Measurable f := by unfold f; fun_prop [half_measurable]
  refine (continuous_const.intervalIntegrable (a := (0 : ℝ)) (b := z)
    (c := z*Real.exp (2*z*Real.sinh 1))).mono_fun mf.aestronglyMeasurable ?_
  apply (ae_restrict_iff' measurableSet_uIoc).mpr
  filter_upwards with t ht
  rw [uIoc_of_le hz] at ht
  have h := halfAmplitude_propagation (by norm_num : (0 : ℝ) < 1) ht.1.le 0 b
  have comp : ‖halfAmplitude t 0 b‖ ≤ Real.exp (z*Real.sinh 1) := by
    apply h.trans
    apply Real.exp_le_exp.mpr
    have c : 0 ≤ Real.sinh 1 := (Real.sinh_pos_iff.mpr (by norm_num)).le
    nlinarith [abs_nonneg ((0 : ℝ)-(b : ℝ)), mul_le_mul_of_nonneg_right ht.2 c]
  simp only [f, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg (sq_nonneg _), ← Real.exp_nat_mul]
  have p := mul_le_mul (by linarith [ht.1.le] : z-t ≤ z)
    (pow_le_pow_left₀ (norm_nonneg _) comp 2) (sq_nonneg _) hz
  simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hz (Real.exp_nonneg _)),
    mul_assoc, mul_left_comm] using p

theorem half_drift_bound (b : ℕ) {z θ : ℝ} (hz : 0 ≤ z) (hθ : 0 < θ) :
    0 ≤ centeredMoment 1 b z ∧
    centeredMoment 1 b z ≤ z^2/4 * Real.exp (-2*θ*b+2*z*Real.sinh θ) := by
  rw [(real_centered_virial b hz).1, leftBoundary, realPart_integral (left_boundary_integrable b hz)]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  let B := Real.exp (-2*θ*b+2*z*Real.sinh θ)
  have pf (t : ℝ) (ht : t ∈ Icc 0 z) : ‖halfAmplitude t 0 b‖^2 ≤ B := by
    have pr := halfAmplitude_propagation hθ ht.1 0 b
    have sq := pow_le_pow_left₀ (norm_nonneg _) pr 2
    rw [pow_two, ← Real.exp_add] at sq
    apply sq.trans
    apply Real.exp_le_exp.mpr
    have c := (Real.sinh_pos_iff.mpr hθ).le
    simp only [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ b by positivity)]
    dsimp [B]
    nlinarith [mul_le_mul_of_nonneg_right ht.2 c]
  have c : IntervalIntegrable (fun t : ℝ => (z-t)*‖halfAmplitude t 0 b‖^2) volume 0 z := by
    first
    | simpa [Complex.real_smul, Complex.mul_re] using
        (left_boundary_integrable b hz).continuousLinearMap_comp Complex.reCLM
    | exact?
  have area : (∫ t in (0 : ℝ)..z, (z-t)*B) = z^2/2*B := by
    have der (t : ℝ) : HasDerivAt (fun s : ℝ => (z*s-s^2/2)*B) ((z-t)*B) t := by
      convert (((hasDerivAt_id t).const_mul z).sub ((hasDerivAt_id t).pow 2 |>.div_const 2)).mul_const B using 1
      ring
    have integ : (∫ t in (0 : ℝ)..z, (z-t)*B) = (z*z-z^2/2)*B-(z*0-0^2/2)*B := by
      first | exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
        (by fun_prop : Continuous (fun t : ℝ => (z-t)*B)).intervalIntegrable | exact?
    rw [integ]
    ring
  have upper := intervalIntegral.integral_mono_on hz c
    (by fun_prop : Continuous (fun t : ℝ => (z-t)*B)).intervalIntegrable (fun t ht =>
      mul_le_mul_of_nonneg_left (pf t ht) (sub_nonneg.mpr ht.2))
  rw [area] at upper
  exact ⟨div_nonneg (intervalIntegral.integral_nonneg hz (fun t ht =>
    mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _))) (by norm_num), by linarith⟩

private theorem remote_drift_arithmetic (b d : ℕ) (hd : 8 ≤ d) (remote : 4*d < b+1) :
    centeredMoment 1 b ((d : ℝ)/4) * (((b : ℝ)+1)/(8*(d : ℝ)^2)) ≤ 1/8192 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have bge : 4*d ≤ b := by omega
  have b8 : 8 ≤ b := by omega
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have half : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1/2)
    rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0), Real.log_one] at h
    linarith
  have sinh : Real.sinh (Real.log 2) = 3/4 := by
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have dr := (half_drift_bound b (z := (d : ℝ)/4) (by positivity) log2).2
  rw [sinh] at dr
  have exponent : -(2 : ℝ)*Real.log 2*b + 2*((d : ℝ)/4)*(3/4) ≤ -(b : ℝ)*Real.log 2 := by
    have hdB : (d : ℝ) ≤ b := by exact_mod_cast (show d ≤ b by omega)
    nlinarith [mul_le_mul_of_nonneg_right half (show (0 : ℝ) ≤ b by positivity)]
  have expBound : Real.exp (-(b : ℝ)*Real.log 2) = (1/2 : ℝ)^b := by
    rw [show -(b : ℝ)*Real.log 2 = -((b : ℝ)*Real.log 2) by ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simp [one_div, inv_pow]
  have size : ∀ n ≥ 8, (n : ℝ)+1 ≤ 2^(n-4) := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro h
      by_cases eq : n=7
      · subst n; norm_num
      · have prev : 8 ≤ n := by omega
        rw [show n+1-4 = (n-4)+1 by omega, pow_succ, Nat.cast_succ]
        linarith [ih prev]
  have small : ((b : ℝ)+1)*(1/2 : ℝ)^b ≤ 1/16 := by
    apply (mul_le_mul_of_nonneg_right (size b b8) (by positivity)).trans
    rw [one_div, inv_pow, ← div_eq_mul_inv, ← show b-4+4=b by omega, pow_add]
    have p : (2 : ℝ)^(b-4) ≠ 0 := by positivity
    field_simp [p] <;> norm_num
  have estimate := dr.trans (mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr exponent).trans_eq expBound) (by positivity))
  calc
    _ ≤ (((d : ℝ)/4)^2/4 * (1/2 : ℝ)^b) * (((b : ℝ)+1)/(8*(d : ℝ)^2)) :=
      mul_le_mul_of_nonneg_right estimate (by positivity)
    _ = (((b : ℝ)+1)*(1/2 : ℝ)^b)/512 := by field_simp [hd0.ne'] <;> ring
    _ ≤ _ := by linarith

/-- The exact half-line contraction, including the far-start correction
to the virial drift term. -/
theorem half_line_contraction (b d : ℕ) (hd : 8 ≤ d) :
    halfPotential b (b+d) ((d : ℝ)/4) / Real.sqrt d ≤ 1-3/8192 := by
  let z := (d : ℝ)/4
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have dp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let y (u : ℕ) := ((u : ℝ)-b)/d
  let p (u : ℕ) := ‖halfAmplitude z u b‖^2
  have mass : ∑' u, p u = 1 := (half_line_displacement hz b).1
  have mean : ∀ k, Summable (fun u => p u*(y u)^k) := by
    intro k
    simpa only [p, y, div_pow, mul_comm (‖halfAmplitude z _ b‖^2), div_mul_eq_mul_div] using
      (polynomial_summable k b hz).div_const ((d : ℝ)^k)
  have normPot (u : ℕ) : Real.sqrt (displacement u (b+d))/Real.sqrt d = Real.sqrt |1-y u| := by
    rw [← Real.sqrt_div (abs_nonneg _)]
    congr 1
    unfold displacement y
    push_cast
    rw [← abs_div, abs_of_pos dp, ← abs_neg]
    congr 1
    field_simp [dp.ne'] <;> ring
  have pot : halfPotential b (b+d) z/Real.sqrt d =
      ∑' u, p u*Real.sqrt |1-y u| := by
    have point (u : ℕ) : (Real.sqrt (displacement u (b+d)) : ℂ) * (p u : ℝ) =
      (↑(Real.sqrt (displacement u (b+d))*p u) : ℂ) := by push_cast; rfl
    unfold halfPotential halfMoment
    simp only [← p, point]
    rw [show (∑' u, (↑(Real.sqrt (displacement u (b+d))*p u) : ℂ)) =
        (↑(∑' u, Real.sqrt (displacement u (b+d))*p u) : ℂ) by
      first | exact (Complex.ofReal_tsum _).symm | exact?]
    rw [Complex.ofReal_re, ← tsum_div_const]
    apply tsum_congr
    intro u
    rw [mul_comm, mul_div_assoc, normPot]
  have s0 : Summable p := by simpa [p] using polynomial_summable 0 b hz
  let f (u : ℕ) := p u * (1-y u/2-(y u)^2/16+(y u)^4/4)
  have fs : Summable f := by
    simpa [f, mul_add, mul_sub, mul_one, ← mul_div_assoc] using
      ((s0.sub ((mean 1).div_const 2)).sub ((mean 2).div_const 16)).add ((mean 4).div_const 4)
  have each (u : ℕ) : p u * Real.sqrt |1-y u| ≤ f u :=
    mul_le_mul_of_nonneg_left (sqrt_abs_majorant _) (sq_nonneg _)
  have sp := Summable.of_nonneg_of_le (fun u => mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) each fs
  have avg := sp.tsum_le_tsum each fs
  have ident (k : ℕ) : (∑' u, p u*(y u)^k) = centeredMoment k b z/(d : ℝ)^k := by
    unfold centeredMoment
    rw [← tsum_div_const]
    apply tsum_congr
    intro u
    simp [p, y, div_pow]
    ring
  have bound : halfPotential b (b+d) z/Real.sqrt d ≤
      1-centeredMoment 1 b z/(2*d)-centeredMoment 2 b z/(16*(d : ℝ)^2)+
        centeredMoment 4 b z/(4*(d : ℝ)^4) := by
    rw [pot]
    refine avg.trans_eq ?_
    have fEq (u : ℕ) : f u = p u-(p u*(y u)^1)/2-(p u*(y u)^2)/16+(p u*(y u)^4)/4 := by
      unfold f
      ring
    simp only [fEq]
    rw [((s0.sub ((mean 1).div_const 2)).sub ((mean 2).div_const 16)).tsum_add
        ((mean 4).div_const 4), (s0.sub ((mean 1).div_const 2)).tsum_sub ((mean 2).div_const 16),
      s0.tsum_sub ((mean 1).div_const 2), tsum_div_const, tsum_div_const, tsum_div_const,
      ident, ident, ident, mass, pow_one]
    ring
  have fourth : centeredMoment 4 b z ≤ (3/2)*z^2+(9/8)*z^4 := by
    simpa only [centeredMoment, displacement, abs_pow, abs_of_nonneg (pow_nonneg _ _)] using
      half_line_fourth_moment b z
  have c : (1/2 : ℝ) ≤ virialConstant b := by unfold virialConstant; split <;> norm_num
  have moment := half_line_moment_arithmetic b d (centeredMoment 1 b z)
    (centeredMoment 2 b z) (centeredMoment 4 b z) (halfPotential b (b+d) z/Real.sqrt d)
    (virialConstant b) dp c (real_centered_virial b hz).2 fourth bound
  exact half_line_finish b d _ _ (by exact_mod_cast hd)
    (half_drift_bound b hz (by norm_num : (0 : ℝ) < 1)).1 moment
    (fun h => remote_drift_arithmetic b d hd (by exact_mod_cast h))

theorem finite_long_contraction (N : ℕ) (b : Site N) (d : ℕ)
    (hd : 16 ≤ d) (inside : b.val+d ≤ N) :
    pathPotential N b (b.val+d) ((d : ℝ)/4) ≤ (1-1/4096)*Real.sqrt d := by
  have dpos : 0 < d := by omega
  have h := half_line_contraction b.val d (by omega)
  have compare := remote_endpoint_comparison N b d dpos inside
  rw [← sub_div, abs_sub_comm] at compare
  exact (div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast dpos))).mp
    (long_contraction_from_comparison d hd _ _ h compare)

end QuantumPath
