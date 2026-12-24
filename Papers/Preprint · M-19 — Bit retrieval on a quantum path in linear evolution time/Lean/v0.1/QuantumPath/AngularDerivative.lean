import QuantumPath.LinePolynomial

namespace QuantumPath

open Filter
open scoped BigOperators ComplexConjugate Topology

noncomputable def truncatedExp (a x : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, (a*x)^k/(Nat.factorial k : ℂ)

private theorem truncatedExp_succ_derivative (a x : ℂ) (n : ℕ) :
    HasDerivAt (fun y => truncatedExp a y (n+1)) (a*truncatedExp a x n) x := by
  have term (j : ℕ) : HasDerivAt (fun y : ℂ => (a*y)^(j+1)/(Nat.factorial (j+1) : ℂ))
      (a*((a*x)^j/(Nat.factorial j : ℂ))) x := by
    have base := ((hasDerivAt_id x).const_mul a).pow (j+1)
    convert base.div_const (Nat.factorial (j+1) : ℂ) using 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have nonzero : ((j : ℂ)+1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
    have fact : (Nat.factorial j : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero j)
    field_simp [nonzero, fact] <;> ring
  unfold truncatedExp
  simp only [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Finset.mul_sum]
  have h : HasDerivAt (fun y => ∑ j ∈ Finset.range n,
      (a*y)^(j+1)/(Nat.factorial (j+1) : ℂ))
      (∑ j ∈ Finset.range n, a*((a*x)^j/(Nat.factorial j : ℂ))) x := by
    first | exact HasDerivAt.sum (fun j _ => term j) | exact?
  simpa using h.add_const (1 : ℂ)

noncomputable def anglePoly (z t : ℝ) (n : ℕ) : ℂ :=
  truncatedExp (-Complex.I*z) (Real.cos t) n

noncomputable def angleSecond (z t : ℝ) (n : ℕ) : ℂ :=
  (Complex.I*(z : ℂ)*(Real.cos t : ℂ)) * anglePoly z t (n+1) -
    ((z : ℂ)^2*(Real.sin t : ℂ)^2) * anglePoly z t n

private theorem angular_poly_deriv (z t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => anglePoly z s (n+1))
      ((Complex.I*(z : ℂ)*(Real.sin t : ℂ)) * anglePoly z t n) t := by
  let a := -Complex.I*(z : ℂ)
  have cos : HasDerivAt (fun s : ℝ => (Real.cos s : ℂ)) (-(Real.sin t : ℂ)) t := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)
    simpa using h
  have h := (truncatedExp_succ_derivative a (Real.cos t) n).comp_ofReal t cos
  convert h using 1
  · rfl
  · dsimp [anglePoly, a]
    ring

theorem angular_second_derivative (z t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => (Complex.I*(z : ℂ)*(Real.sin s : ℂ)) * anglePoly z s (n+1))
      (angleSecond z t n) t := by
  have sine : HasDerivAt (fun s : ℝ => (Real.sin s : ℂ)) (Real.cos t : ℂ) t := by
    simpa using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)
  have h := (sine.const_mul (Complex.I*(z : ℂ))).mul (angular_poly_deriv z t n)
  convert h using 1
  unfold angleSecond
  linear_combination ((z : ℂ)^2*(Real.sin t : ℂ)^2*anglePoly z t n) * Complex.I_mul_I

private theorem lineCharacter_derivative (u : ℤ) (t : ℝ) :
    HasDerivAt (lineCharacter u) ((Complex.I*(u : ℂ))*lineCharacter u t) t := by
  unfold lineCharacter
  let a := Complex.I*(u : ℂ)
  have h := (Complex.hasDerivAt_exp (a*(t : ℂ))).comp (t : ℂ)
    ((hasDerivAt_id (t : ℂ)).const_mul a)
  simpa [Function.comp_def, mul_comm] using restrict_complex_curve h

theorem anglePoly_coefficients (z t : ℝ) (n : ℕ) :
    anglePoly z t n =
      ∑ u ∈ Finset.Icc (-(n : ℤ)) n, linePartial z n u * lineCharacter u t := by
  let box := Finset.Icc (-(n : ℤ)) n
  have finite (k : ℕ) (hk : k < n) :
      ∑ u ∈ box, linePower k u 0 * lineCharacter u t = (Real.cos t : ℂ)^k := by
    rw [← linePower_laurent k t]
    symm
    apply tsum_eq_sum
    intro u outside
    rw [linePower_support k u, zero_mul]
    have huge : (n : ℤ) < u ∨ u < -(n : ℤ) := by
      simp only [box, Finset.mem_Icc, not_and_or, not_le] at outside
      exact outside.symm
    omega
  simp only [anglePoly, truncatedExp, exponentialCoeff, linePartial, Finset.sum_mul]
  change (∑ k ∈ Finset.range n, (-Complex.I*(z : ℂ)*(Real.cos t : ℂ))^k/(Nat.factorial k : ℂ)) =
    ∑ u ∈ box, ∑ k ∈ Finset.range n, (-Complex.I*(z : ℂ))^k/(Nat.factorial k : ℂ) *
      linePower k u 0 * lineCharacter u t
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [mul_assoc, ← Finset.mul_sum, finite k (Finset.mem_range.mp hk), mul_pow]
  ring

theorem angleSecond_coefficients (z t : ℝ) (n : ℕ) :
    angleSecond z t n =
      ∑ u ∈ Finset.Icc (-((n+2 : ℕ) : ℤ)) (n+2 : ℕ),
        (-((u : ℂ)^2)*linePartial z (n+2) u)*lineCharacter u t := by
  let box := Finset.Icc (-((n+2 : ℕ) : ℤ)) (n+2 : ℕ)
  let first (s : ℝ) := ∑ u ∈ box, (Complex.I*(u : ℂ)*linePartial z (n+2) u)*lineCharacter u s
  have fd (s : ℝ) : HasDerivAt (fun t => anglePoly z t (n+2)) (first s) s := by
    simp only [anglePoly_coefficients z _ (n+2)]
    unfold first
    have h : HasDerivAt
        (fun t => ∑ u ∈ box, linePartial z (n+2) u * lineCharacter u t)
        (∑ u ∈ box, linePartial z (n+2) u * ((Complex.I*(u : ℂ))*lineCharacter u s)) s := by
      first | exact HasDerivAt.sum (fun u _ => (lineCharacter_derivative u s).const_mul _)
            | exact?
    convert h using 1
    apply Finset.sum_congr rfl
    intro u _
    ring
  have e : (fun s : ℝ => (Complex.I*(z : ℂ)*(Real.sin s : ℂ)) * anglePoly z s (n+1)) = first := by
    funext s
    exact (angular_poly_deriv z s (n+1)).unique (fd s)
  have sd' : HasDerivAt first
      (∑ u ∈ box, (Complex.I*(u : ℂ)*linePartial z (n+2) u) *
          ((Complex.I*(u : ℂ))*lineCharacter u t)) t := by
    unfold first
    first | exact HasDerivAt.sum (fun u _ => (lineCharacter_derivative u t).const_mul _)
          | exact?
  have sd := angular_second_derivative z t n
  rw [e] at sd
  rw [sd.unique sd']
  apply Finset.sum_congr rfl
  intro u _
  linear_combination ((u : ℂ)^2*linePartial z (n+2) u*lineCharacter u t)*Complex.I_mul_I

theorem anglePoly_tendsto (z t : ℝ) :
    Tendsto (fun n => anglePoly z t n) atTop (𝓝 (Complex.exp (-Complex.I*z*(Real.cos t : ℂ)))) := by
  have eq : HasSum (fun k : ℕ => (-Complex.I*(z : ℂ)*(Real.cos t : ℂ))^k/(Nat.factorial k : ℂ))
      (Complex.exp (-Complex.I*z*(Real.cos t : ℂ))) := by
    first | exact Complex.hasSum_pow_div_factorial _ | exact?
  exact eq.tendsto_sum_nat

theorem angleSecond_tendsto (z t : ℝ) :
    Tendsto (fun n => angleSecond z t n) atTop
      (𝓝 ((Complex.I*(z : ℂ)*(Real.cos t : ℂ) - (z : ℂ)^2*(Real.sin t : ℂ)^2) *
        Complex.exp (-Complex.I*z*(Real.cos t : ℂ)))) := by
  have shift : Tendsto (fun n : ℕ => n+1) atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [eventually_ge_atTop m] with n h
    omega
  have raw := (((anglePoly_tendsto z t).comp shift).const_mul
      (Complex.I*(z : ℂ)*(Real.cos t : ℂ))).sub
    ((anglePoly_tendsto z t).const_mul ((z : ℂ)^2*(Real.sin t : ℂ)^2))
  simpa only [angleSecond, Function.comp_def, ← sub_mul] using raw

theorem anglePoly_bound (z t : ℝ) (n : ℕ) : ‖anglePoly z t n‖ ≤ Real.exp |z| := by
  unfold anglePoly truncatedExp
  have app : ‖-Complex.I * (z : ℂ) * (Real.cos t : ℂ)‖ ≤ |z| := by
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_le.mpr (Real.neg_one_le_cos t, Real.cos_le_one t))
      (abs_nonneg z)
  have sum : Summable (fun k : ℕ => |z|^k/(Nat.factorial k : ℝ)) := by
    first | exact Real.summable_pow_div_factorial _ | exact?
  calc
    _ ≤ ∑ k ∈ Finset.range n, ‖(-Complex.I*(z : ℂ)*(Real.cos t : ℂ))^k/(Nat.factorial k : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, |z|^k/(Nat.factorial k : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_div, norm_pow, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) app _) (by positivity)
    _ ≤ _ := (sum.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq (by
      first | exact (Real.exp_eq_tsum_div _).symm | exact?)

theorem angleSecond_bound (z t : ℝ) (n : ℕ) :
    ‖angleSecond z t n‖ ≤ (|z|+z^2)*Real.exp |z| := by
  unfold angleSecond
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have c : |Real.cos t| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
  have s : (Real.sin t)^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq t]
  have h₁ := mul_le_mul
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left c (abs_nonneg z))
    (anglePoly_bound z t (n+1)) (norm_nonneg _) (abs_nonneg z)
  have h₂ := mul_le_mul
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left s (sq_nonneg z))
    (anglePoly_bound z t n) (norm_nonneg _) (sq_nonneg z)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end QuantumPath
