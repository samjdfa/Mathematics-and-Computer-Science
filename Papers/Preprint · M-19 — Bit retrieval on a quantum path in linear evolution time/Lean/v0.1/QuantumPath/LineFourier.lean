import QuantumPath.HalfLine
import QuantumPath.FourierMoment

namespace QuantumPath

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate Topology

noncomputable def lineCharacter (u : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I*(u : ℂ)*(t : ℂ))

theorem lineCharacter_norm (u : ℤ) (t : ℝ) : ‖lineCharacter u t‖ = 1 := by
  rw [lineCharacter, Complex.norm_exp]
  have real : (Complex.I*(u : ℂ)*(t : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [real, Real.exp_zero]

theorem lineCharacter_add (u v : ℤ) (t : ℝ) :
    lineCharacter (u+v) t = lineCharacter u t * lineCharacter v t := by
  unfold lineCharacter
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

theorem lineCharacter_conj (u : ℤ) (t : ℝ) :
    conj (lineCharacter u t) = lineCharacter (-u) t := by
  unfold lineCharacter
  simp only [Complex.conj_exp, map_mul, Complex.conj_I, Complex.conj_intCast, Complex.conj_ofReal, Int.cast_neg]
  congr 1
  ring

theorem lineCharacter_integral (u : ℤ) :
    (∫ t in -Real.pi..Real.pi, lineCharacter u t) =
      if u = 0 then (2 : ℂ)*Real.pi else 0 := by
  by_cases zero : u = 0
  · subst u
    simp [lineCharacter, intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  · rw [if_neg zero]
    let c := Complex.I*(u : ℂ)
    have nz : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast zero)
    have d (t : ℝ) : HasDerivAt (fun t : ℝ => lineCharacter u t/c) (lineCharacter u t) t := by
      have inner : HasDerivAt (fun t : ℂ => c*t) c (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).const_mul c
      have form := ((Complex.hasDerivAt_exp (c*(t : ℂ))).comp (t : ℂ) inner).div_const c
      simpa [lineCharacter, c, Function.comp_def, mul_div_cancel_right₀ _ nz] using
        (restrict_complex_curve form)
    have f : Continuous (lineCharacter u) := by unfold lineCharacter; fun_prop
    have eq : (∫ t in -Real.pi..Real.pi, lineCharacter u t) =
        lineCharacter u Real.pi/c-lineCharacter u (-Real.pi)/c := by
      first | exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => d t) f.intervalIntegrable | exact?
    have periodic : lineCharacter u Real.pi = lineCharacter u (-Real.pi) := by
      unfold lineCharacter
      rw [← show Complex.I*(u : ℂ)*(Real.pi : ℂ) =
          Complex.I*(u : ℂ)*(-Real.pi : ℝ) + (u : ℂ)*(2*Real.pi*Complex.I) by push_cast; ring]
      rw [Complex.exp_add]
      have one : Complex.exp ((u : ℂ)*(2*Real.pi*Complex.I)) = 1 := by
        first | exact Complex.exp_int_mul_two_pi_mul_I u | exact?
      rw [one, mul_one]
    rw [eq, periodic, sub_self]

theorem lineCharacter_orthogonal (u v : ℤ) :
    (∫ t in -Real.pi..Real.pi, lineCharacter u t * conj (lineCharacter v t)) =
      if u = v then (2 : ℂ)*Real.pi else 0 := by
  simp only [lineCharacter_conj, ← lineCharacter_add]
  simpa [sub_eq_add_neg] using lineCharacter_integral (u-v)

theorem cos_times_character (u : ℤ) (t : ℝ) :
    (Real.cos t : ℂ)*lineCharacter u t =
      (lineCharacter (u-1) t + lineCharacter (u+1) t)/2 := by
  have cosine : (Real.cos t : ℂ) =
      (lineCharacter (-1) t + lineCharacter 1 t)/2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    unfold lineCharacter
    push_cast
    congr 1 <;> ring
  rw [cosine, div_mul_eq_mul_div, add_mul, ← lineCharacter_add, ← lineCharacter_add]
  rw [show (-1 : ℤ)+u = u-1 by omega, add_comm 1]

/-- The Fourier integral of the k-th power equals the exact walk
coefficient. This is the coefficient-level transform behind (eq:fourthline). -/
theorem linePower_fourier (k : ℕ) (u : ℤ) :
    linePower k u 0 = (∫ t in -Real.pi..Real.pi, (Real.cos t : ℂ)^k * lineCharacter u t) /
      ((2 : ℂ)*Real.pi) := by
  have πpos : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have den : (2 : ℂ)*Real.pi ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast πpos)
  induction k generalizing u with
  | zero =>
    simp only [linePower, pow_zero, one_mul, lineCharacter_integral]
    by_cases eq : u = 0 <;> simp [eq, den]
  | succ k ih =>
    rw [linePower, ih, ih]
    have eq (t : ℝ) : (Real.cos t : ℂ)^(k+1)*lineCharacter u t =
        ((Real.cos t : ℂ)^k*lineCharacter (u-1) t +
         (Real.cos t : ℂ)^k*lineCharacter (u+1) t)/2 := by
      rw [pow_succ, mul_assoc, cos_times_character]
      ring
    simp only [eq, intervalIntegral.integral_div]
    have cont (v : ℤ) : Continuous (fun t : ℝ => (Real.cos t : ℂ)^k * lineCharacter v t) := by
      unfold lineCharacter; fun_prop
    rw [intervalIntegral.integral_add (cont _).intervalIntegrable (cont _).intervalIntegrable]
    ring

/-- Parseval for finite trigonometric polynomials in the convention of
the full-line walk. This will be used on the polynomial approximants
to the second angular derivative of the evolved wave. -/
theorem finite_line_parseval (s : Finset ℤ) (a : ℤ → ℂ) :
    (∫ t in -Real.pi..Real.pi,
      (∑ u ∈ s, a u * lineCharacter u t) * conj (∑ u ∈ s, a u * lineCharacter u t)) =
      ((2 : ℂ)*Real.pi) * ∑ u ∈ s, (↑(‖a u‖^2 : ℝ) : ℂ) := by
  classical
  have cont (u v : ℤ) : Continuous (fun t : ℝ =>
      (a u * conj (a v)) * (lineCharacter u t * conj (lineCharacter v t))) := by
    unfold lineCharacter; fun_prop
  have eq (t : ℝ) :
      (∑ u ∈ s, a u * lineCharacter u t) * conj (∑ u ∈ s, a u * lineCharacter u t) =
        ∑ u ∈ s, ∑ v ∈ s,
          (a u * conj (a v)) * (lineCharacter u t * conj (lineCharacter v t)) := by
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring
  simp only [eq]
  rw [intervalIntegral.integral_finset_sum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [intervalIntegral.integral_finset_sum]
    · simp only [intervalIntegral.integral_const_mul, lineCharacter_orthogonal]
      rw [Finset.sum_eq_single u]
      · rw [if_pos rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
      · intro v _ ne
        simp [Ne.symm ne]
      · exact fun h => (h hu).elim
    · exact fun v _ => (cont u v).intervalIntegrable
  · exact fun u _ => (continuous_finset_sum _ fun v _ => cont u v).intervalIntegrable

end QuantumPath
