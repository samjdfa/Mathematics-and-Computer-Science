import QuantumPath.SineNormalization
import QuantumPath.WeightedEvolution

namespace QuantumPath

open scoped BigOperators ComplexConjugate

noncomputable def spectralFlow (N : ℕ) (z : ℂ) (u v : Site N) : ℂ :=
  ∑ r, (sineMatrix N u r : ℂ) * (sineMatrix N v r : ℂ) *
    Complex.exp ((-Complex.I * z) * modeEigenvalue N r)

private theorem sineMatrix_column (N : ℕ) (r : Site N) :
    (generator N).mulVec (fun u => (sineMatrix N u r : ℂ)) =
      fun u => modeEigenvalue N r * (sineMatrix N u r : ℂ) := by
  let c : ℂ := Real.sqrt (2 / ((N : ℝ) + 2))
  have eq (u : Site N) : (sineMatrix N u r : ℂ) = c * sineMode N r u := by
    simp [c, sineMatrix, sineMode, Complex.ofReal_mul]
  funext u
  simp only [eq]
  have factor : (generator N).mulVec (fun j => c * sineMode N r j) u =
      c * (generator N).mulVec (sineMode N r) u := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [factor, sineMode_eigenvector]
  ring

theorem generator_power_spectral (N k : ℕ) (u v : Site N) :
    (generator N ^ k) u v =
      ∑ r, (sineMatrix N u r : ℂ) * (sineMatrix N v r : ℂ) * modeEigenvalue N r ^ k := by
  classical
  induction k generalizing u v with
  | zero =>
    have eq := congrFun (congrFun (sineMatrix_resolution N) u) v
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at eq
    simp only [pow_zero, mul_one, Matrix.one_apply]
    simp only [Matrix.one_apply] at eq
    exact_mod_cast eq.symm
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    calc
      _ = ((generator N).mulVec (fun j => (sineMatrix N j r : ℂ))) u *
          ((sineMatrix N v r : ℂ) * modeEigenvalue N r ^ k) := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [sineMatrix_column, pow_succ]; ring

private theorem complex_exp_series (z : ℂ) :
    (∑' k : ℕ, z ^ k / (Nat.factorial k : ℂ)) = Complex.exp z := by
  first | exact (Complex.exp_eq_tsum_div z).symm | exact (Complex.exp_eq_tsum z).symm | exact?

private theorem complex_exp_summable (z : ℂ) :
    Summable (fun k : ℕ => z ^ k / (Nat.factorial k : ℂ)) := by
  first
  | exact Complex.summable_pow_div_factorial z
  | exact (Complex.hasSum_pow_div_factorial z).summable
  | exact?

/-- The eigenvector formula in the supplement equals the entrywise
exponential series used in the analytic propagation proof. -/
theorem amplitudeSeries_spectral (N : ℕ) (z : ℝ) (u v : Site N) :
    amplitudeSeries N (generator N) z u v = spectralFlow N z u v := by
  classical
  let a := -Complex.I * (z : ℂ)
  let B := fun r : Site N => (sineMatrix N u r : ℂ) * (sineMatrix N v r : ℂ)
  let F := fun r : Site N => fun k : ℕ =>
    B r * ((a * modeEigenvalue N r) ^ k / (Nat.factorial k : ℂ))
  have hsum (r : Site N) : Summable (F r) := (complex_exp_summable _).mul_left (B r)
  have commute : (∑' k, ∑ r, F r k) = ∑ r, ∑' k, F r k := by
    first | exact tsum_finset_sum (fun r _ => hsum r) | exact?
  calc
    _ = ∑' k, ∑ r, F r k := by
      unfold amplitudeSeries
      apply tsum_congr
      intro k
      rw [generator_power_spectral, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      dsimp [F, B, a]
      rw [mul_pow]
      ring
    _ = ∑ r, ∑' k, F r k := commute
    _ = _ := by
      unfold spectralFlow
      apply Finset.sum_congr rfl
      intro r _
      dsimp [F, B, a]
      rw [tsum_mul_left, complex_exp_series]

/-- Complex-time differentiation of the finite spectral expansion.
For real time its derivative is the Schrödinger generator applied to
the corresponding column. -/
theorem spectralFlow_derivative (N : ℕ) (z : ℂ) (u v : Site N) :
    HasDerivAt (fun t : ℂ => spectralFlow N t u v)
      (((-Complex.I) • generator N).mulVec (fun j => spectralFlow N z j v) u) z := by
  classical
  let c := fun r : Site N => -Complex.I * modeEigenvalue N r
  let a := fun r : Site N => (sineMatrix N u r : ℂ) * (sineMatrix N v r : ℂ)
  have scalar (r : Site N) :
      HasDerivAt (fun t : ℂ => a r * Complex.exp (t * c r))
        (a r * (Complex.exp (z * c r) * c r)) z := by
    have linear : HasDerivAt (fun t : ℂ => t * c r) (c r) z := by
      simpa using (hasDerivAt_id z).mul_const (c r)
    simpa [Function.comp_def] using ((Complex.hasDerivAt_exp (z * c r)).comp z linear).const_mul (a r)
  have sum : HasDerivAt (fun t : ℂ => ∑ r, a r * Complex.exp (t * c r))
      (∑ r, a r * (Complex.exp (z * c r) * c r)) z := by
    first | exact HasDerivAt.sum (fun r _ => scalar r) | exact?
  have time (t : ℂ) :
      spectralFlow N t u v = ∑ r, a r * Complex.exp (t * c r) := by
    apply Finset.sum_congr rfl
    intro r _
    have rearrange : (-Complex.I * t) * modeEigenvalue N r = t * c r := by dsimp [c]; ring
    rw [rearrange]
  have eval :
      (((-Complex.I) • generator N).mulVec (fun j => spectralFlow N z j v) u) =
        ∑ r, a r * (Complex.exp (z * c r) * c r) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, spectralFlow, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    have factor :
        (∑ j, -Complex.I * generator N u j *
          ((sineMatrix N j r : ℂ) * (sineMatrix N v r : ℂ) *
            Complex.exp ((-Complex.I * z) * modeEigenvalue N r))) =
        (-Complex.I) * (generator N).mulVec (fun j => (sineMatrix N j r : ℂ)) u *
          ((sineMatrix N v r : ℂ) * Complex.exp (z * c r)) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      have rearrange : (-Complex.I * z) * modeEigenvalue N r = z * c r := by dsimp [c]; ring
      rw [rearrange]
      ring
    rw [factor, sineMatrix_column]
    dsimp [a, c]
    ring
  simpa only [time, eval] using sum

end QuantumPath
