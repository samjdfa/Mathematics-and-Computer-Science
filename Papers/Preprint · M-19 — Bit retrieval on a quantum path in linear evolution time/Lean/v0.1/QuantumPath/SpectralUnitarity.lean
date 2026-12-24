import QuantumPath.SpectralFlow
import QuantumPath.FlowEnergy

namespace QuantumPath

open scoped BigOperators ComplexConjugate

noncomputable def complexSineMatrix (N : ℕ) : Matrix (Site N) (Site N) ℂ :=
  fun u r => sineMatrix N u r

theorem complexSineMatrix_real (N : ℕ) :
    (complexSineMatrix N).conjTranspose = (complexSineMatrix N).transpose := by
  ext i j
  simp [complexSineMatrix, Matrix.conjTranspose_apply, Matrix.transpose_apply]

theorem complexSineMatrix_orthonormal (N : ℕ) :
    (complexSineMatrix N).conjTranspose * complexSineMatrix N = 1 := by
  classical
  rw [complexSineMatrix_real]
  ext i j
  have eq := congrFun (congrFun (sineMatrix_orthonormal N) i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at eq ⊢
  exact_mod_cast eq

theorem complexSineMatrix_resolution (N : ℕ) :
    complexSineMatrix N * (complexSineMatrix N).conjTranspose = 1 := by
  classical
  rw [complexSineMatrix_real]
  ext i j
  have eq := congrFun (congrFun (sineMatrix_resolution N) i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at eq ⊢
  exact_mod_cast eq

noncomputable def spectralPhase (N : ℕ) (z : ℝ) (r : Site N) : ℂ :=
  Complex.exp ((-Complex.I * (z : ℂ)) * modeEigenvalue N r)

theorem spectralPhase_norm (N : ℕ) (z : ℝ) (r : Site N) :
    ‖spectralPhase N z r‖ = 1 := by
  rw [spectralPhase, Complex.norm_exp]
  simp [modeEigenvalue, Complex.mul_re, Complex.mul_im]

private theorem phase_conj_mul (N : ℕ) (z : ℝ) (r : Site N) :
    conj (spectralPhase N z r) * spectralPhase N z r = 1 := by
  rw [mul_comm]
  have norm := Complex.normSq_eq_norm_sq (spectralPhase N z r)
  rw [spectralPhase_norm, one_pow] at norm
  simp [Complex.mul_conj, norm]

theorem spectralFlow_factor (N : ℕ) (z : ℝ) :
    spectralFlow N z =
      complexSineMatrix N * Matrix.diagonal (spectralPhase N z) *
        (complexSineMatrix N).conjTranspose := by
  classical
  ext u v
  rw [complexSineMatrix_real, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro r _
  rw [Matrix.mul_diagonal]
  simp only [spectralFlow, spectralPhase, complexSineMatrix, Matrix.transpose_apply]
  ring

private theorem phase_diagonal_unitary (N : ℕ) (z : ℝ) :
    (Matrix.diagonal (spectralPhase N z)).conjTranspose * Matrix.diagonal (spectralPhase N z) =
      (1 : Matrix (Site N) (Site N) ℂ) := by
  classical
  ext i j
  by_cases eq : i = j
  · subst j
    rw [Matrix.diagonal_mul]
    simpa [Matrix.conjTranspose_apply] using phase_conj_mul N z i
  · rw [Matrix.diagonal_mul]
    simp [Matrix.diagonal_apply_ne _ eq, Matrix.one_apply, eq]

/-- Real-time evolution is unitary in the finite path spectral model. -/
theorem spectralFlow_unitary (N : ℕ) (z : ℝ) :
    (spectralFlow N z).conjTranspose * spectralFlow N z = 1 := by
  let V := complexSineMatrix N
  let P := Matrix.diagonal (spectralPhase N z)
  rw [spectralFlow_factor]
  change (V * P * V.conjTranspose).conjTranspose * (V * P * V.conjTranspose) = 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    _ = V * (P.conjTranspose * (V.conjTranspose * V) * P) * V.conjTranspose := by
      simp only [mul_assoc]
    _ = _ := by
      rw [show V.conjTranspose * V = 1 from complexSineMatrix_orthonormal N, mul_one,
        show P.conjTranspose * P = 1 from phase_diagonal_unitary N z, mul_one]
      exact complexSineMatrix_resolution N

/-- Starting at any basis site, the measured squared amplitudes sum
to one exactly. -/
theorem amplitudeSeries_mass (N : ℕ) (z : ℝ) (v : Site N) :
    (∑ u, ‖amplitudeSeries N (generator N) z u v‖ ^ 2) = 1 := by
  have h := congrArg (fun M : Matrix (Site N) (Site N) ℂ => (M v v).re)
    (spectralFlow_unitary N z)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    Matrix.one_apply_eq, Complex.one_re] at h
  have eq (u : Site N) : (conj (spectralFlow N z u v) * spectralFlow N z u v).re =
      ‖spectralFlow N z u v‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj]
    exact Complex.normSq_eq_norm_sq _
  simpa only [eq, amplitudeSeries_spectral] using h

end QuantumPath
