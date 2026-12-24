import QuantumPath.SpectralMeasurement

namespace QuantumPath

open scoped BigOperators ComplexConjugate

variable {I H R T S : Type} [Fintype I] [DecidableEq I]
  [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]
  [Fintype S] [DecidableEq S]

noncomputable def SpectralBasis.density (U : SpectralBasis H R) (spectrum : R → ℝ) : Matrix H H ℂ :=
  U.vectors * Matrix.diagonal (fun r => (spectrum r : ℂ)) * U.vectors.conjTranspose

private theorem trace_cyclic {J K : Type} [Fintype J] [Fintype K]
    (A : Matrix J K ℂ) (B : Matrix K J ℂ) : (A*B).trace = (B*A).trace := by
  unfold Matrix.trace
  simp only [Matrix.mul_apply, Matrix.diag_apply]
  rw [Finset.sum_comm]
  simp_rw [mul_comm]

private theorem diagonal_trace {J : Type} [Fintype J] [DecidableEq J] (A : Matrix J J ℂ) (s : J → ℝ) :
    (A * Matrix.diagonal (fun j => (s j : ℂ))).trace = ∑ j, A j j * (s j : ℂ) := by
  simp [Matrix.trace, Matrix.mul_diagonal]

theorem density_trace (U : SpectralBasis H R) (ρ : R → ℝ) :
    (U.density ρ).trace = ∑ j, (ρ j : ℂ) := by
  unfold SpectralBasis.density
  rw [trace_cyclic, ← mul_assoc, U.columns, one_mul]
  simp [Matrix.trace]

private theorem density_in_basis (U : SpectralBasis H R) (V : SpectralBasis H S)
    (ρ : R → ℝ) (s : S) :
    ((V.vectors.conjTranspose * U.density ρ * V.vectors) s s).re =
      ∑ r, ρ r * ‖(V.vectors.conjTranspose*U.vectors) s r‖^2 := by
  let W := V.vectors.conjTranspose * U.vectors
  have eq :
      V.vectors.conjTranspose*U.density ρ*V.vectors =
      W*Matrix.diagonal (fun r => (ρ r : ℂ))*W.conjTranspose := by
    simp [SpectralBasis.density, W, Matrix.conjTranspose_mul, mul_assoc]
  rw [eq]
  simp only [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [show W s r * (ρ r : ℂ) * conj (W s r) = (ρ r : ℂ) * (W s r * conj (W s r)) by ring,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp [W]

private theorem density_own_basis (V : SpectralBasis H S) (σ : S → ℝ) :
    V.vectors.conjTranspose * V.density σ * V.vectors = Matrix.diagonal (fun s => (σ s : ℂ)) := by
  unfold SpectralBasis.density
  calc
    _ = (V.vectors.conjTranspose*V.vectors)*Matrix.diagonal (fun s => (σ s : ℂ))*
      (V.vectors.conjTranspose*V.vectors) := by simp only [mul_assoc]
    _ = _ := by simp [V.columns]

namespace ProjectiveMeasurement

variable (P : ProjectiveMeasurement I H)

theorem projected_born (U : SpectralBasis H R) (ρ : R → ℝ) (i : I) :
    (∑ r, ρ r * P.diagonalIn U i r) = ( (P.projector i * U.density ρ).trace ).re := by
  have eq :
      P.projector i * U.density ρ =
        (P.projector i * U.vectors * Matrix.diagonal (fun r => (ρ r : ℂ))) * U.vectors.conjTranspose := by
    simp [SpectralBasis.density, mul_assoc]
  rw [eq, trace_cyclic]
  have rearrange :
      U.vectors.conjTranspose * (P.projector i * U.vectors * Matrix.diagonal (fun r => (ρ r : ℂ))) =
        P.mixed U U i * Matrix.diagonal (fun r => (ρ r : ℂ)) := by
    simp [mixed, mul_assoc]
  rw [rearrange, diagonal_trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp [diagonalIn, Complex.mul_re, mul_comm]

theorem projected_born_total (U : SpectralBasis H R) (ρ : R → ℝ) (mass : ∑ r, ρ r = 1) :
    (∑ i, ∑ r, ρ r * P.diagonalIn U i r) = 1 := by
  simp only [P.projected_born, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, P.total, one_mul,
    density_trace, Complex.re_sum, Complex.ofReal_re, mass]

/-- Binary Holevo with the arithmetic mean of the two actual density
matrices. Changing bases isometry, measurement probabilities, and the
mean-state eigenbasis compatibility all follow from the matrix data. -/
theorem faithful_matrix_binary_holevo
    (U : SpectralBasis H R) (V : SpectralBasis H T) (W : SpectralBasis H S)
    (ρ : R → ℝ) (τ : T → ℝ) (σ : S → ℝ)
    (rpos : ∀ r, 0 < ρ r) (tpos : ∀ r, 0 < τ r) (spos : ∀ r, 0 < σ r)
    (traceOne : ∑ s, σ s = 1)
    (mean : W.density σ = ((1/2 : ℝ) : ℂ) • (U.density ρ+V.density τ)) :
    1 - (∑ i, (P.projector i*W.density σ).trace.re *
      binaryEntropy ((P.projector i*V.density τ).trace.re /
        (2*(P.projector i*W.density σ).trace.re))) ≤
    eigenEntropy σ - (eigenEntropy ρ+eigenEntropy τ)/2 := by
  let D₀ := P.spectra U W ρ σ rpos spos
  let D₁ := P.spectra V W τ σ tpos spos
  have mix₀ (s : S) (r : R) : D₀.totalOverlap s r = (W.vectors.conjTranspose*U.vectors) s r := by
    simpa [D₀, MeasuredSpectra.totalOverlap, spectra, Matrix.sum_apply] using
      congrArg (fun A : Matrix S R ℂ => A s r) (P.mixed_total U W)
  have mix₁ (s : S) (r : T) : D₁.totalOverlap s r = (W.vectors.conjTranspose*V.vectors) s r := by
    simpa [D₁, MeasuredSpectra.totalOverlap, spectra, Matrix.sum_apply] using
      congrArg (fun A : Matrix S T ℂ => A s r) (P.mixed_total V W)
  have average (s : S) :
      ((∑ r, D₀.rho r*‖D₀.totalOverlap s r‖^2) +
        (∑ r, D₁.rho r*‖D₁.totalOverlap s r‖^2))/2 = D₀.sigma s := by
    have eq :
        (Matrix.diagonal (fun s => (σ s : ℂ)) : Matrix S S ℂ) =
          ((1/2 : ℝ) : ℂ) •
            (W.vectors.conjTranspose * U.density ρ * W.vectors +
              W.vectors.conjTranspose * V.density τ * W.vectors) := by
      rw [← density_own_basis W σ, mean, mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
    have scalar := congrArg (fun A : Matrix S S ℂ => (A s s).re) eq
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
      Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re,
      density_in_basis] at scalar
    simp only [mix₀, mix₁, D₀, D₁, spectra]
    linarith
  have qeq (i : I) : D₀.measuredQ i = D₁.measuredQ i := rfl
  have qMean (i : I) : D₀.measuredQ i = (D₀.measuredP i+D₁.measuredP i)/2 := by
    change (∑ r, σ r*P.diagonalIn W i r) =
      ((∑ r, ρ r*P.diagonalIn U i r)+(∑ r, τ r*P.diagonalIn V i r))/2
    rw [P.projected_born, P.projected_born, P.projected_born, mean, mul_smul_comm,
      mul_add, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
    ring
  have bound := fair_binary_holevo D₀ D₁ rfl (P.spectral_overlap U W ρ σ rpos spos)
    (P.spectral_overlap V W τ σ tpos spos) average qeq qMean (P.projected_born_total W σ traceOne)
  simpa only [D₀, D₁, MeasuredSpectra.measuredQ, MeasuredSpectra.measuredP, spectra,
    P.projected_born] using bound

end ProjectiveMeasurement
end QuantumPath
