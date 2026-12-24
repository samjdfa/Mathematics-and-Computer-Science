import QuantumPath.BinaryDilation

namespace QuantumPath

open scoped BigOperators ComplexConjugate

variable {I H R S : Type} [Fintype I] [DecidableEq I]
  [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

structure ProjectiveMeasurement (I H : Type) [Fintype I] [DecidableEq I]
    [Fintype H] [DecidableEq H] where
  projector : I → Matrix H H ℂ
  hermitian : ∀ i, (projector i).conjTranspose = projector i
  product : ∀ i j, projector i * projector j = if i = j then projector i else 0
  total : ∑ i, projector i = 1
  nonzero : ∀ i, projector i ≠ 0

structure SpectralBasis (H R : Type) [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R] where
  vectors : Matrix H R ℂ
  columns : vectors.conjTranspose * vectors = 1
  resolution : vectors * vectors.conjTranspose = 1

namespace ProjectiveMeasurement

variable (P : ProjectiveMeasurement I H)

noncomputable def mixed (U : SpectralBasis H R) (V : SpectralBasis H S) (i : I) :
    Matrix S R ℂ :=
  V.vectors.conjTranspose * P.projector i * U.vectors

noncomputable def diagonalIn (U : SpectralBasis H R) (i : I) (r : R) : ℝ :=
  (P.mixed U U i r r).re

private theorem mixed_star (U : SpectralBasis H R) (V : SpectralBasis H S) (i : I) :
    (P.mixed U V i).conjTranspose = P.mixed V U i := by
  simp [mixed, Matrix.conjTranspose_mul, P.hermitian, mul_assoc]

theorem mixed_gram (U : SpectralBasis H R) (V : SpectralBasis H S) (i j : I) :
    (P.mixed U V i).conjTranspose * P.mixed U V j =
      if i = j then P.mixed U U i else 0 := by
  rw [P.mixed_star]
  unfold mixed
  have eq :
      (U.vectors.conjTranspose * P.projector i * V.vectors) *
        (V.vectors.conjTranspose * P.projector j * U.vectors) =
      U.vectors.conjTranspose *
        (P.projector i * (V.vectors * V.vectors.conjTranspose) * P.projector j) * U.vectors := by
    simp only [mul_assoc]
  rw [eq, V.resolution, mul_one, P.product]
  by_cases same : i = j <;> simp [same]

theorem mixed_cogram (U : SpectralBasis H R) (V : SpectralBasis H S) (i j : I) :
    P.mixed U V j * (P.mixed U V i).conjTranspose =
      if i = j then P.mixed V V i else 0 := by
  have eq := P.mixed_gram V U j i
  rw [P.mixed_star, ← P.mixed_star U V i] at eq
  rw [eq]
  by_cases same : i = j
  · subst j; simp
  · simp [same, Ne.symm same]

theorem diagonalIn_real (U : SpectralBasis H R) (i : I) (r : R) :
    P.mixed U U i r r = (P.diagonalIn U i r : ℂ) := by
  have eq := congrArg (fun M : Matrix R R ℂ => M r r) (P.mixed_star U U i)
  simp only [Matrix.conjTranspose_apply] at eq
  have im := congrArg Complex.im eq
  simp only [Complex.conj_im] at im
  apply Complex.ext
  · rfl
  · simp [show (P.mixed U U i r r).im = 0 by linarith]

theorem diagonalIn_sum_sq (U : SpectralBasis H R) (i : I) (r : R) :
    P.diagonalIn U i r = ∑ q, ‖P.mixed U U i q r‖^2 := by
  have eq := congrArg (fun M : Matrix R R ℂ => (M r r).re) (P.mixed_gram U U i i)
  simp only [if_pos rfl, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum] at eq
  have e (q : R) : (conj (P.mixed U U i q r) * P.mixed U U i q r).re = ‖P.mixed U U i q r‖^2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simpa only [diagonalIn, e] using eq.symm

theorem diagonalIn_nonneg (U : SpectralBasis H R) (i : I) (r : R) :
    0 ≤ P.diagonalIn U i r := by rw [P.diagonalIn_sum_sq]; positivity

theorem diagonalIn_some_positive (U : SpectralBasis H R) (i : I) :
    ∃ r, 0 < P.diagonalIn U i r := by
  classical
  by_contra! none
  have zero : P.mixed U U i = 0 := by
    ext q r
    have h := Finset.single_le_sum (f := fun k => ‖P.mixed U U i k r‖^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ q)
    rw [← P.diagonalIn_sum_sq] at h
    have bad := h.trans (none r)
    simp only [Matrix.zero_apply]
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (P.mixed U U i q r)])
  have eq : U.vectors * (P.mixed U U i) * U.vectors.conjTranspose = P.projector i := by
    unfold mixed
    calc
      _ = (U.vectors * U.vectors.conjTranspose) * P.projector i *
          (U.vectors * U.vectors.conjTranspose) := by simp only [mul_assoc]
      _ = _ := by rw [U.resolution, one_mul, mul_one]
  refine P.nonzero i ?_
  simpa [zero] using eq.symm

theorem measured_positive (U : SpectralBasis H R) (eig : R → ℝ) (ehr : ∀ i, 0 < eig i) (i : I) :
    0 < ∑ r, eig r * P.diagonalIn U i r := by
  obtain ⟨r, hr⟩ := P.diagonalIn_some_positive U i
  exact (mul_pos (ehr r) hr).trans_le (Finset.single_le_sum
    (fun r _ => mul_nonneg (ehr r).le (P.diagonalIn_nonneg U i r)) (Finset.mem_univ r))

/-- The matrix spectral decomposition of a pair of faithful states and
a projective measurement supplies all inputs of modular compression. -/
noncomputable def spectra (U : SpectralBasis H R) (V : SpectralBasis H S)
    (ρ : R → ℝ) (σ : S → ℝ) (hρ : ∀ r, 0 < ρ r) (hσ : ∀ s, 0 < σ s) :
    MeasuredSpectra I R S where
  rho := ρ
  sigma := σ
  rho_pos := hρ
  sigma_pos := hσ
  pBasis := P.diagonalIn U
  qBasis := P.diagonalIn V
  overlap := fun i s r => P.mixed U V i s r
  rho_orthogonal := by
    intro i j r
    have eq := congrArg (fun M : Matrix R R ℂ => M r r) (P.mixed_gram U V i j)
    split
    · next same =>
      subst j
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, P.diagonalIn_real] using eq
    · next ne =>
      simpa [ne, Matrix.mul_apply, Matrix.conjTranspose_apply] using eq
  sigma_orthogonal := by
    intro i j s
    have eq := congrArg (fun M : Matrix S S ℂ => M s s) (P.mixed_cogram U V i j)
    split
    · next same =>
      subst j
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, P.diagonalIn_real, mul_comm] using eq
    · next ne =>
      simpa [ne, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using eq
  p_pos := P.measured_positive U ρ hρ
  q_pos := P.measured_positive V σ hσ

theorem mixed_total (U : SpectralBasis H R) (V : SpectralBasis H S) :
    ∑ i, P.mixed U V i = V.vectors.conjTranspose * U.vectors := by
  unfold mixed
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  rw [P.total, mul_one]

theorem spectral_overlap (U : SpectralBasis H R) (V : SpectralBasis H S) (ρ σ hρ hσ) (r : R) :
    ∑ s, ‖(P.spectra U V ρ σ hρ hσ).totalOverlap s r‖^2 = 1 := by
  let W := V.vectors.conjTranspose * U.vectors
  have total (s : S) :
      (P.spectra U V ρ σ hρ hσ).totalOverlap s r = W s r := by
    have eq := congrArg (fun M : Matrix S R ℂ => M s r) (P.mixed_total U V)
    simpa [W, MeasuredSpectra.totalOverlap, spectra, Matrix.sum_apply] using eq
  have norm : W.conjTranspose * W = 1 := by
    unfold W
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = U.vectors.conjTranspose * (V.vectors * V.vectors.conjTranspose) * U.vectors := by
        simp only [mul_assoc]
      _ = _ := by rw [V.resolution, Matrix.mul_one, U.columns]
  have eq := congrArg (fun M : Matrix R R ℂ => (M r r).re) norm
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
    Complex.re_sum] at eq
  simp only [total]
  have sign (s : S) : (conj (W s r)*W s r).re = ‖W s r‖^2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simpa only [sign] using eq

end ProjectiveMeasurement
end QuantumPath
