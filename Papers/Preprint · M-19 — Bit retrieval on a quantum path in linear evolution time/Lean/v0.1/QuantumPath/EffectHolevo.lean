import QuantumPath.CensoredReplay

namespace QuantumPath

open Filter
open scoped BigOperators ComplexConjugate Topology

variable {H R T S : Type} [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R]
  [Fintype T] [DecidableEq T] [Fintype S] [DecidableEq S]

noncomputable def SpectralBasis.rotate (F : SpectralBasis H H) (U : SpectralBasis H R) :
    SpectralBasis H R where
  vectors := F.vectors.conjTranspose*U.vectors
  columns := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = U.vectors.conjTranspose*(F.vectors*F.vectors.conjTranspose)*U.vectors := by simp [mul_assoc]
      _ = _ := by simp [F.resolution, U.columns]
  resolution := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = F.vectors.conjTranspose*(U.vectors*U.vectors.conjTranspose)*F.vectors := by simp [mul_assoc]
      _ = _ := by simp [U.resolution, F.columns]

theorem rotated_density (F : SpectralBasis H H) (U : SpectralBasis H R) (s : R → ℝ) :
    (F.rotate U).density s = F.vectors.conjTranspose * U.density s * F.vectors := by
  simp [SpectralBasis.rotate, SpectralBasis.density, Matrix.conjTranspose_mul, mul_assoc]

theorem spectral_effect_bounds {E : Matrix H H ℂ}
    (pos : QueryTree.Positive E) (cap : QueryTree.Positive (1-E))
    (F : SpectralBasis H H) (λ : H → ℝ) (diag : F.density λ = E)
    (i : H) : 0 ≤ λ i ∧ λ i ≤ 1 := by
  let w := F.vectors
  let d := Matrix.diagonal (fun j => (λ j : ℂ))
  let u (j : H) : ℂ := w j i
  have wu : (w.conjTranspose).mulVec u = fun j => if j=i then 1 else 0 := by
    funext j
    have eq := congrArg (fun A : Matrix H H ℂ => A j i) F.columns
    simpa [u, w, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply] using eq
  have du : d.mulVec (fun j => if j=i then 1 else 0) = fun j => if j=i then (λ i : ℂ) else 0 := by
    funext j
    by_cases eq : j=i <;> simp [d, Matrix.mulVec_diagonal, eq]
  have Eu : E.mulVec u = fun j => (λ i : ℂ)*u j := by
    rw [← diag]
    change (w*d*w.conjTranspose).mulVec u = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, wu, du]
    funext j
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · simp [u, mul_comm]
    · intro k _ ne; simp [ne]
    · simp
  have norm : energyPair u u = 1 := by
    have eq := congrArg (fun M : Matrix H H ℂ => M i i) F.columns
    simpa [u, w, energyPair, Matrix.mul_apply, Matrix.conjTranspose_apply] using eq
  have val : energyPair u (E.mulVec u) = (λ i : ℂ) := by
    rw [Eu]
    have eq : energyPair u (fun j => (λ i : ℂ)*u j) = (λ i : ℂ)*energyPair u u := by
      simp only [energyPair, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [eq, norm, mul_one]
  have other : energyPair u ((1-E).mulVec u) = 1-(λ i : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← val, ← norm]
    simp only [energyPair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have lo := pos u
  have hi := cap u
  rw [val, Complex.ofReal_re] at lo
  rw [other, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hi
  exact ⟨lo, by linarith⟩

noncomputable def effectLaw (E A : Matrix H H ℂ) (j : Bool) : ℝ :=
  ((if j then E else 1-E)*A).trace.re

private theorem trace_rect {J K : Type} [Fintype J] [Fintype K]
    (A : Matrix J K ℂ) (B : Matrix K J ℂ) : (A*B).trace = (B*A).trace := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [mul_comm]

theorem effectLaw_rotated (E A : Matrix H H ℂ) (F : SpectralBasis H H)
    (λ : H → ℝ) (diag : F.density λ = E) (b : Bool) :
    effectLaw E A b = diagonalOutcome λ (F.vectors.conjTranspose*A*F.vectors) b := by
  let W := F.vectors
  let Δ := Matrix.diagonal (fun j => (λ j : ℂ))
  have fact : (if b then E else 1-E) =
      W * (if b then Δ else 1-Δ) * W.conjTranspose := by
    cases b
    · have eq : W * (1-Δ) * W.conjTranspose = 1 - W*Δ*W.conjTranspose := by
        rw [mul_sub, sub_mul, mul_one, F.resolution]
      simpa [W, Δ, SpectralBasis.density, diag] using eq.symm
    · simpa [W, Δ, SpectralBasis.density, diag]
  rw [effectLaw, fact]
  have cyclic :
      (W*(if b then Δ else 1-Δ)*W.conjTranspose*A).trace =
        ((if b then Δ else 1-Δ)*(W.conjTranspose*A*W)).trace := by
    calc
      _ = (W*((if b then Δ else 1-Δ)*W.conjTranspose*A)).trace := by simp only [mul_assoc]
      _ = _ := by rw [trace_rect]; simp only [mul_assoc]
  rw [cyclic]
  let B := W.conjTranspose*A*W
  cases b
  · simp only [Bool.false_eq_true, if_false, Δ, sub_mul, one_mul,
      Matrix.trace_sub, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
      Complex.sub_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, diagonalOutcome, ← Finset.sum_sub_distrib, sub_mul, one_mul]
  · simp [diagonalOutcome, Δ, Matrix.trace, Matrix.diagonal_mul,
      Complex.re_sum, Complex.mul_re, W]

/-- Binary effects on the genuine summary space obey Holevo even when
the measured eigenbasis and the ensemble eigenbases differ. -/
theorem binary_effect_holevo [Nonempty H] [Nonempty R] [Nonempty T] [Nonempty S]
    (U : SpectralBasis H R) (V : SpectralBasis H T) (W : SpectralBasis H S)
    (ρ : R → ℝ) (τ : T → ℝ) (σ : S → ℝ)
    (rnon : ∀ r, 0 ≤ ρ r) (tnon : ∀ r, 0 ≤ τ r) (snon : ∀ r, 0 ≤ σ r)
    (traceOne : ∑ s, σ s = 1)
    (mean : W.density σ = ((1/2 : ℝ) : ℂ) • (U.density ρ+V.density τ))
    (E : Matrix H H ℂ) (pos : QueryTree.Positive E) (cap : QueryTree.Positive (1-E))
    (F : SpectralBasis H H) (λ : H → ℝ) (spectral : F.density λ = E) :
    eigenEntropy (effectLaw E (W.density σ)) -
      (eigenEntropy (effectLaw E (U.density ρ))+eigenEntropy (effectLaw E (V.density τ)))/2 ≤
    eigenEntropy σ - (eigenEntropy ρ+eigenEntropy τ)/2 := by
  have range := spectral_effect_bounds pos cap F λ spectral
  have mean' : (F.rotate W).density σ =
      ((1/2 : ℝ) : ℂ) • ((F.rotate U).density ρ+(F.rotate V).density τ) := by
    simp only [rotated_density]
    rw [mean, mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
  have law {J : Type} [Fintype J] [DecidableEq J] (B : SpectralBasis H J) (s : J → ℝ) :
      effectLaw E (B.density s) = diagonalOutcome λ ((F.rotate B).density s) := by
    funext b
    rw [rotated_density, ← effectLaw_rotated E _ F λ spectral]
  simp only [law]
  exact diagonal_effect_holevo λ range (F.rotate U) (F.rotate V) (F.rotate W)
    ρ τ σ rnon tnon snon traceOne mean'

/-- The two common forms of the finite spectral theorem have the
same matrix representation. Resolve the conjugation explicitly to
separate the linear-algebra statement from its library presentation. -/
theorem spectral_density_of_diagonal (E : Matrix H H ℂ)
    (F : SpectralBasis H H) (λ : H → ℝ)
    (diag : F.vectors.conjTranspose*E*F.vectors=Matrix.diagonal (fun i => (λ i : ℂ))) :
    F.density λ=E := by
  unfold SpectralBasis.density
  rw [← diag]
  calc
    _ = (F.vectors*F.vectors.conjTranspose)*E*
          (F.vectors*F.vectors.conjTranspose) := by simp only [mul_assoc]
    _ = E := by rw [F.resolution,one_mul,mul_one]

theorem spectral_density_of_eigenvectors (E : Matrix H H ℂ)
    (F : SpectralBasis H H) (λ : H → ℝ)
    (eigen : ∀ i j, (E*F.vectors) i j=F.vectors i j*(λ j : ℂ)) :
    F.density λ=E := by
  have eq : E*F.vectors=F.vectors*Matrix.diagonal (fun i => (λ i : ℂ)) := by
    ext i j
    rw [Matrix.mul_diagonal,eigen]
  unfold SpectralBasis.density
  rw [← eq,mul_assoc,F.resolution,mul_one]

theorem binaryEffect_has_spectral_basis (E : Matrix H H ℂ) (hE : E.conjTranspose = E) :
    ∃ (F : SpectralBasis H H) (λ : H → ℝ), F.density λ = E := by
  have hermitian : E.IsHermitian := hE
  let U := hermitian.eigenvectorUnitary
  let W : Matrix H H ℂ := U
  have columns : W.conjTranspose*W=1 := by
    first
    | exact U.property.1
    | exact Unitary.star_mul_self U.property
    | exact?
  have resolution : W*W.conjTranspose=1 := by
    first
    | exact U.property.2
    | exact Unitary.mul_star_self U.property
    | exact?
  let F : SpectralBasis H H := ⟨W,columns,resolution⟩
  refine ⟨F,hermitian.eigenvalues,?_⟩
  first
  | simpa [SpectralBasis.density,F,W] using hermitian.spectral_theorem.symm
  | simpa [SpectralBasis.density,F,W] using hermitian.spectral_theorem
  | apply spectral_density_of_diagonal
    first
    | simpa [F,W] using hermitian.spectral_theorem
    | simpa [F,W] using hermitian.spectral_theorem.symm
    | exact?
  | apply spectral_density_of_eigenvectors
    intro i j
    exact?

end QuantumPath
