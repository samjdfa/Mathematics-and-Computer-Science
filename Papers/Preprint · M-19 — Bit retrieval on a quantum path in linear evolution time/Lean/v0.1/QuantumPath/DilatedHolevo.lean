import QuantumPath.DecoderEffects

namespace QuantumPath

open scoped BigOperators ComplexConjugate

variable {H R T S : Type} [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R]
  [Fintype T] [DecidableEq T] [Fintype S] [DecidableEq S]

def binaryTensor (A : Matrix H R ℂ) (B : Matrix Bool Bool ℂ) :
    Matrix (H × Bool) (R × Bool) ℂ :=
  fun i j => A i.1 j.1 * B i.2 j.2

theorem binaryTensor_mul (A : Matrix H R ℂ) (B : Matrix R S ℂ) (C D : Matrix Bool Bool ℂ) :
    binaryTensor A C * binaryTensor B D = binaryTensor (A*B) (C*D) := by
  ext i j
  unfold binaryTensor
  simp only [Matrix.mul_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem binaryTensor_star (A : Matrix H R ℂ) (B : Matrix Bool Bool ℂ) :
    (binaryTensor A B).conjTranspose = binaryTensor A.conjTranspose B.conjTranspose := by
  ext i j
  simp [binaryTensor, Matrix.conjTranspose_apply]

theorem binaryTensor_one : binaryTensor (1 : Matrix H H ℂ) (1 : Matrix Bool Bool ℂ) = 1 := by
  ext i j
  simp only [binaryTensor, Matrix.one_apply, Prod.ext_iff]
  by_cases a : i.1 = j.1 <;> by_cases b : i.2 = j.2 <;> simp [a,b]

theorem binaryTensor_add (A B : Matrix H R ℂ) (C : Matrix Bool Bool ℂ) :
    binaryTensor (A+B) C = binaryTensor A C+binaryTensor B C := by
  ext i j
  simp [binaryTensor, add_mul]

theorem binaryTensor_smul (a : ℂ) (A : Matrix H R ℂ) (C : Matrix Bool Bool ℂ) :
    binaryTensor (a • A) C = a • binaryTensor A C := by
  ext i j
  simp [binaryTensor, Matrix.smul_apply, smul_eq_mul, mul_assoc]

def binaryGround : Matrix Bool Bool ℂ :=
  Matrix.diagonal (fun b => if b then 0 else 1)

noncomputable def SpectralBasis.binaryLift (U : SpectralBasis H R) :
    SpectralBasis (H × Bool) (R × Bool) where
  vectors := binaryTensor U.vectors 1
  columns := by rw [binaryTensor_star, Matrix.conjTranspose_one, binaryTensor_mul,
    U.columns, one_mul, binaryTensor_one]
  resolution := by rw [binaryTensor_star, Matrix.conjTranspose_one, binaryTensor_mul,
    U.resolution, one_mul, binaryTensor_one]

def paddedSpectrum (s : R → ℝ) (x : R × Bool) : ℝ :=
  if x.2 then 0 else s x.1

theorem padded_entropy (s : R → ℝ) : eigenEntropy (paddedSpectrum s) = eigenEntropy s := by
  simp [eigenEntropy, Fintype.sum_prod_type, Fintype.sum_bool, paddedSpectrum]

theorem padded_trace (s : R → ℝ) : ∑ x, paddedSpectrum s x = ∑ j, s j := by
  simp [Fintype.sum_prod_type, Fintype.sum_bool, paddedSpectrum]

theorem lifted_density (U : SpectralBasis H R) (s : R → ℝ) :
    U.binaryLift.density (paddedSpectrum s) = binaryTensor (U.density s) binaryGround := by
  have diag : (Matrix.diagonal (fun x => (paddedSpectrum s x : ℂ)) :
      Matrix (R × Bool) (R × Bool) ℂ) =
      binaryTensor (Matrix.diagonal fun i => (s i : ℂ)) binaryGround := by
    ext i j
    simp only [binaryTensor, binaryGround, Matrix.diagonal_apply, Prod.ext_iff]
    by_cases a : i.1 = j.1 <;> by_cases b : i.2 = j.2 <;> cases v : i.2 <;> simp [paddedSpectrum, a,b,v]
  unfold SpectralBasis.density SpectralBasis.binaryLift
  simp only [diag, binaryTensor_mul, binaryTensor_star, Matrix.conjTranspose_one, one_mul, mul_one]

private theorem dilation_diagonal (λ : H → ℝ) (h : ∀ j, 0 ≤ λ j ∧ λ j ≤ 1) (i : H) :
    binaryProjection λ (i,false) (i,false) = (λ i : ℂ) ∧
      binaryProjection λ (i,true) (i,true) = (↑(1-λ i) : ℂ) := by
  simp only [binaryProjection, Prod.fst, Prod.snd, if_pos rfl, dilationWeight,
    Bool.false_eq_true, if_false, if_true, ← Complex.ofReal_mul, ← pow_two,
    Real.sq_sqrt (h i).1, Real.sq_sqrt (sub_nonneg.mpr (h i).2), true_and]

noncomputable def effectDilation [Nonempty H] (λ : H → ℝ) (h : ∀ j, 0 ≤ λ j ∧ λ j ≤ 1) :
    ProjectiveMeasurement Bool (H × Bool) where
  projector := fun b => if b then binaryProjection λ else 1-binaryProjection λ
  hermitian := by
    intro b
    cases b
    · simpa using (binaryProjection_complement λ h).2.2.2
    · simpa using binaryProjection_hermitian λ
  product := by
    intro i j
    have c := binaryProjection_complement λ h
    cases i <;> cases j <;> simp [c.1, c.2.1, c.2.2.1, binaryProjection_idempotent λ h]
  total := by simp [Fintype.sum_bool]
  nonzero := by
    intro flag eq
    let i : H := Classical.choice inferInstance
    obtain ⟨a,b⟩ := dilation_diagonal λ h i
    have eq₁ := congrArg (fun M : Matrix (H × Bool) (H × Bool) ℂ => (M (i,false) (i,false)).re) eq
    have eq₂ := congrArg (fun M : Matrix (H × Bool) (H × Bool) ℂ => (M (i,true) (i,true)).re) eq
    cases flag <;> simp [a,b,Matrix.one_apply, Matrix.sub_apply, Complex.sub_re] at eq₁ eq₂ <;> linarith

noncomputable def diagonalOutcome (λ : H → ℝ) (A : Matrix H H ℂ) (b : Bool) : ℝ :=
  ∑ i, (if b then λ i else 1-λ i) * (A i i).re

theorem dilation_born [Nonempty H] (λ : H → ℝ) (h : ∀ j, 0 ≤ λ j ∧ λ j ≤ 1)
    (A : Matrix H H ℂ) (b : Bool) :
    (effectDilation λ h).born (binaryTensor A binaryGround) b = diagonalOutcome λ A b := by
  simp only [ProjectiveMeasurement.born, effectDilation, diagonalOutcome, Matrix.trace,
    Matrix.diag_apply, Complex.re_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have diag₀ := (dilation_diagonal λ h i).1
  rw [Fintype.sum_bool]
  have product (c : Bool) :
      (((if b then binaryProjection λ else 1-binaryProjection λ) * binaryTensor A binaryGround)
        (i,c) (i,c)).re =
        if c then 0 else (if b then λ i else 1-λ i)*(A i i).re := by
    simp only [Matrix.mul_apply, Complex.re_sum, Fintype.sum_prod_type]
    cases c
    · rw [if_neg Bool.false_ne_true, Finset.sum_eq_single i]
      · rw [Fintype.sum_bool]
        cases b <;> simp [binaryTensor, binaryGround, Matrix.diagonal_apply, Matrix.one_apply,
          Matrix.sub_apply, diag₀, Complex.mul_re, Complex.sub_re, Complex.sub_im] <;> ring
      · intro j _ ne
        rw [Fintype.sum_bool]
        cases b <;> simp [binaryTensor, binaryGround, binaryProjection, Matrix.diagonal_apply,
          Matrix.one_apply, Matrix.sub_apply, Ne.symm ne, Prod.ext_iff]
      · simp
    · simp [binaryTensor, binaryGround, Matrix.diagonal_apply]
  rw [product, product]
  simp

/-- Holevo bounds any binary effect with eigenvalues in [0,1].
The projective dilation only pads the original spectra with zeros,
so its entropy difference retains the original memory bound. -/
theorem diagonal_effect_holevo [Nonempty H] [Nonempty R] [Nonempty T] [Nonempty S]
    (λ : H → ℝ) (h : ∀ i, 0 ≤ λ i ∧ λ i ≤ 1)
    (U : SpectralBasis H R) (V : SpectralBasis H T) (W : SpectralBasis H S)
    (ρ : R → ℝ) (τ : T → ℝ) (σ : S → ℝ)
    (rnon : ∀ r, 0 ≤ ρ r) (tnon : ∀ r, 0 ≤ τ r) (snon : ∀ r, 0 ≤ σ r)
    (traceOne : ∑ s, σ s = 1)
    (mean : W.density σ = ((1/2 : ℝ) : ℂ) • (U.density ρ+V.density τ)) :
    eigenEntropy (diagonalOutcome λ (W.density σ)) -
      (eigenEntropy (diagonalOutcome λ (U.density ρ)) +
        eigenEntropy (diagonalOutcome λ (V.density τ)))/2 ≤
      eigenEntropy σ - (eigenEntropy ρ+eigenEntropy τ)/2 := by
  let P := effectDilation λ h
  have add : W.binaryLift.density (paddedSpectrum σ) =
      ((1/2 : ℝ) : ℂ) •
        (U.binaryLift.density (paddedSpectrum ρ)+V.binaryLift.density (paddedSpectrum τ)) := by
    simp only [lifted_density, mean, binaryTensor_smul, binaryTensor_add]
  have nonnegative {X : Type} (x : X → ℝ) (nx : ∀ i, 0 ≤ x i) (r : X × Bool) :
      0 ≤ paddedSpectrum x r := by unfold paddedSpectrum; split <;> simp [nx]
  have cap := P.matrix_binary_holevo U.binaryLift V.binaryLift W.binaryLift
    (paddedSpectrum ρ) (paddedSpectrum τ) (paddedSpectrum σ)
    (nonnegative ρ rnon) (nonnegative τ tnon) (nonnegative σ snon)
    ((padded_trace σ).trans traceOne) add
  simpa only [P, lifted_density, padded_entropy, ← Function.funext_iff, dilation_born] using cap

end QuantumPath
