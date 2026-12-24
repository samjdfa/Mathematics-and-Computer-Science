import QuantumPath.PathExposureCost

namespace QuantumPath

open scoped BigOperators ComplexConjugate

variable {Q H : Type} [Fintype Q] [DecidableEq Q] [Fintype H] [DecidableEq H] [Nonempty Q]

private theorem density_product {R : Type} [Fintype R] [DecidableEq R]
    (U : SpectralBasis Q R) (a b : R → ℝ) :
    U.density a * U.density b = U.density (fun r => a r*b r) := by
  unfold SpectralBasis.density
  have diagonal :
      Matrix.diagonal (fun r => (a r : ℂ)) * Matrix.diagonal (fun r => (b r : ℂ)) =
        Matrix.diagonal (fun r => (a r*b r : ℝ)) := by
    ext i j
    simp [Matrix.mul_diagonal, Matrix.diagonal_apply, Complex.ofReal_mul]
  calc
    _ = U.vectors *
        (Matrix.diagonal (fun r => (a r : ℂ))*(U.vectors.conjTranspose*U.vectors)*
          Matrix.diagonal (fun r => (b r : ℂ))) * U.vectors.conjTranspose := by simp only [mul_assoc]
    _ = _ := by rw [U.columns,mul_one,diagonal]

private theorem density_add {R : Type} [Fintype R] [DecidableEq R]
    (U : SpectralBasis Q R) (a b : R → ℝ) :
    U.density (fun r => a r+b r) = U.density a+U.density b := by
  unfold SpectralBasis.density
  rw [show Matrix.diagonal (fun r => ((a r+b r : ℝ) : ℂ)) =
      Matrix.diagonal (fun r => (a r : ℂ))+Matrix.diagonal (fun r => (b r : ℂ)) by
    ext i j; by_cases h : i=j <;> simp [Matrix.diagonal_apply, h]]
  rw [mul_add,add_mul]

private theorem density_one {R : Type} [Fintype R] [DecidableEq R]
    (U : SpectralBasis Q R) : U.density (fun _ => 1) = 1 := by
  unfold SpectralBasis.density
  rw [show Matrix.diagonal (fun _ : R => ((1 : ℝ) : ℂ)) = 1 by ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply],
    mul_one,U.resolution]

private theorem density_hermitian {R : Type} [Fintype R] [DecidableEq R]
    (U : SpectralBasis Q R) (s : R → ℝ) : (U.density s).conjTranspose = U.density s := by
  unfold SpectralBasis.density
  simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_diagonal, mul_assoc]

/-- Every binary effect can itself be implemented as a two-branch
instrument on the original summary, by taking the square roots of the
effect and its complement in their common eigenbasis. -/
theorem decoder_of_effect (E : Matrix Q Q ℂ) (herm : E.conjTranspose=E)
    (pos : QueryTree.Positive E) (comp : QueryTree.Positive (1-E)) :
    ∃ D : Decoder Q, D.effect true = E := by
  obtain ⟨F, λ, realizes⟩ := binaryEffect_has_spectral_basis E herm
  have bounds := spectral_effect_bounds pos comp F λ realizes
  let K (j : Fin 2) := F.density fun r =>
    if j=1 then Real.sqrt (λ r) else Real.sqrt (1-λ r)
  have zeroEq : (K 0).conjTranspose*K 0 = 1-E := by
    dsimp [K]
    have h : (0 : Fin 2) ≠ 1 := by decide
    simp only [h, if_false, density_hermitian, density_product, ← pow_two,
      Real.sq_sqrt (sub_nonneg.mpr (bounds _).2)]
    have sum := density_add F (fun r => 1-λ r) λ
    simp only [sub_add_cancel, density_one, realizes] at sum
    exact eq_sub_of_add_eq sum.symm
  have oneEq : (K 1).conjTranspose*K 1 = E := by
    dsimp [K]
    simp only [if_true, density_hermitian, density_product, ← pow_two, Real.sq_sqrt (bounds _).1, realizes]
  have normal : ∑ j, (K j).conjTranspose*K j=1 := by
    rw [Fin.sum_univ_two,zeroEq,oneEq, sub_add_cancel]
  let D : Decoder Q := .instrument 2 K normal (fun j => .answer (decide (j=1)))
  refine ⟨D, ?_⟩
  unfold D Decoder.effect
  rw [Fin.sum_univ_two]
  simp only [show (0 : Fin 2) ≠ 1 by decide, decide_false, decide_true, Bool.false_eq_true,
    if_false, if_true, mul_zero, zero_mul, zero_add, mul_one, oneEq]

/-- The fixed-workspace decoder can be replaced by one acting on the
summary alone, with exactly the same probability for every output
on every summary density. -/
theorem workspace_eliminate (J : WorkspacePreparation Q H) (D : Decoder H) :
    ∃ D' : Decoder Q, ∀ ρ b, D'.probability b ρ = D.probability b (J.embed ρ) := by
  let E := J.pull (D.effect true)
  have herm := J.pull_hermitian _ (D.effect_hermitian true)
  have pos := J.pull_positive _ (D.effect_positive true)
  have comp : QueryTree.Positive (1-E) := by
    rw [← J.pull_one]
    exact (J.pull_sub 1 _).symm ▸ J.pull_positive _ D.effect_bounded_above
  obtain ⟨D',trueEq⟩ := decoder_of_effect E herm pos comp
  have total : ∑ b, D'.effect b = 1 := by rw [Fintype.sum_bool,D'.effect_total]
  have falseEq : D'.effect false = J.pull (D.effect false) := by
    have sum : D'.effect false+E=1 := by rw [← trueEq, D'.effect_total]
    have pullsum : J.pull (D.effect false)+E=1 := by
      simp only [E, WorkspacePreparation.pull, ← add_mul, ← mul_add, D.effect_total, mul_one,J.isometry]
    exact add_right_cancel (sum.trans pullsum.symm)
  refine ⟨D', fun ρ b => ?_⟩
  rw [← D'.effect_born, ← D.effect_born]
  cases b
  · rw [falseEq,J.pull_born]
  · rw [trueEq,J.pull_born]

end QuantumPath
