import P2_GroupLabelProximity.Proofs.MinorBounds

namespace BasisExchange.P2

open Finset

variable {n : ℕ}

/-- The determinant of the Gram matrix of perpendicular columns is the
product of their squared norms. -/
theorem det_sq_orthogonal (Q : Matrix (Fin n) (Fin n) ℝ)
    (orthogonal : ∀ i j, i ≠ j → ∑ k, Q k i * Q k j = 0) :
    Q.det ^ 2 = ∏ i, ∑ k, (Q k i) ^ 2 := by
  classical
  have gram : Q.transpose * Q = Matrix.diagonal fun i => ∑ k, (Q k i) ^ 2 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    by_cases eq : i = j
    · subst j
      simp [pow_two]
    · simpa [eq] using orthogonal i j eq
  calc
    _ = (Q.transpose * Q).det := by rw [Matrix.det_mul, Matrix.det_transpose, pow_two]
    _ = _ := by rw [gram, Matrix.det_diagonal]

/-- The determinant step of Gram–Schmidt's proof of Hadamard. A triangular
change of columns with diagonal ones preserves the determinant, while
the perpendicular column norms bound it. -/
theorem hadamard_of_orthogonalization (A Q R : Matrix (Fin n) (Fin n) ℝ)
    (decomposition : A = Q * R) (upper : R.BlockTriangular id) (unit : ∀ j, R j j = 1)
    (orthogonal : ∀ i j, i ≠ j → ∑ k, Q k i * Q k j = 0)
    (norms : ∀ i, (∑ k, (Q k i) ^ 2) ≤ ∑ k, (A k i) ^ 2) :
    |A.det| ≤ ∏ i, Real.sqrt (∑ k, (A k i) ^ 2) := by
  have detR : R.det = 1 := by
    rw [Matrix.det_of_upperTriangular _ upper]
    simp [unit]
  have detA : A.det = Q.det := by rw [decomposition, Matrix.det_mul, detR, mul_one]
  have nonneg (i : Fin n) : 0 ≤ ∑ k, (A k i) ^ 2 :=
    sum_nonneg fun k _ => sq_nonneg _
  have square : |A.det| ^ 2 ≤ (∏ i, Real.sqrt (∑ k, (A k i) ^ 2)) ^ 2 := by
    rw [sq_abs, detA, det_sq_orthogonal Q orthogonal, ← prod_pow]
    simp only [Real.sq_sqrt, nonneg]
    exact prod_le_prod (fun i _ => sum_nonneg fun k _ => sq_nonneg _) (fun i _ => norms i)
  have pos : 0 ≤ ∏ i, Real.sqrt (∑ k, (A k i) ^ 2) :=
    prod_nonneg fun i _ => Real.sqrt_nonneg _
  by_contra! bad
  have mul := mul_pos (sub_pos.mpr bad) (show 0 < |A.det| +
    ∏ i, Real.sqrt (∑ k, (A k i) ^ 2) by linarith [pos])
  nlinarith only [mul, square]

end BasisExchange.P2
