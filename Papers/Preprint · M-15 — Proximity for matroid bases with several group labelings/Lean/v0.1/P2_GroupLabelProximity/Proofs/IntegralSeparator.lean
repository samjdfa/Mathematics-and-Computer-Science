import P2_GroupLabelProximity.Proofs.Cyclic

namespace BasisExchange.P2

open Finset

variable {E : Type} {s : ℕ}

/-- Place the variable column first so that the other columns do not
change in the cofactor expansion. -/
def bordered (rows : Fin (s + 1) → E) (columns : Fin s → E → ℤ) (v : E → ℤ) :
    Matrix (Fin (s + 1)) (Fin (s + 1)) ℤ :=
  fun i j => Fin.cases (v (rows i)) (fun k => columns k (rows i)) j

def firstCofactor (rows : Fin (s + 1) → E) (columns : Fin s → E → ℤ)
    (i : Fin (s + 1)) : ℤ :=
  (-1) ^ i.val * (fun j k => columns k (rows (i.succAbove j)) : Matrix (Fin s) (Fin s) ℤ).det

def determinantForm (rows : Fin (s + 1) → E) (columns : Fin s → E → ℤ) :
    (E → ℤ) →+ ℤ where
  toFun v := ∑ i, firstCofactor rows columns i * v (rows i)
  map_zero' := by simp
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib]

theorem determinantForm_eq_det (rows : Fin (s + 1) → E) (columns : Fin s → E → ℤ)
    (v : E → ℤ) : determinantForm rows columns v = (bordered rows columns v).det := by
  change (∑ i, firstCofactor rows columns i * v (rows i)) = _
  symm
  first
  | rw [Matrix.det_succ_column_zero]
  | rw [Matrix.det_succ_column _ 0]
  | rw [Matrix.det_succ_col _ 0]
  apply Finset.sum_congr rfl
  intro i _
  simp [firstCofactor, bordered, Matrix.submatrix, mul_assoc, mul_left_comm, mul_comm]

theorem determinantForm_column (rows : Fin (s + 1) → E) (columns : Fin s → E → ℤ)
    (j : Fin s) : determinantForm rows columns (columns j) = 0 := by
  rw [determinantForm_eq_det]
  have ne : (0 : Fin (s + 1)) ≠ j.succ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have equal : ∀ i, bordered rows columns (columns j) i 0 =
      bordered rows columns (columns j) i j.succ := by
    intro i; rfl
  first
  | exact Matrix.det_zero_of_column_eq ne equal
  | exact Matrix.det_eq_zero_of_column_eq ne equal
  | exact?

/-- Clearing denominators in a rational column combination preserves
annihilation by an integral determinant form. No division in the target
group is used. -/
theorem determinantForm_annihilates {rows : Fin (s + 1) → E} {columns : Fin s → E → ℤ}
    {v : E → ℤ} {d : ℤ} (hd : d ≠ 0) (coeff : Fin s → ℤ)
    (combo : d • v = ∑ j, coeff j • columns j) :
    determinantForm rows columns v = 0 := by
  have eq := congrArg (determinantForm rows columns) combo
  simp only [map_zsmul, map_sum, determinantForm_column, smul_zero, sum_const_zero] at eq
  exact (mul_eq_zero.mp (by simpa [zsmul_eq_mul] using eq)).resolve_left hd

/-- The first determinant case of Theorem 5.2, given the chosen minor and
the integral form of the rational span relations for its columns. -/
theorem separator_from_nonzero_minor {F : Set (E → ℤ)} {v : E → ℤ}
    (rows : Fin (s + 1) → E) (columns : Fin s → E → ℤ)
    (cleared : ∀ x ∈ F, ∃ d : ℤ, d ≠ 0 ∧ ∃ coeff : Fin s → ℤ,
      d • x = ∑ j, coeff j • columns j)
    (nonzero : (bordered rows columns v).det ≠ 0) (D : ℕ)
    (hadamard : (bordered rows columns v).det.natAbs ≤ D) :
    ∃ k : ℕ, 0 < k ∧ 2 ^ k ≤ 2 * D ∧
      ∃ map : (E → ℤ) →+ ZMod (2 ^ k),
        (∀ x ∈ Submodule.span ℤ F, map x = 0) ∧ map v ≠ 0 := by
  let φ := determinantForm rows columns
  have kills : ∀ x ∈ Submodule.span ℤ F, φ x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨d, hd, c, eq⟩ := cleared x hx
      exact determinantForm_annihilates hd c eq
    | zero => exact map_zero _
    | add x y hx hy px py => rw [map_add, px, py, add_zero]
    | smul a x hx px => rw [map_zsmul, px, smul_zero]
  apply small_cyclic_separator φ kills _ D _
  · simpa only [φ, determinantForm_eq_det] using nonzero
  · simpa only [φ, determinantForm_eq_det] using hadamard

/-- Projection onto the chosen minor rows preserves the nonmembership
needed in the second determinant case, provided that projection is
injective on the rational span containing the generators and v. -/
theorem outside_projected_span {R S : Type} [AddCommGroup R] [AddCommGroup S]
    {L : Submodule ℤ R} {v : R} {W : Set R} {π : R →ₗ[ℤ] S}
    (cover : (L : Set R) ⊆ W) (hv : v ∈ W) (injective : Set.InjOn π W) (outside : v ∉ L) :
    π v ∉ L.map π := by
  rintro ⟨u, hu, eq⟩
  exact outside ((injective (cover hu) hv eq) ▸ hu)

end BasisExchange.P2
