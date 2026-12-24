import P2_GroupLabelProximity.Proofs.IntegerElimination

namespace BasisExchange.P2

open Finset

variable {n : ℕ}

theorem block_det (A : IntMatrix (n + 1)) (zeros : ∀ j : Fin n, A j.succ 0 = 0) :
    A.det = A 0 0 * (lowerBlock A).det := by
  classical
  rw [Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
  · simp [lowerBlock, Matrix.submatrix]
  · intro i _ ne
    cases i using Fin.cases
    · exact False.elim (ne rfl)
    · simp [zeros]
  · simp

theorem integer_mulVec_injective (A : IntMatrix n) (nonzero : A.det ≠ 0) :
    Function.Injective A.mulVec := by
  intro x y eq
  have lifted := congrArg A.adjugate.mulVec eq
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul] at lifted
  funext i
  have hi := congrFun lifted i
  have entry (w : IntVector n) :
      ((A.det • (1 : IntMatrix n)).mulVec w) i = A.det * w i := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [zsmul_eq_mul]
  rw [entry, entry] at hi
  exact (mul_right_inj' nonzero).mp hi

/-- The integral column lattice of a nonsingular square matrix has
a transversal of cardinality exactly the absolute determinant. -/
theorem determinant_transversal (n : ℕ) (A : IntMatrix n) (nonzero : A.det ≠ 0) :
    ∃ T : Finset (IntVector n), Transversal A T ∧ T.card = A.det.natAbs := by
  classical
  induction n with
  | zero =>
    refine ⟨{0}, ?_, by simp⟩
    intro x
    refine ⟨0, ⟨by simp, 0, Subsingleton.elim _ _⟩, ?_⟩
    exact fun y _ => Subsingleton.elim _ _
  | succ n ih =>
    obtain ⟨B, ⟨h⟩, bp, clears⟩ := clear_first_column A nonzero
    have dB : B.det ≠ 0 := by rw [← h.determinant]; exact nonzero
    have dTail : (lowerBlock B).det ≠ 0 := by
      intro contrary
      exact dB (by rw [block_det B clears, contrary, mul_zero])
    obtain ⟨T, complete, card⟩ := ih (lowerBlock B) dTail
    obtain ⟨U, rep, size⟩ := extend_transversal B clears bp
      (integer_mulVec_injective _ dTail) T complete
    obtain ⟨S, final, eq⟩ := h.transversal rep
    refine ⟨S, final, ?_⟩
    rw [eq, size, card, h.determinant, block_det B clears, Int.natAbs_mul]

/-- The exact determinant-index theorem for square integer matrices. -/
theorem lattice_index_eq_det (n : ℕ) (A : IntMatrix n) (nonzero : A.det ≠ 0) :
    ∃ f : Fintype (IntVector n ⧸ (latticeMap A).range),
      @Fintype.card _ f = A.det.natAbs := by
  obtain ⟨T, rep, card⟩ := determinant_transversal n A nonzero
  obtain ⟨f, eq⟩ := quotient_card_of_transversal rep
  exact ⟨f, eq.trans card⟩

/-- A projected generator matrix has its column lattice inside the
projected color span. -/
theorem generator_lattice_le_projected {E : Type} {F : Set (E → ℤ)}
    (rows : Fin n → E) (columns : Fin n → E → ℤ) (inside : ∀ j, columns j ∈ F) :
    let π : (E → ℤ) →ₗ[ℤ] IntVector n :=
      { toFun := fun x i => x (rows i)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    (latticeMap (fun i j => columns j (rows i))).range ≤
      (Submodule.span ℤ F).map π := by
  rintro _ ⟨c, rfl⟩
  refine ⟨∑ j, c j • columns j, Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (inside j))), ?_⟩
  funext i
  simp only [latticeMap, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul,
    LinearMap.coe_mk, AddHom.coe_mk, mul_comm]

end BasisExchange.P2
