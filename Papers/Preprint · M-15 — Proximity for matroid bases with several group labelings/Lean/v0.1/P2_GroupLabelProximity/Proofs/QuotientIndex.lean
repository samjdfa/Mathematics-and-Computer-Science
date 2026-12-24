import P2_GroupLabelProximity.Proofs.RationalSpan

namespace BasisExchange.P2

variable {V : Type} [AddCommGroup V]

private theorem quotient_mk_zero_iff (L : Submodule ℤ V) (x : V) :
    L.mkQ x = 0 ↔ x ∈ L := by
  first | exact Submodule.Quotient.mk_eq_zero | exact?

private theorem quotient_mk_surjective (L : Submodule ℤ V) : Function.Surjective L.mkQ := by
  first
  | exact Submodule.mkQ_surjective L
  | exact Submodule.Quotient.mk_surjective _
  | exact?

/-- The projected generator lattice lies inside the projected color
lattice, so its quotient maps onto the color quotient. -/
noncomputable def quotientOfInclusion {L₀ L : Submodule ℤ V} (le : L₀ ≤ L) :
    (V ⧸ L₀) →ₗ[ℤ] (V ⧸ L) :=
  L₀.liftQ L.mkQ (fun x hx => (quotient_mk_zero_iff L x).mpr (le hx))

theorem quotientOfInclusion_mk {L₀ L : Submodule ℤ V} (le : L₀ ≤ L) (x : V) :
    quotientOfInclusion le (L₀.mkQ x) = L.mkQ x := by
  first
  | exact rfl
  | simp [quotientOfInclusion]

theorem quotientOfInclusion_surjective {L₀ L : Submodule ℤ V} (le : L₀ ≤ L) :
    Function.Surjective (quotientOfInclusion le) := by
  intro y
  obtain ⟨x, hx⟩ := quotient_mk_surjective L y
  exact ⟨L₀.mkQ x, (quotientOfInclusion_mk le x).trans hx⟩

/-- The inequality on indices used in the in-span determinant case. -/
theorem index_of_larger_lattice_le {L₀ L : Submodule ℤ V}
    [Fintype (V ⧸ L₀)] (le : L₀ ≤ L) :
    ∃ finite : Fintype (V ⧸ L), @Fintype.card (V ⧸ L) finite ≤ Fintype.card (V ⧸ L₀) := by
  classical
  let finite : Fintype (V ⧸ L) :=
    Fintype.ofSurjective (quotientOfInclusion le) (quotientOfInclusion_surjective le)
  letI := finite
  exact ⟨finite, Fintype.card_le_of_surjective _ (quotientOfInclusion_surjective le)⟩

/-- The finite color quotient in the second determinant case. The input
index of the smaller lattice is the absolute determinant of the chosen
square minor. -/
theorem finite_projected_quotient {E : Type} {L : Submodule ℤ (E → ℤ)} {v : E → ℤ}
    (π : (E → ℤ) →ₗ[ℤ] V) (L₀ : Submodule ℤ V) [Fintype (V ⧸ L₀)]
    (le : L₀ ≤ L.map π) (outside : π v ∉ L.map π) (D : ℕ)
    (index : Fintype.card (V ⧸ L₀) ≤ D) :
    ∃ finite : Fintype (V ⧸ L.map π), @Fintype.card (V ⧸ L.map π) finite ≤ D ∧
      ∃ φ : (E → ℤ) →+ (V ⧸ L.map π), (∀ x ∈ L, φ x = 0) ∧ φ v ≠ 0 := by
  obtain ⟨finite, bound⟩ := index_of_larger_lattice_le le
  let φ := ((L.map π).mkQ.comp π).toAddMonoidHom
  refine ⟨finite, bound.trans index, φ, ?_, ?_⟩
  · intro x hx
    exact (quotient_mk_zero_iff (L.map π) (π x)).mpr ⟨x, hx, rfl⟩
  · exact fun h => outside ((quotient_mk_zero_iff (L.map π) (π v)).mp h)

end BasisExchange.P2
