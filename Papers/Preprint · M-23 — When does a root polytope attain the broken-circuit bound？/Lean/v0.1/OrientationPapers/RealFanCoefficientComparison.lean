import OrientationPapers.RealStressChainMap

namespace Papers.RealStress

open Papers.RealRadon Papers.ShellingCohomology Papers.StressChase Papers.EhrhartCoefficients

variable {n d : ℕ}
local notation "Coord" => Fin d → ℝ

variable (C : Fin n → Coord) (T : RealTriangulation C) (Y : Submodule ℝ Coord → Prop)

noncomputable def realStressMap (A : RealStraightening C) (i j : ℕ) :
    stressSpace C T.face (spanBoundary C Y) i j →ₗ[ℝ]
      stressSpace C (realNBCFaces C) (spanBoundary C Y) i j :=
  (stressFaceEquiv C (realNBCFaces C) (spanBoundary C Y) i j).toLinearMap.comp
    ((realAnnExpansion C T Y i j A).comp
      (stressFaceEquiv C T.face (spanBoundary C Y) i j).symm.toLinearMap)

theorem realStressMap_injective (A : RealStraightening C) (ℓ : Coord →ₗ[ℝ] ℝ)
    (norm : ∀ e, ℓ (C e)=1) (i j : ℕ) :
    Function.Injective (realStressMap C T Y A i j) :=
  (stressFaceEquiv C (realNBCFaces C) (spanBoundary C Y) i j).injective.comp
    ((realAnnExpansion_injective C T Y i j A ℓ norm).comp
      (stressFaceEquiv C T.face (spanBoundary C Y) i j).symm.injective)

theorem realStressMap_comm (A : RealStraightening C) (ℓ : Coord →ₗ[ℝ] ℝ)
    (norm : ∀ e, ℓ (C e)=1) (i j : ℕ)
    (f : stressSpace C T.face (spanBoundary C Y) i (j+1)) :
    stressBoundary C (realNBCFaces C) (spanBoundary C Y) i j (realStressMap C T Y A i (j+1) f)=
      realStressMap C T Y A i j (stressBoundary C T.face (spanBoundary C Y) i j f) := by
  let E := stressFaceEquiv C (realNBCFaces C) (spanBoundary C Y) i j
  apply E.symm.injective
  have h := realAnnExpansion_commutes C T Y A ℓ norm i j
    ((stressFaceEquiv C T.face (spanBoundary C Y) i (j+1)).symm f)
  simpa [E,deleteAnnForms,realStressMap] using h

theorem spanBoundary_down (monotone : ∀ W U, W≤U → Y U → Y W) :
    DownClosed (spanBoundary C Y) := by
  intro F G sub h
  apply monotone _ _ _ h
  apply Submodule.span_mono
  rintro _ ⟨j,hj,rfl⟩
  exact ⟨j,sub hj,rfl⟩

/-- Comparison of the manuscript's relative coefficients. The hypotheses
are precisely the link-vanishing assertions of the Cohen–Macaulay step;
all stress maps and coefficient computations use the real columns. -/
theorem real_fan_coefficients_le (ℓ : Coord →ₗ[ℝ] ℝ) (norm : ∀ e, ℓ (C e)=1)
    (monotone : ∀ W U, W≤U → Y U → Y W)
    (fanLinks : LinksExactBelow (K := ℝ) T.face d)
    (fanBoundaryLinks : LinksExactBelow (K := ℝ) (boundaryWithin T.face (spanBoundary C Y)) (d-1))
    (nbcLinks : LinksExactBelow (K := ℝ) (realNBCFaces C) d)
    (nbcBoundaryLinks : LinksExactBelow (K := ℝ) (boundaryWithin (realNBCFaces C) (spanBoundary C Y)) (d-1))
    (i : ℕ) (small : i≤d) :
    coefficients d (actualFaceList T.face) (actualBoundaryFlag (spanBoundary C Y)) i≤
      coefficients d (actualFaceList (realNBCFaces C)) (actualBoundaryFlag (spanBoundary C Y)) i := by
  classical
  let Z := spanBoundary C Y
  have fanDown : DownClosed T.face := fun _ _ incl face => T.downward _ _ face incl
  have nbcDown := realNBCFaces_down C
  have zDown := spanBoundary_down C T Y monotone
  have fInd := fun F => T.independent F
  have nInd := realNBCFaces_independent C
  rw [actual_stress_kernel_coefficient C T.face Z fanDown zDown fanLinks fanBoundaryLinks fInd i small,
    actual_stress_kernel_coefficient C (realNBCFaces C) Z nbcDown zDown nbcLinks nbcBoundaryLinks nInd i small]
  letI (j : ℕ) := stressSpace_finite C T.face Z fInd i j
  letI (j : ℕ) := stressSpace_finite C (realNBCFaces C) Z nInd i j
  obtain ⟨A⟩ := realStraightening_exists C
  exact_mod_cast cycleRank_mono
    (fun j => stressSpace C T.face Z i j)
    (fun j => stressSpace C (realNBCFaces C) Z i j)
    (stressBoundary C T.face Z i) (stressBoundary C (realNBCFaces C) Z i)
    (fun j => realStressMap C T Y A i j)
    (fun j f => realStressMap_comm C T Y A ℓ norm i j f)
    (fun j => realStressMap_injective C T Y A ℓ norm i j) (d-i)

end Papers.RealStress
