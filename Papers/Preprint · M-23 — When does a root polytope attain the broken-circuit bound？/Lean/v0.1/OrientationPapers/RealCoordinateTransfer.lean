import OrientationPapers.RealInsertionRefinement

namespace Papers.RealRadon

open scoped BigOperators

variable {E V W : Type} [Fintype E] [DecidableEq E]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

theorem combination_linearEquiv (e : V ≃ₗ[ℝ] W) (C : E → V) (x : E → ℝ) :
    combination (e ∘ C) x=e (combination C x) := by
  change (∑ j, x j • (e (C j)))=e (∑ j,x j • C j)
  rw [map_sum]
  simp

theorem independence_linearEquiv (e : V ≃ₗ[ℝ] W) (C : E → V) (S : Finset E) :
    FaceIndependent (e ∘ C) S ↔ FaceIndependent C S := by
  unfold FaceIndependent
  constructor
  · intro h w sup z
    exact h w sup (by rw [combination_linearEquiv,z,map_zero])
  · intro h w sup z
    apply h w sup
    apply e.injective
    simpa [combination_linearEquiv] using z

theorem cone_linearEquiv (e : V ≃ₗ[ℝ] W) (C : E → V) (S : Finset E) (q : V) :
    InCone (e ∘ C) S (e q) ↔ InCone C S q := by
  constructor
  · rintro ⟨x,hx,eq⟩
    exact ⟨x,hx,e.injective (by simpa [combination_linearEquiv] using eq)⟩
  · rintro ⟨x,hx,eq⟩
    exact ⟨x,hx,by rw [combination_linearEquiv,eq]⟩

theorem convexSection_linearEquiv (e : V ≃ₗ[ℝ] W) (C : E → V) (S : Finset E) (q : V) :
    InConvexSection (e ∘ C) S (e q) ↔ InConvexSection C S q := by
  constructor
  · rintro ⟨x,hx,total,eq⟩
    exact ⟨x,hx,total,e.injective (by simpa [combination_linearEquiv] using eq)⟩
  · rintro ⟨x,hx,total,eq⟩
    exact ⟨x,hx,total,by rw [combination_linearEquiv,eq]⟩

theorem circuitPoints_linearEquiv (e : V ≃ₗ[ℝ] W) (C : E → V) :
    CircuitPointsPresent (e ∘ C) ↔ CircuitPointsPresent C := by
  have circuit (S : Finset E) : RealCircuit (e ∘ C) S ↔ RealCircuit C S := by
    simp [RealCircuit,independence_linearEquiv]
  have dep (S : Finset E) (w : E → ℝ) : RayRelation (e ∘ C) S w ↔ RayRelation C S w := by
    unfold RayRelation
    have z : combination (e ∘ C) w=0 ↔ combination C w=0 := by
      rw [combination_linearEquiv,← map_zero e]
      exact e.injective.eq_iff
    rw [z]
  constructor
  · intro h S w circ rel
    obtain ⟨p,hp,hn⟩ := h S w ((circuit S).mpr circ) ((dep S w).mpr rel)
    exact ⟨p,(convexSection_linearEquiv e C _ _).mp hp,(convexSection_linearEquiv e C _ _).mp hn⟩
  · intro h S w circ rel
    obtain ⟨p,hp,hn⟩ := h S w ((circuit S).mp circ) ((dep S w).mp rel)
    exact ⟨p,(convexSection_linearEquiv e C _ _).mpr hp,(convexSection_linearEquiv e C _ _).mpr hn⟩

def transportTriangulation (e : V ≃ₗ[ℝ] W) {C : E → V} {L : Finset E}
    (T : RealTriangulation C L) : RealTriangulation (e ∘ C) L where
  face := T.face
  inside := T.inside
  independent := fun F hf => (independence_linearEquiv e C F).mpr (T.independent F hf)
  downward := T.downward
  intersection := by
    intro F G hF hG a b ap bp eq
    apply T.intersection F G hF hG a b ap bp
    apply e.injective
    simpa [combination_linearEquiv] using eq
  covers := by
    intro y yh
    have eq : e (e.symm y)=y := e.apply_symm_apply y
    rw [← eq] at yh
    obtain ⟨F,hF,yF⟩ := T.covers (e.symm y) ((cone_linearEquiv e C L _).mp yh)
    refine ⟨F,hF,?_⟩
    rw [← eq]
    exact (cone_linearEquiv e C F _).mpr yF

/-- Transport through a real linear coordinate chart preserves
all section face families and all circuit Radon points. -/
theorem real_unique_radon_in_coordinates {d : ℕ} (C : E → V) (coord : V ≃ₗ[ℝ] (Fin d → ℝ))
    (ℓ : V →ₗ[ℝ] ℝ) (norm : ∀ j, ℓ (C j)=1) (distinct : Function.Injective C)
    (T : RealTriangulation C)
    (unique : ∀ U : RealTriangulation C, FullUse U → ∀ F, U.face F ↔ T.face F) :
    CircuitPointsPresent C := by
  let D := coord ∘ C
  let λ := ℓ.comp coord.symm.toLinearMap
  let U := transportTriangulation coord T
  apply (circuitPoints_linearEquiv coord C).mp
  have normalized (j : E) : λ (D j)=1 := by simpa [λ,D,Function.comp_def] using norm j
  have noParallel : Function.Injective D := coord.injective.comp distinct
  apply real_unique_section_radon D λ normalized noParallel U
  intro S all F
  let lifted := transportTriangulation coord.symm S
  have cols : coord.symm ∘ D=C := by funext j; simp [D,Function.comp_def]
  have back : ∃ V : RealTriangulation C, FullUse V ∧ V.face=S.face := by
    unfold D at lifted
    have eq : coord.symm ∘ (coord ∘ C)=C := cols
    exists eq ▸ lifted
    cases eq
    exact ⟨all,rfl⟩
  obtain ⟨T',tAll,faces⟩ := back
  change S.face F ↔ T.face F
  rw [← congrFun faces F]
  exact unique T' tAll F

theorem real_finiteDimensional_radon_iff_unique [FiniteDimensional ℝ V] (C : E → V)
    (ℓ : V →ₗ[ℝ] ℝ) (norm : ∀ j, ℓ (C j)=1) (distinct : Function.Injective C)
    (T : RealTriangulation C) (all : FullUse T) :
    CircuitPointsPresent C ↔ (∀ U : RealTriangulation C, FullUse U → ∀ F, U.face F ↔ T.face F) := by
  constructor
  · intro present U full
    exact real_full_use_triangulation_unique present U T full all
  · intro unique
    let B := FiniteDimensional.finBasis ℝ V
    exact real_unique_radon_in_coordinates C B.equivFun ℓ norm distinct T unique

end Papers.RealRadon
