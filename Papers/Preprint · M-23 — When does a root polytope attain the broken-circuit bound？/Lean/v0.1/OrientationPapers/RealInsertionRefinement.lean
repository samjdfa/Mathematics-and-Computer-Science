import OrientationPapers.RealExteriorInsertion

namespace Papers.RealRadon

open scoped BigOperators

variable {E V : Type} [Fintype E] [DecidableEq E]
  [AddCommGroup V] [Module ℝ V] {C : E → V}

private theorem exterior_keeps_face {L : Finset E} (T : RealTriangulation C L)
    (p : E) (fresh : p∉L) (walls : List (Module.Dual ℝ V))
    (describes : ∀ q, (∀ f∈walls, 0≤f q) ↔ InCone C L q)
    (F : Finset E) (hF : T.face F) :
    (realExteriorSection T p fresh walls describes).face F :=
  ⟨F,hF,Finset.erase_subset _ _,fun h => (fresh (T.inside F hF h)).elim⟩

private theorem exterior_contains_apex {L : Finset E} (T : RealTriangulation C L)
    (p : E) (fresh : p∉L) (walls : List (Module.Dual ℝ V))
    (describes : ∀ q, (∀ f∈walls, 0≤f q) ↔ InCone C L q)
    (outside : ¬InCone C L (C p)) :
    (realExteriorSection T p fresh walls describes).face {p} := by
  have zero : InCone C L (0 : V) := by
    refine ⟨0,⟨fun j h => ?_,fun _ => le_rfl⟩,map_zero _⟩
    simp at h
  obtain ⟨F,hF,_⟩ := T.covers _ zero
  have empty := T.downward ∅ F hF (Finset.empty_subset _)
  have visible : ∃ f∈walls, f (C p)<0 := by
    by_contra! no
    exact outside ((describes _).mp no)
  obtain ⟨f,wb,fp⟩ := visible
  exact ⟨∅,empty,by simp,fun _ => ⟨f,wb,fp,by simp⟩⟩

private theorem stellar_use {L : Finset E} (T : RealTriangulation C L) (p : E) (fresh : p∉L)
    (w : E → ℝ) (wL : NonnegativeOn L w) (nonempty : (weightSupport w).Nonempty)
    (eq : combination C w=C p) (A : Finset E) (hA : T.face A) (ws : weightSupport w⊆A)
    (ℓ : V →ₗ[ℝ] ℝ) (norm : ∀ j, ℓ (C j)=1) (distinct : Function.Injective C) (all : ContainsAll T) :
    ContainsAll (realStellarSection T p fresh w wL nonempty eq) := by
  intro j hj
  have absentP : p∉weightSupport w := fun h => fresh (wL.1 h)
  rcases Finset.mem_insert.mp hj with rfl | hj
  · obtain ⟨i,hi⟩ := nonempty
    refine ⟨A,hA,by simp,fun _ => ws,i,hi,?_⟩
    intro member
    exact absentP ((Finset.mem_singleton.mp member) ▸ hi)
  · have missing : ∃ e∈weightSupport w, e∉({j} : Finset E) := by
      by_contra! only
      have weight : w=w j • vertexWeight j := by
        funext i
        by_cases ij : i=j
        · simp [ij,vertexWeight,Pi.smul_apply]
        · have z : w i=0 := by
            by_contra h
            exact ij (Finset.mem_singleton.mp (only i ((mem_weightSupport _ _).mpr h)))
          simp [z,ij,vertexWeight,Pi.smul_apply]
      have proj : w j=1 := by
        have h := congrArg ℓ eq
        rw [weight,map_smul,vertexWeight_value,map_smul,smul_eq_mul,norm,norm,mul_one] at h
        exact h
      have same : C j=C p := by
        rw [weight,map_smul,vertexWeight_value,proj,one_smul] at eq
        exact eq
      exact fresh (distinct same ▸ hj)
    obtain ⟨e,he,sub⟩ := missing
    refine ⟨{j},all j hj,Finset.erase_subset _ _,?_ ,e,he,sub⟩
    intro h
    exact (fresh ((Finset.mem_singleton.mp h).symm ▸ hj)).elim

/-- Both insertion branches extend the vertex set by exactly the
new point, and preserve the old simplex cones as unions of faces. -/
theorem real_section_insert {d : ℕ} {C : E → Fin d → ℝ} {L : Finset E}
    (T : RealTriangulation C L) (p : E) (fresh : p∉L) (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (norm : ∀ i, ℓ (C i)=1) (distinct : Function.Injective C) (all : ContainsAll T) :
    ∃ U : RealTriangulation C (insert p L), ContainsAll U ∧ ∀ S, T.face S → CoversCone U S := by
  classical
  by_cases interior : InCone C L (C p)
  · obtain ⟨S,hS,w,wn,eq⟩ := T.covers _ interior
    have wL : NonnegativeOn L w := ⟨wn.1.trans (T.inside S hS),wn.2⟩
    have nonempty : (weightSupport w).Nonempty := by
      by_contra none
      have zero : w=0 := by
        funext j
        by_contra h
        exact none ⟨j,(mem_weightSupport _ _).mpr h⟩
      rw [zero,map_zero] at eq
      have h := congrArg ℓ eq
      rw [map_zero,norm] at h
      norm_num at h
    exact ⟨realStellarSection T p fresh w wL nonempty eq,
      stellar_use T p fresh w wL nonempty eq S hS wn.1 ℓ norm distinct all,
      realStellar_covers_old T p fresh w wL nonempty eq⟩
  · obtain ⟨walls,describes⟩ := real_subcone_walls C L
    let U := realExteriorSection T p fresh walls describes
    have keep := exterior_keeps_face T p fresh walls describes
    refine ⟨U,?_ ,fun F hF q hq => ⟨F,keep F hF,hq,fun _ h => h⟩⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact exterior_contains_apex T p fresh walls describes interior
    · exact keep _ (all j hj)

private def realSimplexSection (B : Finset E) (ind : FaceIndependent C B) : RealTriangulation C B where
  face := fun F => F⊆B
  inside := fun _ h => h
  independent := fun _ h w ws hz => ind w (ws.trans h) hz
  downward := fun _ _ inside smaller => smaller.trans inside
  intersection := fun _ _ hF hG a b ap bp eq => independent_equal ind (ap.1.trans hF) (bp.1.trans hG) eq
  covers := fun q hq => ⟨B,fun _ h => h,hq⟩

/-- Starting at a prescribed independent simplex, insert the
remaining points without ever losing its union-of-faces property. -/
theorem real_section_refining_simplex {d : ℕ} (C : E → Fin d → ℝ)
    (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (norm : ∀ i, ℓ (C i)=1) (distinct : Function.Injective C)
    (B : Finset E) (ind : FaceIndependent C B) :
    ∃ U : RealTriangulation C, FullUse U ∧ CoversCone U B := by
  classical
  have extend (R : Finset E) (disjoint : Disjoint R B) :
      ∃ T : RealTriangulation C (R∪B), ContainsAll T ∧ CoversCone T B := by
    induction R using Finset.induction_on with
    | empty =>
      rw [Finset.empty_union]
      exact ⟨realSimplexSection B ind,fun _ hj => Finset.singleton_subset_iff.mpr hj,
        fun q h => ⟨B,fun _ h => h,h,fun _ h => h⟩⟩
    | @insert p R fresh ih =>
      have pB : p∉B := fun h => (Finset.disjoint_left.mp disjoint) (Finset.mem_insert_self _ _) h
      have dR : Disjoint R B := Finset.disjoint_left.mpr
        (fun j hr hb => (Finset.disjoint_left.mp disjoint) (Finset.mem_insert_of_mem hr) hb)
      obtain ⟨T,all,cover⟩ := ih dR
      have no : p∉R∪B := fun h => (Finset.mem_union.mp h).elim fresh pB
      obtain ⟨U,new,preserve⟩ := real_section_insert T p no ℓ norm distinct all
      rw [Finset.insert_union]
      exact ⟨U,new,cover.trans preserve⟩
  obtain ⟨T,all,cover⟩ := extend (Finset.univ\B) (by simp)
  have ground : (Finset.univ\B)∪B=Finset.univ :=
    Finset.sdiff_union_of_subset (Finset.subset_univ _)
  rw [ground] at T all cover
  exact ⟨T,fun j => all j (Finset.mem_univ j),cover⟩

/-- Condition 5 implies condition 4 for a normalized real section
with distinct points. The finite wall construction and both
insertion cases are used on the given real coordinates. -/
theorem real_unique_section_radon {d : ℕ} (C : E → Fin d → ℝ) (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (norm : ∀ i, ℓ (C i)=1) (distinct : Function.Injective C)
    (T : RealTriangulation C) (unique : ∀ U : RealTriangulation C, FullUse U → ∀ F, U.face F ↔ T.face F) :
    CircuitPointsPresent C := by
  apply real_refinement_radon ℓ norm T
  intro S ind q hq
  obtain ⟨U,all,cover⟩ := real_section_refining_simplex C ℓ norm distinct S ind
  obtain ⟨F,hF,qF,inc⟩ := cover q hq
  exact ⟨F,(unique U all F).mp hF,qF,inc⟩

end Papers.RealRadon
