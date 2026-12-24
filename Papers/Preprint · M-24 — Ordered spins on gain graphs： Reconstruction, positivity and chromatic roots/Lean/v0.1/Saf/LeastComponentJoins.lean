import Saf.TrivialSpinComparison

open scoped BigOperators

namespace Saf

variable {V E G : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
  [Fintype E] [LinearOrder E] [Group G]

def sameComponentPair (D : GainDigraph V E G) (J : Finset E) (e f : E) : Prop :=
  let q := componentVertex D J
  (q (D.tail e)=q (D.tail f) ∧ q (D.head e)=q (D.head f)) ∨
    (q (D.tail e)=q (D.head f) ∧ q (D.head e)=q (D.tail f))

theorem sameComponentPair_symm (D : GainDigraph V E G) (J : Finset E) :
    Symmetric (sameComponentPair D J) := by
  rintro e f (h|h)
  · exact Or.inl ⟨h.1.symm,h.2.symm⟩
  · exact Or.inr ⟨h.2.symm,h.1.symm⟩

theorem sameComponentPair_trans (D : GainDigraph V E G) (J : Finset E) :
    Transitive (sameComponentPair D J) := by
  rintro e f g (h|h) (h'|h')
  · exact Or.inl ⟨h.1.trans h'.1,h.2.trans h'.2⟩
  · exact Or.inr ⟨h.1.trans h'.1,h.2.trans h'.2⟩
  · exact Or.inr ⟨h.1.trans h'.2,h.2.trans h'.1⟩
  · exact Or.inl ⟨h.1.trans h'.2,h.2.trans h'.1⟩

def LeastJoin (D : GainDigraph V E G) (J : Finset E) (e : E) : Prop :=
  componentVertex D J (D.tail e)≠componentVertex D J (D.head e) ∧
    ∀ f, sameComponentPair D J f e → e≤f

noncomputable def leastJoins (D : GainDigraph V E G) (J : Finset E) : Finset E := by
  classical
  exact Finset.univ.filter (LeastJoin D J)

theorem leastJoin_forest (D : GainDigraph V E G) (J : Finset E) (hF : SpanningForest D J)
    (e : E) (he : LeastJoin D J e) :
    e∉J ∧ SpanningForest D (insert e J) := by
  exact ⟨fun h => he.1 (component_edge_same D J e h),
    forest_insert_bridge D J hF e (fun h => he.1 (Quotient.sound h))⟩

theorem leastJoin_no_new_activity (D : GainDigraph V E G) (J : Finset E)
    (f : E) (hf : LeastJoin D J f) :
    externalActivity D (insert f J)=externalActivity D J := by
  classical
  apply Finset.Subset.antisymm _ (externalActivity_mono D (Finset.subset_insert _ _))
  intro e he
  have heA := (externalActivity_mem D _ e).mp he
  apply (externalActivity_mem D _ e).mpr
  by_cases h : f≤e
  · have hEq : Greater (insert f J) e=Greater J e := by
      ext j
      simp only [Greater,Finset.mem_filter,Finset.mem_insert]
      constructor
      · rintro ⟨rfl|hj,hlt⟩
        · exact (not_lt_of_ge h hlt).elim
        · exact ⟨hj,hlt⟩
      · exact fun ⟨hj,hlt⟩ => ⟨Or.inr hj,hlt⟩
    exact hEq ▸ heA
  · have hlt : e<f := lt_of_not_ge h
    have hEq : Greater (insert f J) e=insert f (Greater J e) := by
      ext j
      simp only [Greater,Finset.mem_filter,Finset.mem_insert]
      exact ⟨fun ⟨hj,hj'⟩ => hj.imp id (fun h => ⟨h,hj'⟩),
        fun h => h.elim (fun h => ⟨Or.inl h,h.symm ▸ hlt⟩) (fun ⟨h,h'⟩ => ⟨Or.inr h,h'⟩)⟩
    have hSub : (↑(Greater J e) : Set E)⊆↑J := fun j hj => (Finset.mem_filter.mp hj).1
    have hBridge : ¬ (componentSetoid D (↑(Greater J e))).r (D.tail f) (D.head f) :=
      fun h => hf.1 (Quotient.sound (component_mono D hSub h))
    have h := (join_bridge_component_iff D (Greater J e) f hBridge _ _).mp (hEq ▸ heA)
    rcases h with h|⟨h₀,h₁⟩|⟨h₀,h₁⟩
    · exact h
    · exact (not_lt_of_ge (hf.2 e (Or.inl ⟨Quotient.sound (component_mono D hSub h₀),
          (Quotient.sound (component_mono D hSub h₁)).symm⟩)) hlt).elim
    · exact (not_lt_of_ge (hf.2 e (Or.inr ⟨Quotient.sound (component_mono D hSub h₀),
          (Quotient.sound (component_mono D hSub h₁)).symm⟩)) hlt).elim

theorem leastJoin_core_unchanged (D : GainDigraph V E G) (J : Finset E)
    (hF : SpanningForest D J) (f : E) (hf : LeastJoin D J f) :
    activityCore D (insert f J)=activityCore D J := by
  unfold activityCore
  rw [leastJoin_no_new_activity D J f hf]
  refine Finset.biUnion_congr rfl (fun e he => ?_)
  exact (activePath_stable D (leastJoin_forest D J hF f hf).2 (Finset.subset_insert _ _)
    e ((externalActivity_mem D J e).mp he)).symm

theorem leastJoins_many (D : GainDigraph V E G) (hD : Connected D) (J : Finset E) :
    componentsCard D J≤(leastJoins D J).card+1 := by
  classical
  let H := contractEdges D J
  let S := leastJoins D J
  let q := componentVertex D J
  let R := componentSetoid H (↑S)
  have hAny (e : E) : R.r (q (D.tail e)) (q (D.head e)) := by
    by_cases he : q (D.tail e)=q (D.head e)
    · rw [he]
      exact R.iseqv.refl _
    · let P := (Finset.univ : Finset E).filter (fun f => sameComponentPair D J f e)
      have hP : P.Nonempty := ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ⟨rfl,rfl⟩⟩⟩
      let f := P.min' hP
      have hfe := (Finset.mem_filter.mp (Finset.min'_mem P hP)).2
      have hf : LeastJoin D J f := by
        refine ⟨?_,fun g hg => Finset.min'_le _ _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,sameComponentPair_trans D J hg hfe⟩)⟩
        intro h
        rcases hfe with hfe|hfe
        · exact he (hfe.1.symm.trans (h.trans hfe.2))
        · exact he (hfe.2.symm.trans (h.symm.trans hfe.1))
      have hConn : R.r (q (D.tail f)) (q (D.head f)) :=
        Relation.EqvGen.rel _ _ ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩,rfl,rfl⟩
      rcases hfe with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact h₁ ▸ h₂ ▸ hConn
      · exact h₂ ▸ h₁ ▸ R.iseqv.symm hConn
  have hAll (x y : V) : R.r (q x) (q y) := by
    have h := hD x y
    change Relation.EqvGen (selectedEdge D Set.univ) x y at h
    induction h with
    | rel x y h =>
      obtain ⟨e,_,rfl,rfl⟩ := h
      exact hAny e
    | refl => exact R.iseqv.refl _
    | symm _ _ _ ih => exact R.iseqv.symm ih
    | trans _ _ _ _ _ ih ih' => exact R.iseqv.trans ih ih'
  have hOne : componentsCard H S=1 := by
    let e : Components H (↑S) ≃ Unit :=
      ⟨fun _ => (),fun _ => Quotient.mk _ (q (Classical.choice ‹Nonempty V›)),fun c => ?_,fun _ => rfl⟩
    · exact (Fintype.card_congr e).trans (by simp)
    · refine Quotient.inductionOn c (fun c => ?_)
      exact Quotient.inductionOn c (fun v => Quotient.sound (hAll _ _))
  have hRank := component_rank_bound H S
  rw [hOne] at hRank
  exact hRank

end Saf
