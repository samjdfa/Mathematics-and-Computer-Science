import Saf.ForestConnectors

namespace Saf

variable {V E G : Type*} [Group G] [LinearOrder E] [Fintype E]

noncomputable def externalActivity (D : GainDigraph V E G) (J : Finset E) : Finset E := by
  classical
  exact Finset.univ.filter (activeEdge D J)

@[simp] theorem externalActivity_mem (D : GainDigraph V E G) (J : Finset E) (e : E) :
    e∈externalActivity D J ↔ activeEdge D J e := by
  classical
  simp [externalActivity]

theorem activeEdge_mono (D : GainDigraph V E G) {S T : Finset E} (hST : S⊆T)
    (e : E) (h : activeEdge D S e) : activeEdge D T e :=
  component_mono D (fun j hj => Finset.mem_filter.mpr
    ⟨hST (Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩) h

theorem externalActivity_mono (D : GainDigraph V E G) {S T : Finset E} (hST : S⊆T) :
    externalActivity D S⊆externalActivity D T := fun e he =>
  (externalActivity_mem D T e).mpr (activeEdge_mono D hST e ((externalActivity_mem D S e).mp he))

noncomputable def activePath (D : GainDigraph V E G) (J : Finset E) (e : E) : Finset E :=
  forestConnector D (Greater J e) (D.tail e) (D.head e)

noncomputable def activityCore (D : GainDigraph V E G) (J : Finset E) : Finset E :=
  (externalActivity D J).biUnion (activePath D J)

theorem activePath_subset (D : GainDigraph V E G) (J : Finset E) (e : E) :
    activePath D J e⊆Greater J e := forestConnector_subset D _ _ _

theorem activityCore_subset (D : GainDigraph V E G) (J : Finset E) :
    activityCore D J⊆J := by
  intro j hj
  obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp hj
  exact (Finset.mem_filter.mp (activePath_subset D J e he)).1

theorem core_contains_activePath (D : GainDigraph V E G) (J : Finset E) (e : E)
    (h : activeEdge D J e) : activePath D J e⊆Greater (activityCore D J) e := by
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨e,(externalActivity_mem D J e).mpr h,hj⟩,
    (Finset.mem_filter.mp (activePath_subset D J e hj)).2⟩

theorem activityCore_same_activity (D : GainDigraph V E G) (J : Finset E)
    (hJ : SpanningForest D J) : externalActivity D (activityCore D J)=externalActivity D J := by
  refine Finset.Subset.antisymm (externalActivity_mono D (activityCore_subset D J)) ?_
  intro e he
  have hA := (externalActivity_mem D J e).mp he
  have hF := hJ.mono (Finset.filter_subset (fun j => e<j) J)
  have hConn := (forestConnector_minimal D (Greater J e) hF (D.tail e) (D.head e) hA).1
  exact (externalActivity_mem D _ e).mpr (component_mono D (core_contains_activePath D J e hA) hConn)

theorem activePath_stable (D : GainDigraph V E G) {S T : Finset E}
    (hT : SpanningForest D T) (hST : S⊆T) (e : E) (he : activeEdge D S e) :
    activePath D S e=activePath D T e :=
  forestConnector_stable D (hT.mono (Finset.filter_subset _ _))
    (fun j hj => Finset.mem_filter.mpr ⟨hST (Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩)
    (D.tail e) (D.head e) he

theorem activityCore_idempotent (D : GainDigraph V E G) (J : Finset E) (hJ : SpanningForest D J) :
    activityCore D (activityCore D J)=activityCore D J := by
  unfold activityCore at *
  rw [show externalActivity D ((externalActivity D J).biUnion (activePath D J))=externalActivity D J
    from activityCore_same_activity D J hJ]
  apply Finset.biUnion_congr rfl
  intro e he
  exact activePath_stable D hJ (activityCore_subset D J) e
    ((externalActivity_mem D _ e).mp ((activityCore_same_activity D J hJ).symm ▸ he))

def allowedCoreForest (D : GainDigraph V E G) (B T : Finset E) : Prop :=
  SpanningForest D T ∧ externalActivity D T⊆externalActivity D B

/-- The fibers of the active-path core are exactly the
superfaces of the core in its restricted forest complex. -/
theorem activityCore_fiber (D : GainDigraph V E G) (B T : Finset E) (hT : SpanningForest D T)
    (hB : activityCore D B=B) :
    activityCore D T=B ↔ B⊆T ∧ allowedCoreForest D B T := by
  constructor
  · intro h
    exact ⟨h ▸ activityCore_subset D T,hT, (h ▸ (activityCore_same_activity D T hT)).ge⟩
  · rintro ⟨hBT,_,hAct⟩
    have hSame := Finset.Subset.antisymm hAct (externalActivity_mono D hBT)
    calc
      activityCore D T=(externalActivity D B).biUnion (activePath D T) := by rw [activityCore,hSame]
      _=activityCore D B := by
        unfold activityCore
        exact Finset.biUnion_congr rfl (fun e he =>
          (activePath_stable D hT hBT e ((externalActivity_mem D B e).mp he)).symm)
      _=B := hB

end Saf
