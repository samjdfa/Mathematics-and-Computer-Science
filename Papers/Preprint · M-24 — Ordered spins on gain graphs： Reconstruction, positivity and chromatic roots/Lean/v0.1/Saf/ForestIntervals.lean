import Saf.ForestTreeExchange

open scoped BigOperators

namespace Saf

variable {V E G : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
  [Fintype E] [LinearOrder E] [Group G]

def edgePriority (e : E) : ℕ :=
  ((Finset.univ : Finset E).filter (fun f => e<f)).card

theorem edgePriority_strict {e f : E} (h : e<f) : edgePriority f<edgePriority e := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.trans (Finset.mem_filter.mp hj).2⟩,?_⟩
  intro he
  have hm : f∈(Finset.univ : Finset E).filter (fun j => e<j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  rw [← he] at hm
  exact lt_irrefl _ (Finset.mem_filter.mp hm).2

def treeScore (R : Finset E) : ℕ := ∑ e∈R, edgePriority e

noncomputable def internalActivity (D : GainDigraph V E G) (R : Finset E) : Finset E := by
  classical
  exact R.filter (fun f => ∀ e, ¬ (componentSetoid D (↑(R.erase f))).r (D.tail e) (D.head e) → f≤e)

private theorem higher_score_exchange (R : Finset E) {e f : E} (hf : f∈R) (hMiss : e∉R.erase f)
    (h : e<f) : treeScore R<treeScore (insert e (R.erase f)) := by
  have hp := edgePriority_strict h
  unfold treeScore
  rw [Finset.sum_insert hMiss,← Finset.sum_erase_add _ _ hf]
  omega

noncomputable def firstExtendingTree (D : GainDigraph V E G) (hD : Connected D)
    (T : Finset E) (hT : SpanningForest D T) : Finset E := by
  classical
  let C := (Finset.univ : Finset E).powerset.filter (fun R => T⊆R ∧ SpanningTree D R)
  have hC : C.Nonempty := by
    obtain ⟨R,hSub,hR⟩ := forest_extends_to_tree D hD T hT
    exact ⟨R,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hSub,hR⟩⟩
  exact (Finset.exists_max_image C treeScore hC).choose

theorem firstExtendingTree_spec (D : GainDigraph V E G) (hD : Connected D)
    (T : Finset E) (hT : SpanningForest D T) :
    let R := firstExtendingTree D hD T hT
    T⊆R ∧ SpanningTree D R ∧ ∀ S, T⊆S → SpanningTree D S → treeScore S≤treeScore R := by
  classical
  let C := (Finset.univ : Finset E).powerset.filter (fun R => T⊆R ∧ SpanningTree D R)
  have hC : C.Nonempty := by
    obtain ⟨R,hSub,hR⟩ := forest_extends_to_tree D hD T hT
    exact ⟨R,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hSub,hR⟩⟩
  have h := (Finset.exists_max_image C treeScore hC).choose_spec
  refine ⟨(Finset.mem_filter.mp h.1).2.1,(Finset.mem_filter.mp h.1).2.2,?_⟩
  exact fun S hS hF => h.2 S (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hS,hF⟩)

private theorem missing_edges_internal (D : GainDigraph V E G) (T R : Finset E)
    (hR : SpanningTree D R)
    (hMax : ∀ S, T⊆S → SpanningTree D S → treeScore S≤treeScore R) (hTR : T⊆R) :
    R \ T⊆internalActivity D R := by
  intro f hf
  obtain ⟨hfr,hft⟩ := Finset.mem_sdiff.mp hf
  refine Finset.mem_filter.mpr ⟨hfr,?_⟩
  intro e hCut
  by_contra hn
  have hlt : e<f := lt_of_not_ge hn
  have hTree := tree_exchange_across_cut D R hR f e hfr hCut
  have hSub : T⊆insert e (R.erase f) := by
    intro j hj
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun he => hft (he ▸ hj),hTR hj⟩)
  have he : e∉R.erase f := fun hi => hCut (Relation.EqvGen.rel _ _ ⟨e,hi,rfl,rfl⟩)
  exact (not_lt_of_ge (hMax _ hSub hTree)) (higher_score_exchange R hfr he hlt)

/-- The all-forest activity interval of a spanning tree is
exactly the set of its faces for which it is the first extension.
Distinct priorities suffice because simultaneous tree exchange
improves any competing maximizer. -/
theorem firstExtendingTree_iff (D : GainDigraph V E G) (hD : Connected D)
    (T R : Finset E) (hT : SpanningForest D T) (hR : SpanningTree D R) :
    firstExtendingTree D hD T hT=R ↔ T⊆R ∧ R \ T⊆internalActivity D R := by
  classical
  obtain ⟨hTM,hM,hMax⟩ := firstExtendingTree_spec D hD T hT
  let M := firstExtendingTree D hD T hT
  constructor
  · intro h
    exact ⟨h ▸ hTM,missing_edges_internal D T R hR (h ▸ hMax) (h ▸ hTM)⟩
  · rintro ⟨hTR,hInternal⟩
    by_contra hNe
    have hNotSub : ¬ M⊆R := fun h =>
      hNe (Finset.eq_of_subset_of_card_le h (by
        have hm := spanningTree_card D M hM
        have hr := spanningTree_card D R hR
        omega))
    obtain ⟨e,heM,heR⟩ : ∃ e∈M, e∉R := by
      by_contra hn
      push_neg at hn
      exact hNotSub hn
    obtain ⟨f,hfR,hfM,hCutR,hCutM⟩ := tree_exchange_partner D R M hR hM e heM heR
    have hf : f∈internalActivity D R :=
      hInternal (Finset.mem_sdiff.mpr ⟨hfR,fun h => hfM (hTM h)⟩)
    have hlt : f<e := lt_of_le_of_ne ((Finset.mem_filter.mp hf).2 e hCutR)
      (fun h => heR (h ▸ hfR))
    have hNew := tree_exchange_across_cut D M hM e f heM hCutM
    have hSub : T⊆insert f (M.erase e) := by
      intro j hj
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun h => heR (h ▸ hTR hj),hTM hj⟩)
    exact (not_lt_of_ge (hMax _ hSub hNew))
      (higher_score_exchange M heM (fun h => hfM ((Finset.mem_erase.mp h).2)) hlt)

theorem activityCore_avoids_internal (D : GainDigraph V E G) (R : Finset E)
    (hR : SpanningForest D R) : Disjoint (activityCore D R) (internalActivity D R) := by
  classical
  apply Finset.disjoint_left.mpr
  intro f hf hI
  obtain ⟨e,he,hPath⟩ := Finset.mem_biUnion.mp hf
  obtain ⟨hfG,hNeed⟩ := Finset.mem_filter.mp hPath
  have heF := activeEdge_mono D (show R⊆R from le_rfl) e ((externalActivity_mem D R e).mp he)
  have hCut : ¬ (componentSetoid D (↑(R.erase f))).r (D.tail e) (D.head e) :=
    forest_essential_monotone D hR (Finset.filter_subset _ _) f hfG heF hNeed
  exact (not_lt_of_ge ((Finset.mem_filter.mp hI).2 e hCut)) (Finset.mem_filter.mp hfG).2

theorem interval_core_constant (D : GainDigraph V E G) {R T : Finset E}
    (hR : SpanningForest D R) (hTR : T⊆R) (hI : R \ T⊆internalActivity D R) :
    activityCore D T=activityCore D R := by
  have hST : activityCore D R⊆T := by
    intro f hf
    by_contra hn
    exact Finset.disjoint_left.mp (activityCore_avoids_internal D R hR) hf
      (hI (Finset.mem_sdiff.mpr ⟨activityCore_subset D R hf,hn⟩))
  refine (activityCore_fiber D _ T (hR.mono hTR) (activityCore_idempotent D R hR)).mpr ⟨hST,hR.mono hTR,?_⟩
  rw [activityCore_same_activity D R hR]
  exact externalActivity_mono D hTR

end Saf
