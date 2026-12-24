import PmrLogGap.SweepMaskExtraction

namespace PmrLogGap.Boundary

variable {E V : Type*} [DecidableEq E] [Fintype E] [DecidableEq V]

/-- A common internal edge has no marked endpoint. Both
matchings cover its endpoints internally, ruling out every
possible deletion or crossing at either end. -/
theorem common_internal_not_marked (l r : E → V) (Z : Finset V) (M N : Finset E)
    (dM dN : V → Prop) [DecidablePred dM] [DecidablePred dN]
    (hM : CoversExactly l r dM M) (hN : CoversExactly l r dN N)
    (x : Z) (e : E) (heM : e∈M) (heN : e∈N) (hx : Touches l r x.val e)
    (hl : l e∈Z) (hr : r e∈Z) :
    ¬ SuffixMarked l r Z M N dM dN x := by
  rintro (hm|hn|⟨f,hf,ht,hc⟩)
  · exact incident_present l r dM M hM heM hx hm
  · exact incident_present l r dN N hN heN hx hn
  · have hEq : e=f := (Finset.mem_union.mp hf).elim
      (fun hf => incident_unique l r dM M hM heM hf hx ht)
      (fun hf => incident_unique l r dN N hN heN hf hx ht)
    subst f
    exact hc.elim (fun h => h hl) (fun h => h hr)

theorem suffix_internal_disagreement_has_arc (l r : E → V) (Z : Finset V) (M N : Finset E)
    (e : E) (he : e∈M \ N ∨ e∈N \ M) (hl : l e∈Z) (hr : r e∈Z)
    (x : Z) (hx : Touches l r x.val e) :
    (∃ y, SuffixArc l r Z M N x y) ∨ (∃ y, SuffixArc l r Z M N y x) := by
  rcases he with hm|hn <;> rcases hx with hx|hx
  · exact Or.inl ⟨⟨r e,hr⟩,e,Or.inl ⟨hm,hx,rfl⟩⟩
  · exact Or.inr ⟨⟨l e,hl⟩,e,Or.inl ⟨hm,rfl,hx⟩⟩
  · exact Or.inr ⟨⟨r e,hr⟩,e,Or.inr ⟨hn,rfl,hx⟩⟩
  · exact Or.inl ⟨⟨l e,hl⟩,e,Or.inr ⟨hn,hx,rfl⟩⟩

theorem marked_internal_on_inventory (l r : E → V) (Z : Finset V) (M N : Finset E)
    (dM dN : V → Prop) [DecidablePred dM] [DecidablePred dN]
    (hM : CoversExactly l r dM M) (hN : CoversExactly l r dN N)
    (I : MarkedPathInventory (SuffixArc l r Z M N) (SuffixMarked l r Z M N dM dN))
    (x : Z) (hx : SuffixMarked l r Z M N dM dN x)
    (e : E) (he : e∈M∪N) (ht : Touches l r x.val e) (hl : l e∈Z) (hr : r e∈Z) :
    ∃ s, x∈Set.range (I.component s).vertex := by
  classical
  have hNot : ¬ (e∈M ∧ e∈N) := fun h => common_internal_not_marked l r Z M N dM dN hM hN
    x e h.1 h.2 ht hl hr hx
  have hDiff : e∈M \ N ∨ e∈N \ M := (Finset.mem_union.mp he).elim
    (fun m => Or.inl (Finset.mem_sdiff.mpr ⟨m,fun n => hNot ⟨m,n⟩⟩))
    (fun n => Or.inr (Finset.mem_sdiff.mpr ⟨n,fun m => hNot ⟨m,n⟩⟩))
  rcases suffix_internal_disagreement_has_arc l r Z M N e hDiff hl hr x ht with ho|hi
  · exact ⟨⟨x,hx,ho⟩,(I.component ⟨x,hx,ho⟩).source_mem⟩
  · obtain ⟨a,ha,ho,heq⟩ := I.sink_covered x hx hi
    exact ⟨⟨a,ha,ho⟩,heq ▸ (I.component ⟨a,ha,ho⟩).finish_mem⟩

/-- At a non-endpoint of a labelled component, the two original
alternating masks supply the entire old incidence. Any old
incident edge is already one of its labelled edges. -/
theorem old_internal_at_component_interior (l r : E → V) (M N : Finset E)
    (dM dN : V → Prop) [DecidablePred dM] [DecidablePred dN]
    (hM : CoversExactly l r dM M) (hN : CoversExactly l r dN N)
    (n : ℕ) (P : SuffixPath l r n) (m n' : Fin (n+1) → Bool)
    (hm : PathCover m) (hn : PathCover n')
    (hOldM : P.chosen m=M∩P.edges) (hOldN : P.chosen n'=N∩P.edges)
    {x : V} (hx : P.Interior x) {e : E} (he : e∈M∪N) (ht : Touches l r x e) :
    e∈P.edges := by
  have hGet (A : Finset E) (d : V → Prop) [DecidablePred d] (hC : CoversExactly l r d A)
      (p : Fin (n+1) → Bool) (hp : PathCover p) (hOld : P.chosen p=A∩P.edges) (he : e∈A) :
      e∈P.edges := by
    have hw := P.interior_degree p hp hx
    obtain ⟨f,hf⟩ := Finset.card_pos.mp (show 0<(incident l r (P.chosen p) x).card by omega)
    obtain ⟨hfA,hfT⟩ := Finset.mem_filter.mp hf
    rw [hOld] at hfA
    obtain ⟨hfA,hfE⟩ := Finset.mem_inter.mp hfA
    exact (incident_unique l r d A hC he hfA ht hfT).symm ▸ hfE
  exact (Finset.mem_union.mp he).elim
    (hGet M dM hM m hm hOldM) (hGet N dN hN n' hn hOldN)

/-- If both endpoints of an old internal edge are on opposite
sides of the kept set, the edge must be on a restored path.
This is the adjacency part of the omitted-component argument:
a kept mark can only use a marked component and a retained
middle vertex can only use its own path. -/
theorem internal_edge_at_kept_suffix (l r : E → V) (Z : Finset V) (M N : Finset E)
    (dM dN : V → Prop) [DecidablePred dM] [DecidablePred dN]
    (hM : CoversExactly l r dM M) (hN : CoversExactly l r dN N)
    (I : MarkedPathInventory (SuffixArc l r Z M N) (SuffixMarked l r Z M N dM dN))
    (P : ∀ s, SuffixPath l r (I.component s).extra)
    (hm : ∀ s, ∃ m n', PathCover m ∧ PathCover n' ∧ (P s).chosen m=M∩(P s).edges ∧
      (P s).chosen n'=N∩(P s).edges)
    (hAtMark : ∀ (s) (x : Z), SuffixMarked l r Z M N dM dN x →
      x∈Set.range (I.component s).vertex →
      ∀ e∈M∪N, Touches l r x.val e → l e∈Z → r e∈Z → e∈(P s).edges)
    (x : Z) (hKeep : SuffixMarked l r Z M N dM dN x ∨ ∃ s, (P s).Interior x.val)
    (e : E) (he : e∈M∪N) (ht : Touches l r x.val e) (hl : l e∈Z) (hr : r e∈Z) :
    ∃ s, e∈(P s).edges := by
  rcases hKeep with hx|⟨s,hs⟩
  · obtain ⟨s,hs⟩ := marked_internal_on_inventory l r Z M N dM dN hM hN I x hx e he ht hl hr
    exact ⟨s,hAtMark s x hx hs e he ht hl hr⟩
  · obtain ⟨m,n',hM',hN',hEqM,hEqN⟩ := hm s
    exact ⟨s,old_internal_at_component_interior l r M N dM dN hM hN _ (P s)
      m n' hM' hN' hEqM hEqN hs he ht⟩

/-- At a marked vertex all incident internal matching edges
coincide, across both matchings. If there were two distinct
partners they would make the mark a through vertex. -/
theorem marked_internal_unique (l r : E → V) (Z : Finset V) (M N : Finset E)
    (side : V → Bool) (hL : ∀ e, side (l e)=true) (hR : ∀ e, side (r e)=false)
    (dM dN : V → Prop) [DecidablePred dM] [DecidablePred dN]
    (hM : CoversExactly l r dM M) (hN : CoversExactly l r dN N)
    (x : Z) (hx : SuffixMarked l r Z M N dM dN x)
    (e f : E) (he : e∈M∪N) (hf : f∈M∪N)
    (heT : Touches l r x.val e) (hfT : Touches l r x.val f)
    (heZ : l e∈Z ∧ r e∈Z) (hfZ : l f∈Z ∧ r f∈Z) : e=f := by
  have cross (a b : E) (ha : a∈M) (hb : b∈N)
      (haT : Touches l r x.val a) (hbT : Touches l r x.val b)
      (haZ : l a∈Z ∧ r a∈Z) (hbZ : l b∈Z ∧ r b∈Z) : False := by
    have ham : a∈M \ N := Finset.mem_sdiff.mpr ⟨ha,fun h =>
      common_internal_not_marked l r Z M N dM dN hM hN x a ha h haT haZ.1 haZ.2 hx⟩
    have hbn : b∈N \ M := Finset.mem_sdiff.mpr ⟨hb,fun h =>
      common_internal_not_marked l r Z M N dM dN hM hN x b h hb hbT hbZ.1 hbZ.2 hx⟩
    have hNo := marked_suffix_no_through_arc l r Z M N side hL hR dM dN hM hN
    rcases haT with haL|haR <;> rcases hbT with hbL|hbR
    · exact hNo (y := ⟨r b,hbZ.2⟩) (z := ⟨r a,haZ.2⟩) hx
        ⟨b,Or.inr ⟨hbn,rfl,hbL⟩⟩ ⟨a,Or.inl ⟨ham,haL,rfl⟩⟩
    · have he := (hL a).symm.trans ((congrArg side (haL.trans hbR.symm)).trans (hR b))
      contradiction
    · have he := (hR a).symm.trans ((congrArg side (haR.trans hbL.symm)).trans (hL b))
      contradiction
    · exact hNo (y := ⟨l a,haZ.1⟩) (z := ⟨l b,hbZ.1⟩) hx
        ⟨a,Or.inl ⟨ham,rfl,haR⟩⟩ ⟨b,Or.inr ⟨hbn,hbR,rfl⟩⟩
  rcases Finset.mem_union.mp he with he|he <;> rcases Finset.mem_union.mp hf with hf|hf
  · exact incident_unique l r dM M hM he hf heT hfT
  · exact (cross e f he hf heT hfT heZ hfZ).elim
  · exact (cross f e hf he hfT heT hfZ heZ).elim
  · exact incident_unique l r dN N hN he hf heT hfT

theorem old_edge_at_marked_component (l r : E → V) (Z : Finset V) (M N : Finset E)
    (side : V → Bool) (hL : ∀ e, side (l e)=true) (hR : ∀ e, side (r e)=false)
    (dM dN : V → Prop) [DecidablePred dM] [DecidablePred dN]
    (hM : CoversExactly l r dM M) (hN : CoversExactly l r dN N)
    (I : MarkedPathInventory (SuffixArc l r Z M N) (SuffixMarked l r Z M N dM dN))
    (s : MarkedPathInventory.Source (SuffixArc l r Z M N) (SuffixMarked l r Z M N dM dN))
    (P : SuffixPath l r (I.component s).extra)
    (hV : ∀ i, P.vertex i=((I.component s).vertex i).val)
    (hE : ∀ i, P.edge i∈M∪N)
    (x : Z) (hx : SuffixMarked l r Z M N dM dN x) (hPath : x∈Set.range (I.component s).vertex)
    (e : E) (he : e∈M∪N) (ht : Touches l r x.val e) (hl : l e∈Z) (hr : r e∈Z) :
    e∈P.edges := by
  obtain ⟨j,hj⟩ := hPath
  let n := (I.component s).extra
  have hZ (i : Fin (n+1)) : l (P.edge i)∈Z ∧ r (P.edge i)∈Z := by
    have h₀ : P.vertex i.castSucc∈Z := hV _ ▸ ((I.component s).vertex i.castSucc).property
    have h₁ : P.vertex i.succ∈Z := hV _ ▸ ((I.component s).vertex i.succ).property
    rcases P.endpoints i with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact ⟨ha.symm ▸ h₀,hb.symm ▸ h₁⟩
    · exact ⟨hb.symm ▸ h₁,ha.symm ▸ h₀⟩
  have hTouch : ∃ i : Fin (n+1), Touches l r x.val (P.edge i) := by
    have hj' : P.vertex j=x.val := (hV j).trans (congrArg Subtype.val hj)
    by_cases hz : j.val=0
    · have hj₀ : j=(0 : Fin (n+2)) := Fin.ext hz
      exact ⟨0,(P.touches_edge 0 _).mpr (Or.inl (by simpa [hj₀] using hj'))⟩
    · let i : Fin (n+1) := ⟨j.val-1,by have := j.isLt; omega⟩
      have he : i.succ=j := Fin.ext (by dsimp [i]; omega)
      exact ⟨i,(P.touches_edge i _).mpr (Or.inr (he.symm ▸ hj'))⟩
  obtain ⟨i,hi⟩ := hTouch
  have heq := marked_internal_unique l r Z M N side hL hR dM dN hM hN x hx
    e (P.edge i) he (hE i) ht hi ⟨hl,hr⟩ (hZ i)
  exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,heq.symm⟩

noncomputable def omittedEdges (l r : E → V) (Z : Finset V) (A pathEdges : Finset E) : Finset E :=
  (A.filter (fun e => l e∈Z ∧ r e∈Z)) \ pathEdges

/-- An unmarked suffix vertex outside all restored path
vertices retains its entire old matching incidence. -/
theorem omitted_incidence_unchanged (l r : E → V) (Z : Finset V)
    (M N pathEdges : Finset E) (dM dN : V → Prop)
    (x : Z) (hx : ¬ SuffixMarked l r Z M N dM dN x)
    (hPaths : ∀ e∈pathEdges, ¬ Touches l r x.val e) (A : Finset E) (hA : A⊆M∪N) :
    incident l r (omittedEdges l r Z A pathEdges) x.val=incident l r A x.val := by
  classical
  ext e
  simp only [incident,omittedEdges,Finset.mem_sdiff,Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨he,_,_⟩,_⟩,ht⟩
    exact ⟨he,ht⟩
  · rintro ⟨he,ht⟩
    have hBoth : l e∈Z ∧ r e∈Z := by
      constructor <;> by_contra h
      · exact hx (Or.inr (Or.inr ⟨e,hA he,ht,Or.inl h⟩))
      · exact hx (Or.inr (Or.inr ⟨e,hA he,ht,Or.inr h⟩))
    exact ⟨⟨⟨he,hBoth⟩,fun h => hPaths e h ht⟩,ht⟩

end PmrLogGap.Boundary
