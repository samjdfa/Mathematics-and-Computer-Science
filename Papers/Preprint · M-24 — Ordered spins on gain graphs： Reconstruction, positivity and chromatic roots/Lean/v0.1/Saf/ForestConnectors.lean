import Saf.StabilizerNecessity

namespace Saf

variable {V E G : Type*} [Group G] [LinearOrder E] [Fintype E]

theorem SpanningForest.mono {D : GainDigraph V E G} {J K : Finset E}
    (hJ : SpanningForest D J) (hK : K⊆J) : SpanningForest D K := by
  intro e he hPath
  exact hJ e (hK he) (component_mono D
    (fun z hz => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1,hK (Finset.mem_erase.mp hz).2⟩) hPath)

theorem join_bridge_component_iff (D : GainDigraph V E G) (S : Finset E)
    (e : E) (hBridge : ¬ (componentSetoid D (↑S)).r (D.tail e) (D.head e)) (x y : V) :
    (componentSetoid D (↑(insert e S))).r x y ↔
      (componentSetoid D (↑S)).r x y ∨
      ((componentSetoid D (↑S)).r x (D.tail e) ∧ (componentSetoid D (↑S)).r (D.head e) y) ∨
      ((componentSetoid D (↑S)).r x (D.head e) ∧ (componentSetoid D (↑S)).r (D.tail e) y) := by
  let R := componentSetoid D (↑S)
  let a := D.tail e
  let b := D.head e
  let R' := componentSetoid D (↑(insert e S))
  let extRel (x y : V) := R.r x y ∨ (R.r x a ∧ R.r b y) ∨ (R.r x b ∧ R.r a y)
  have hm {x y : V} (h : R.r x y) : R'.r x y :=
    component_mono D (fun _ he => Finset.mem_insert_of_mem he) h
  have hab : R'.r a b := Relation.EqvGen.rel _ _ ⟨e,Finset.mem_insert_self _ _,rfl,rfl⟩
  have hsymm {x y : V} (h : extRel x y) : extRel y x := by
    rcases h with h|⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl (R.iseqv.symm h)
    · exact Or.inr (Or.inr ⟨R.iseqv.symm h₂,R.iseqv.symm h₁⟩)
    · exact Or.inr (Or.inl ⟨R.iseqv.symm h₂,R.iseqv.symm h₁⟩)
  have htrans {x y z : V} (h : extRel x y) (h' : extRel y z) : extRel x z := by
    rcases h with h|⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases h' with h'|⟨h₃,h₄⟩|⟨h₃,h₄⟩
    · exact Or.inl (R.iseqv.trans h h')
    · exact Or.inr (Or.inl ⟨R.iseqv.trans h h₃,h₄⟩)
    · exact Or.inr (Or.inr ⟨R.iseqv.trans h h₃,h₄⟩)
    · exact Or.inr (Or.inl ⟨h₁,R.iseqv.trans h₂ h'⟩)
    · exact (hBridge (R.iseqv.symm (R.iseqv.trans h₂ h₃))).elim
    · exact Or.inl (R.iseqv.trans h₁ h₄)
    · exact Or.inr (Or.inr ⟨h₁,R.iseqv.trans h₂ h'⟩)
    · exact Or.inl (R.iseqv.trans h₁ h₄)
    · exact (hBridge (R.iseqv.trans h₂ h₃)).elim
  change R'.r x y ↔ extRel x y
  constructor
  · intro h
    change Relation.EqvGen (selectedEdge D (↑(insert e S))) x y at h
    induction h with
    | rel v w h =>
      obtain ⟨t,ht,rfl,rfl⟩ := h
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact Or.inr (Or.inl ⟨R.iseqv.refl _,R.iseqv.refl _⟩)
      · exact Or.inl (Relation.EqvGen.rel _ _ ⟨t,ht,rfl,rfl⟩)
    | refl v => exact Or.inl (R.iseqv.refl _)
    | symm _ _ _ ih => exact hsymm ih
    | trans _ _ _ _ _ ih ih' => exact htrans ih ih'
  · rintro (h|⟨h₁,h₂⟩|⟨h₁,h₂⟩)
    · exact hm h
    · exact R'.iseqv.trans (hm h₁) (R'.iseqv.trans hab (hm h₂))
    · exact R'.iseqv.trans (hm h₁) (R'.iseqv.trans (R'.iseqv.symm hab) (hm h₂))

/-- If a selected edge is necessary for a connection in a
subforest, it is necessary for that connection in the larger
forest. Adding edges to a forest cannot create a second path. -/
theorem forest_essential_monotone (D : GainDigraph V E G) {S J : Finset E}
    (hJ : SpanningForest D J) (hS : S⊆J) (e : E) (he : e∈S) {x y : V}
    (hConn : (componentSetoid D (↑S)).r x y)
    (hNeed : ¬ (componentSetoid D (↑(S.erase e))).r x y) :
    ¬ (componentSetoid D (↑(J.erase e))).r x y := by
  have hBridge := hJ.mono hS e he
  have hErase : insert e (S.erase e)=S := Finset.insert_erase he
  have hEither := (join_bridge_component_iff D (S.erase e) e hBridge x y).mp (hErase.symm ▸ hConn)
  have hLe : (↑(S.erase e) : Set E)⊆↑(J.erase e) := by
    intro z hz
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1,hS (Finset.mem_erase.mp hz).2⟩
  let R := componentSetoid D (↑(J.erase e))
  intro hJxy
  have hEnds : R.r (D.tail e) (D.head e) := by
    rcases hEither with h|⟨ha,hb⟩|⟨ha,hb⟩
    · exact (hNeed h).elim
    · exact R.iseqv.trans (R.iseqv.symm (component_mono D hLe ha))
        (R.iseqv.trans hJxy (R.iseqv.symm (component_mono D hLe hb)))
    · exact R.iseqv.trans (component_mono D hLe hb)
        (R.iseqv.trans (R.iseqv.symm hJxy) (component_mono D hLe ha))
  exact hJ e (hS he) hEnds

theorem forest_connection_inter (D : GainDigraph V E G) {J S T : Finset E}
    (hJ : SpanningForest D J) (hS : S⊆J) (hT : T⊆J) (x y : V)
    (hX : (componentSetoid D (↑S)).r x y) (hY : (componentSetoid D (↑T)).r x y) :
    (componentSetoid D (↑(S∩T))).r x y := by
  classical
  induction hs : S.card using Nat.strong_induction_on generalizing S with
  | h s ih =>
    by_cases hSub : S⊆T
    · rw [Finset.inter_eq_left.mpr hSub]
      exact hX
    · obtain ⟨e,he,hN⟩ : ∃ e∈S, e∉T := by
        by_contra hn
        push_neg at hn
        exact hSub hn
      have hConn : (componentSetoid D (↑(S.erase e))).r x y := by
        by_contra h
        apply forest_essential_monotone D hJ hS e he hX h
        exact component_mono D (fun j hj => Finset.mem_erase.mpr ⟨fun hh => hN (hh ▸ hj),hT hj⟩) hY
      have hCard : (S.erase e).card<s := by rw [Finset.card_erase_of_mem he,hs]; omega
      have hNew := ih _ hCard (Finset.erase_subset _ _ |>.trans hS) hConn rfl
      have hEq : S∩T=S.erase e∩T := by
        ext j
        simp only [Finset.mem_inter,Finset.mem_erase]
        exact ⟨fun ⟨ha,hb⟩ => ⟨⟨fun h => hN (h ▸ hb),ha⟩,hb⟩,fun ⟨ha,hb⟩ => ⟨ha.2,hb⟩⟩
      exact hEq.symm ▸ hNew

noncomputable def forestConnector (D : GainDigraph V E G) (J : Finset E) (x y : V) : Finset E := by
  classical
  exact J.filter (fun e => ¬ (componentSetoid D (↑(J.erase e))).r x y)

theorem forestConnector_subset (D : GainDigraph V E G) (J : Finset E) (x y : V) :
    forestConnector D J x y⊆J := Finset.filter_subset _ _

/-- The bridge test gives the unique minimal edge set joining
the indicated endpoints in the forest. -/
theorem forestConnector_minimal (D : GainDigraph V E G) (J : Finset E)
    (hJ : SpanningForest D J) (x y : V) (hxy : (componentSetoid D (↑J)).r x y) :
    (componentSetoid D (↑(forestConnector D J x y))).r x y ∧
      ∀ S⊆J, (componentSetoid D (↑S)).r x y → forestConnector D J x y⊆S := by
  classical
  let valid (n : ℕ) := ∃ S : Finset E, S⊆J ∧ S.card=n ∧ (componentSetoid D (↑S)).r x y
  have hValid : ∃ n, valid n := ⟨J.card,J,le_rfl,rfl,hxy⟩
  obtain ⟨S,hS,hCard,hConn⟩ := Nat.find_spec hValid
  have hNecessary : ∀ T⊆J, (componentSetoid D (↑T)).r x y → forestConnector D J x y⊆T := by
    intro T hT hTxy e he
    by_contra hn
    exact (Finset.mem_filter.mp he).2
      (component_mono D (fun z hz => Finset.mem_erase.mpr ⟨fun h => hn (h ▸ hz),hT hz⟩) hTxy)
  have hS' : S⊆forestConnector D J x y := by
    intro e he
    apply Finset.mem_filter.mpr
    refine ⟨hS he,?_⟩
    intro he'
    have hI := forest_connection_inter D hJ hS (Finset.erase_subset e J) x y hConn he'
    have hEq : S∩J.erase e=S.erase e := by
      ext j
      simp only [Finset.mem_inter,Finset.mem_erase]
      exact ⟨fun ⟨ha,hb⟩ => ⟨hb.1,ha⟩,fun ⟨ha,hb⟩ => ⟨hb,ha,hS hb⟩⟩
    have hLower := Nat.find_min' hValid ⟨S.erase e,(Finset.erase_subset _ _).trans hS,rfl,hEq ▸ hI⟩
    rw [← hCard,Finset.card_erase_of_mem he] at hLower
    have hPos := Finset.card_pos.mpr ⟨e,he⟩
    omega
  exact ⟨component_mono D hS' hConn,hNecessary⟩

theorem forestConnector_stable (D : GainDigraph V E G) {S J : Finset E}
    (hJ : SpanningForest D J) (hS : S⊆J) (x y : V) (hxy : (componentSetoid D (↑S)).r x y) :
    forestConnector D S x y=forestConnector D J x y := by
  have hSmall := forestConnector_minimal D S (hJ.mono hS) x y hxy
  have hLarge := forestConnector_minimal D J hJ x y (component_mono D hS hxy)
  have hLe := hLarge.2 S hS hxy
  exact le_antisymm (hSmall.2 _ hLe hLarge.1)
    (hLarge.2 _ ((forestConnector_subset D S x y).trans hS) hSmall.1)

end Saf
