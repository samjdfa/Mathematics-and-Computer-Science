import Saf.ActivityCore

namespace Saf

variable {V E G : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
  [Fintype E] [LinearOrder E] [Group G]

def SpanningTree (D : GainDigraph V E G) (J : Finset E) : Prop :=
  SpanningForest D J ∧ ∀ x y, (componentSetoid D (↑J)).r x y

private theorem component_from_edges (D : GainDigraph V E G) {S T : Set E}
    (h : ∀ e∈S, (componentSetoid D T).r (D.tail e) (D.head e))
    {x y : V} (p : (componentSetoid D S).r x y) : (componentSetoid D T).r x y := by
  change Relation.EqvGen (selectedEdge D S) x y at p
  induction p with
  | rel x y p =>
    obtain ⟨e,he,rfl,rfl⟩ := p
    exact h e he
  | refl => exact (componentSetoid D T).iseqv.refl _
  | symm _ _ _ ih => exact (componentSetoid D T).iseqv.symm ih
  | trans _ _ _ _ _ ih ih' => exact (componentSetoid D T).iseqv.trans ih ih'

theorem forest_insert_bridge (D : GainDigraph V E G) (J : Finset E) (hJ : SpanningForest D J)
    (e : E) (hE : ¬ (componentSetoid D (↑J)).r (D.tail e) (D.head e)) :
    SpanningForest D (insert e J) := by
  classical
  have he : e∉J := fun h => hE (Relation.EqvGen.rel _ _ ⟨e,h,rfl,rfl⟩)
  intro f hf hh
  rcases Finset.mem_insert.mp hf with rfl|hf
  · exact hE (by simpa [Finset.erase_insert,he] using hh)
  · have hne : f≠e := fun h => he (h ▸ hf)
    have hS : (insert e J).erase f=insert e (J.erase f) := by
      ext j
      simp only [Finset.mem_erase,Finset.mem_insert]
      constructor
      · rintro ⟨h,rfl|h'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h,h'⟩
      · rintro (rfl|⟨h,h'⟩)
        · exact ⟨hne.symm,Or.inl rfl⟩
        · exact ⟨h,Or.inr h'⟩
    have hSub : (↑(J.erase f) : Set E)⊆↑J := fun j hj => (Finset.mem_erase.mp hj).2
    have hE' : ¬ (componentSetoid D (↑(J.erase f))).r (D.tail e) (D.head e) :=
      fun h => hE (component_mono D hSub h)
    rw [hS] at hh
    let R := componentSetoid D (↑J)
    have hRel : R.r (D.tail f) (D.head f) := Relation.EqvGen.rel _ _ ⟨f,hf,rfl,rfl⟩
    rcases (join_bridge_component_iff D (J.erase f) e hE' _ _).mp hh with h|⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact hJ f hf h
    · exact hE (R.iseqv.trans (R.iseqv.symm (component_mono D hSub h₁))
        (R.iseqv.trans hRel (R.iseqv.symm (component_mono D hSub h₂))))
    · exact hE (R.iseqv.trans (component_mono D hSub h₂)
        (R.iseqv.trans (R.iseqv.symm hRel) (component_mono D hSub h₁)))

theorem spanningTree_card (D : GainDigraph V E G) (J : Finset E) (h : SpanningTree D J) :
    J.card+1=Fintype.card V := by
  let e : Components D (↑J) ≃ Unit :=
    ⟨fun _ => (),fun _ => Quotient.mk _ (Classical.choice ‹Nonempty V›),
      fun x => Quotient.inductionOn x (fun v => Quotient.sound (h.2 _ _)),fun _ => rfl⟩
  have hc : componentsCard D J=1 := by simpa [componentsCard] using Fintype.card_congr e
  simpa only [hc] using forest_card_rank D J h.1

theorem spanningTree_of_card (D : GainDigraph V E G) (J : Finset E) (hF : SpanningForest D J)
    (hCard : J.card+1=Fintype.card V) : SpanningTree D J := by
  have hr := forest_card_rank D J hF
  have h : Fintype.card (Components D (↑J))=1 := by
    change componentsCard D J=1
    omega
  letI : Subsingleton (Components D (↑J)) := Fintype.card_le_one_iff_subsingleton.mp h.le
  exact ⟨hF,fun x y => Quotient.exact (Subsingleton.elim (Quotient.mk _ x) (Quotient.mk _ y))⟩

theorem forest_extends_to_tree (D : GainDigraph V E G) (hD : Connected D)
    (S : Finset E) (hS : SpanningForest D S) : ∃ R, S⊆R ∧ SpanningTree D R := by
  classical
  let K := (Finset.univ : Finset E).powerset.filter (fun T => S⊆T ∧ SpanningForest D T)
  have hK : K.Nonempty := ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),le_rfl,hS⟩⟩
  obtain ⟨R,hR,hMax⟩ := Finset.exists_max_image K Finset.card hK
  have ⟨hSR,hF⟩ := (Finset.mem_filter.mp hR).2
  refine ⟨R,hSR,hF,?_⟩
  intro x y
  apply component_from_edges D _ (hD x y)
  intro e _
  by_contra h
  have he : e∉R := fun he => h (Relation.EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩)
  have hI : insert e R∈K := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hSR.trans (Finset.subset_insert _ _),
      forest_insert_bridge D R hF e h⟩
  have hC := hMax _ hI
  rw [Finset.card_insert_of_notMem he] at hC
  omega

theorem tree_exchange_across_cut (D : GainDigraph V E G) (R : Finset E)
    (hR : SpanningTree D R) (f e : E) (hf : f∈R)
    (hCut : ¬ (componentSetoid D (↑(R.erase f))).r (D.tail e) (D.head e)) :
    SpanningTree D (insert e (R.erase f)) := by
  have he : e∉R.erase f := fun he => hCut (Relation.EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩)
  apply spanningTree_of_card D _
    (forest_insert_bridge D (R.erase f) (hR.1.mono (Finset.erase_subset _ _)) e hCut)
  rw [Finset.card_insert_of_notMem he,Finset.card_erase_of_mem hf]
  have hCard := spanningTree_card D R hR
  have hPos := Finset.card_pos.mpr ⟨f,hf⟩
  omega

/-- Simultaneous tree exchange via the unique connector in the
first tree and the cut of the supplied edge in the second. -/
theorem tree_exchange_partner (D : GainDigraph V E G) (R T : Finset E)
    (hR : SpanningTree D R) (hT : SpanningTree D T) (e : E) (heT : e∈T) (heR : e∉R) :
    ∃ f∈R, f∉T ∧
      ¬ (componentSetoid D (↑(R.erase f))).r (D.tail e) (D.head e) ∧
      ¬ (componentSetoid D (↑(T.erase e))).r (D.tail f) (D.head f) := by
  classical
  let C := forestConnector D R (D.tail e) (D.head e)
  have hC := (forestConnector_minimal D R hR.1 (D.tail e) (D.head e) (hR.2 _ _)).1
  have hSome : ∃ f∈C, ¬ (componentSetoid D (↑(T.erase e))).r (D.tail f) (D.head f) := by
    by_contra hn
    push_neg at hn
    exact hT.1 e heT (component_from_edges D hn hC)
  obtain ⟨f,hf,hCross⟩ := hSome
  obtain ⟨hfR,hNeed⟩ := Finset.mem_filter.mp hf
  refine ⟨f,hfR,?_,hNeed,hCross⟩
  intro hfT
  have hne : f≠e := fun he => heR (he ▸ hfR)
  exact hCross (Relation.EqvGen.rel _ _ ⟨f,Finset.mem_erase.mpr ⟨hne,hfT⟩,rfl,rfl⟩)

end Saf
