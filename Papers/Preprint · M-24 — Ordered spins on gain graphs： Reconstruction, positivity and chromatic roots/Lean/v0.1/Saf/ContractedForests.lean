import Saf.ChainKernelExpansion

namespace Saf

variable {V E G : Type*} [Fintype V] [DecidableEq V] [Fintype E] [LinearOrder E] [Group G]

def componentVertex (D : GainDigraph V E G) (J : Finset E) (v : V) : Components D (↑J) :=
  Quotient.mk _ v

theorem component_edge_same (D : GainDigraph V E G) (J : Finset E) (e : E) (he : e∈J) :
    componentVertex D J (D.tail e)=componentVertex D J (D.head e) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩)

abbrev ComponentVertices (D : GainDigraph V E G) (J : Finset E) (c : Components D (↑J)) :=
  {v : V // componentVertex D J v=c}

abbrev ComponentEdges (D : GainDigraph V E G) (J : Finset E) (c : Components D (↑J)) :=
  {e : J // componentVertex D J (D.tail e.val)=c}

noncomputable instance componentVerticesFintype (D : GainDigraph V E G) (J : Finset E)
    (c : Components D (↑J)) : Fintype (ComponentVertices D J c) := by
  classical
  infer_instance

noncomputable instance componentEdgesFintype (D : GainDigraph V E G) (J : Finset E)
    (c : Components D (↑J)) : Fintype (ComponentEdges D J c) := by
  classical
  infer_instance

instance (D : GainDigraph V E G) (J : Finset E) (c : Components D (↑J)) :
    Nonempty (ComponentVertices D J c) :=
  Quotient.inductionOn c (fun v => ⟨⟨v,rfl⟩⟩)

def componentRestriction (D : GainDigraph V E G) (J : Finset E) (c : Components D (↑J)) :
    GainDigraph (ComponentVertices D J c) (ComponentEdges D J c) G where
  tail e := ⟨D.tail e.val.val,e.property⟩
  head e := ⟨D.head e.val.val,(component_edge_same D J e.val.val e.val.property).symm.trans e.property⟩
  gain e := D.gain e.val.val

theorem componentRestriction_connected (D : GainDigraph V E G) (J : Finset E) (c : Components D (↑J)) :
    Connected (componentRestriction D J c) := by
  have hLift {x y : V} (h : (componentSetoid D (↑J)).r x y) :
      ∀ (hx : componentVertex D J x=c) (hy : componentVertex D J y=c),
        (componentSetoid (componentRestriction D J c) Set.univ).r ⟨x,hx⟩ ⟨y,hy⟩ := by
    change Relation.EqvGen (selectedEdge D (↑J)) x y at h
    induction h with
    | rel x y h =>
      intro hx hy
      obtain ⟨e,he,rfl,rfl⟩ := h
      exact Relation.EqvGen.rel _ _ ⟨⟨⟨e,he⟩,hx⟩,trivial,rfl,rfl⟩
    | refl v => exact fun _ _ => Relation.EqvGen.refl _
    | symm x y _ ih => exact fun hx hy => Relation.EqvGen.symm _ _ (ih hy hx)
    | trans x y z hxy _ ih₁ ih₂ =>
      intro hx hz
      have hy : componentVertex D J y=c := (Quotient.sound hxy).symm.trans hx
      exact Relation.EqvGen.trans _ _ _ (ih₁ hx hy) (ih₂ hy hz)
  intro x y
  exact hLift (Quotient.exact (x.property.trans y.property.symm)) x.property y.property

theorem componentRestriction_forest (D : GainDigraph V E G) (J : Finset E)
    (hJ : SpanningForest D J) (c : Components D (↑J)) :
    SpanningForest (componentRestriction D J c) (Finset.univ : Finset (ComponentEdges D J c)) := by
  classical
  intro e _ h
  have hSub (f : ComponentEdges D J c) (hf : f∈(Finset.univ : Finset (ComponentEdges D J c)).erase e) :
      f.val.val∈J.erase e.val.val :=
    Finset.mem_erase.mpr ⟨fun he => (Finset.mem_erase.mp hf).1 (Subtype.ext (Subtype.ext he)),f.val.property⟩
  exact hJ e.val.val e.val.property
    (Articulation.component_map (D := componentRestriction D J c) (H := D)
      (fun v => v.val) (fun f => f.val.val) hSub (fun _ => rfl) (fun _ => rfl) h)

theorem forest_component_counts (D : GainDigraph V E G) (J : Finset E) (hJ : SpanningForest D J)
    (c : Components D (↑J)) :
    Fintype.card (ComponentEdges D J c)+1=Fintype.card (ComponentVertices D J c) := by
  classical
  let H := componentRestriction D J c
  have h : SpanningTree H (Finset.univ : Finset (ComponentEdges D J c)) :=
    ⟨componentRestriction_forest D J hJ c,by
      intro x y
      exact component_mono H (fun e _ => Finset.mem_univ e) (componentRestriction_connected D J c x y)⟩
  simpa using spanningTree_card H Finset.univ h

def contractEdges (D : GainDigraph V E G) (B : Finset E) : GainDigraph (Components D (↑B)) E G where
  tail := componentVertex D B ∘ D.tail
  head := componentVertex D B ∘ D.head
  gain := D.gain

theorem contracted_component_equiv (D : GainDigraph V E G) (B J : Finset E) (x y : V) :
    (componentSetoid (contractEdges D B) (↑J)).r (componentVertex D B x) (componentVertex D B y) ↔
      (componentSetoid D (↑(B∪J))).r x y := by
  let H := contractEdges D B
  let R := componentSetoid H (↑J)
  let S := componentSetoid D (↑(B∪J))
  let q := componentVertex D B
  constructor
  · let f : Components D (↑B) → Components D (↑(B∪J)) :=
      Quotient.lift (componentVertex D (B∪J)) (fun _ _ h =>
        Quotient.sound (component_mono D (fun e he => Finset.mem_union_left _ he) h))
    have hf : Ties H (↑J) f := fun e he =>
      component_edge_same D (B∪J) e (Finset.mem_union_right _ he)
    intro h
    exact Quotient.exact (hf.component_constant h)
  · intro h
    change Relation.EqvGen (selectedEdge D (↑(B∪J))) x y at h
    induction h with
    | refl => exact R.iseqv.refl _
    | symm _ _ _ ih => exact R.iseqv.symm ih
    | trans _ _ _ _ _ ih ih' => exact R.iseqv.trans ih ih'
    | rel x y h =>
      obtain ⟨e,he,rfl,rfl⟩ := h
      rcases Finset.mem_union.mp he with hB|hJ
      · have he := component_edge_same D B e hB
        change R.r (q (D.tail e)) (q (D.head e))
        rw [he]
        exact R.iseqv.refl _
      · exact Relation.EqvGen.rel _ _ ⟨e,hJ,rfl,rfl⟩

theorem contracted_forest (D : GainDigraph V E G) (B J : Finset E) (hB : B⊆J)
    (hJ : SpanningForest D J) : SpanningForest (contractEdges D B) (J \ B) := by
  classical
  intro e he hp
  have ⟨heJ,heB⟩ := Finset.mem_sdiff.mp he
  have h := (contracted_component_equiv D B ((J \ B).erase e) (D.tail e) (D.head e)).mp hp
  have heq : B∪((J \ B).erase e)=J.erase e := by
    ext f
    simp only [Finset.mem_union,Finset.mem_erase,Finset.mem_sdiff]
    constructor
    · rintro (hf|⟨hn,hj,_⟩)
      · exact ⟨fun he => heB (he ▸ hf),hB hf⟩
      · exact ⟨hn,hj⟩
    · rintro ⟨hn,hj⟩
      by_cases hb : f∈B
      · exact Or.inl hb
      · exact Or.inr ⟨hn,hj,hb⟩
  exact hJ e heJ (heq ▸ h)

end Saf
