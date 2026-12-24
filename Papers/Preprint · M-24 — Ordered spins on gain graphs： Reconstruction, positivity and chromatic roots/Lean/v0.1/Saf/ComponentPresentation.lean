import Saf.PresentationClasses

open scoped BigOperators

namespace Saf.Scalar

variable {V E V' E' G : Type*} [Group G] [Fintype G] [Fintype V] [Fintype E]
  [Fintype V'] [Fintype E']

/-- Switching acts on the sheet coordinates of row assignments,
leaving every row-and-gain type unchanged under the arc bijection. -/
def SwitchingIso.rowEncodings {D : GainDigraph V E G} {D' : GainDigraph V' E' G}
    (h : SwitchingIso D D') (L : ℕ) : RowEncoding D L ≃ RowEncoding D' L := by
  let f (a : RowEncoding D L) : RowEncoding D' L :=
    ⟨a.row ∘ h.vertices.symm,fun x => a.sheet (h.vertices.symm x)*h.switch (h.vertices.symm x),
      fun e => by
        obtain ⟨d,rfl⟩ := h.arcs.surjective e
        simpa [Function.comp_def,h.tail_eq,h.head_eq] using a.forward d⟩
  let g (a : RowEncoding D' L) : RowEncoding D L :=
    ⟨a.row ∘ h.vertices,fun x => a.sheet (h.vertices x)*(h.switch x)⁻¹,
      fun e => by simpa [Function.comp_def,h.tail_eq,h.head_eq] using a.forward (h.arcs e)⟩
  refine ⟨f,g,?_,?_⟩
  · intro a
    cases a
    congr
    · funext x
      simp [f,g,Function.comp_def]
    · funext x
      simp [f,g,mul_assoc]
  · intro a
    cases a
    congr
    · funext x
      simp [f,g,Function.comp_def]
    · funext x
      simp [f,g,mul_assoc]

theorem SwitchingIso.row_arcType {D : GainDigraph V E G} {D' : GainDigraph V' E' G}
    (h : SwitchingIso D D') (L : ℕ) (f : RowEncoding D L) (e : E) :
    (h.rowEncodings L f).arcType (h.arcs e)=f.arcType e := by
  apply Subtype.ext
  simp [rowEncodings,RowEncoding.arcType,h.tail_eq,h.head_eq,h.gain_eq,Function.comp_def,mul_assoc]

theorem SwitchingIso.componentPolynomial_eq {D : GainDigraph V E G} {D' : GainDigraph V' E' G}
    (h : SwitchingIso D D') (L p : ℕ) :
    componentPolynomial D L p=componentPolynomial D' L p := by
  classical
  unfold componentPolynomial
  apply Fintype.sum_equiv (h.rowEncodings L)
  intro f
  congr 1
  unfold RowEncoding.monomial
  exact Fintype.sum_equiv h.arcs _ _ (fun e => by rw [h.row_arcType L f e])

abbrev NontrivialComponent (D : GainDigraph V E G) :=
  {c : Components D Set.univ // Nonempty (ComponentArc D c)}

theorem component_simple (D : GainDigraph V E G) (hSimple : SimpleArcs D) (c : Components D Set.univ) :
    SimpleArcs (componentDigraph D c) := by
  intro e d ht hh
  exact Subtype.ext (hSimple e.val d.val (congrArg Subtype.val ht) (congrArg Subtype.val hh))

theorem connected_component_table (D : RankedDigraph V E G) (N : ℕ)
    [Finite (NontrivialComponent D.digraph)]
    (hSize : Fintype.card V≤N) (hSimple : SimpleArcs D.digraph)
    (c : NontrivialComponent D.digraph) :
    ∃ P : ConnectedPresentation N G,
      Nonempty (SwitchingIso (componentDigraph D.digraph c.val) P.val.digraph) := by
  classical
  letI : Fintype (ComponentVertex D.digraph c.val) := Fintype.ofFinite _
  letI : Fintype (ComponentArc D.digraph c.val) := Fintype.ofFinite _
  have hPos := Fintype.card_pos_iff.mpr (component_vertex_nonempty D.digraph c.val)
  have hLe : Fintype.card (ComponentVertex D.digraph c.val)≤N :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hSize
  obtain ⟨P,⟨hP⟩⟩ := represented_by_numbered (componentRanked D c.val) N hPos hLe
    (component_simple D.digraph hSimple c.val)
  exact ⟨⟨P,hP.connected (component_connected D.digraph c.val),
    ⟨hP.arcs (Classical.choice c.property)⟩⟩,⟨hP⟩⟩

noncomputable def classOfComponent (D : RankedDigraph V E G) (N : ℕ)
    (hSize : Fintype.card V≤N) (hSimple : SimpleArcs D.digraph)
    (c : NontrivialComponent D.digraph) : ComponentClass N G :=
  Quotient.mk _ (Classical.choose (connected_component_table D N hSize hSimple c))

theorem component_to_representative (D : RankedDigraph V E G) (N : ℕ)
    (hSize : Fintype.card V≤N) (hSimple : SimpleArcs D.digraph)
    (c : NontrivialComponent D.digraph) :
    Nonempty (SwitchingIso (componentDigraph D.digraph c.val)
      (componentRepresentative (classOfComponent D N hSize hSimple c)).val.digraph) := by
  classical
  let P := Classical.choose (connected_component_table D N hSize hSimple c)
  obtain ⟨h⟩ := Classical.choose_spec (connected_component_table D N hSize hSimple c)
  have hEq : Quotient.mk (presentationSetoid N G) P =
      Quotient.mk _ (componentRepresentative (classOfComponent D N hSize hSimple c)) :=
    (Quotient.out_eq _).symm
  obtain ⟨h'⟩ := Quotient.exact hEq
  exact ⟨h.trans h'⟩

/-- The normalized product index is the multiset of actual
nontrivial weak components, with multiplicities kept. -/
noncomputable def componentPresentation (D : RankedDigraph V E G) (N : ℕ)
    (hSize : Fintype.card V≤N) (hSimple : SimpleArcs D.digraph) :
    List (ComponentClass N G) := by
  classical
  letI : Fintype (NontrivialComponent D.digraph) := Fintype.ofFinite _
  exact (Finset.univ : Finset (NontrivialComponent D.digraph)).toList.map
    (classOfComponent D N hSize hSimple)

theorem componentPresentation_length (D : RankedDigraph V E G) (N : ℕ)
    (hSize : Fintype.card V≤N) (hSimple : SimpleArcs D.digraph) :
    (componentPresentation D N hSize hSimple).length≤Fintype.card V := by
  classical
  letI : Fintype (NontrivialComponent D.digraph) := Fintype.ofFinite _
  have h₁ := Fintype.card_le_of_injective
    (Subtype.val : NontrivialComponent D.digraph → Components D.digraph Set.univ) Subtype.val_injective
  have h₂ := Fintype.card_le_of_surjective
    (Quotient.mk (componentSetoid D.digraph Set.univ)) Quotient.mk_surjective
  simpa [componentPresentation] using h₁.trans h₂

theorem componentPresentation_count_lt (D : RankedDigraph V E G) (N p : ℕ)
    (hSize : Fintype.card V≤N) (hSimple : SimpleArcs D.digraph)
    (hp : Fintype.card V<p) (i : ComponentClass N G) [DecidableEq (ComponentClass N G)] :
    (componentPresentation D N hSize hSimple).count i<p :=
  (List.count_le_length _ _).trans_lt ((componentPresentation_length D N hSize hSimple).trans_lt hp)

end Saf.Scalar
