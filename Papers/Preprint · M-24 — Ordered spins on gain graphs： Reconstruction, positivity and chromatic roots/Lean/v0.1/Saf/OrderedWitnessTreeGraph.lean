import Saf.OrderedTreeSign
import Saf.DualityInclusionExclusion

open scoped BigOperators

namespace Saf.OrderedWitness

abbrev DecoratedVertex (r : ℕ) := Bool ⊕ (Bool × Fin (2*r) × Bool)
abbrev DecoratedEdge (r : ℕ) := Unit ⊕ (Bool × Fin (2*r) × Bool)

/-- The central arc goes from false to true. A false arm enters
the left endpoint and a true arm exits the right endpoint. The
last bit distinguishes the near arm vertex from its leaf. -/
def decoratedTree (G : Type*) [Group G] (r : ℕ) :
    GainDigraph (DecoratedVertex r) (DecoratedEdge r) G where
  tail
    | .inl _ => .inl false
    | .inr (false,i,false) => .inr (false,i,false)
    | .inr (false,i,true) => .inr (false,i,true)
    | .inr (true,_,false) => .inl true
    | .inr (true,i,true) => .inr (true,i,false)
  head
    | .inl _ => .inl true
    | .inr (false,_,false) => .inl false
    | .inr (false,i,true) => .inr (false,i,false)
    | .inr (true,i,false) => .inr (true,i,false)
    | .inr (true,i,true) => .inr (true,i,true)
  gain _ := 1

def decoratedColor : DecoratedVertex r → Bool
  | .inl b => b
  | .inr (b,_,leaf) => if leaf then b else !b

theorem decorated_bipartite (G : Type*) [Group G] (r : ℕ) (a : DecoratedEdge r) :
    decoratedColor ((decoratedTree G r).tail a)≠decoratedColor ((decoratedTree G r).head a) := by
  rcases a with (_|⟨(_|_),i,(_|_)⟩) <;> decide

theorem decorated_order (r : ℕ) :
    Fintype.card (DecoratedVertex r)=8*r+2 ∧ Fintype.card (DecoratedEdge r)=8*r+1 := by
  simp [DecoratedVertex,DecoratedEdge]
  omega

private def decoratedCut (e : DecoratedEdge r) (x : DecoratedVertex r) : Prop :=
  match e,x with
  | .inl _,.inl b => b=true
  | .inl _,.inr (b,_,_) => b=true
  | .inr _,.inl _ => False
  | .inr (b,i,f),.inr (c,j,g) => b=c ∧ i=j ∧ (f=false ∨ g=true)

private theorem decoratedCut_separates (G : Type*) [Group G] (r : ℕ) (e : DecoratedEdge r) :
    ¬ (decoratedCut e ((decoratedTree G r).tail e) ↔ decoratedCut e ((decoratedTree G r).head e)) := by
  rcases e with (_|⟨(_|_),i,(_|_)⟩) <;> simp [decoratedCut,decoratedTree]

private theorem decoratedCut_preserves (G : Type*) [Group G] (r : ℕ) (e f : DecoratedEdge r) (he : f≠e) :
    decoratedCut e ((decoratedTree G r).tail f) ↔ decoratedCut e ((decoratedTree G r).head f) := by
  rcases e with (_|⟨(_|_),i,(_|_)⟩) <;>
    rcases f with (_|⟨(_|_),j,(_|_)⟩) <;>
    simp_all [decoratedCut,decoratedTree,eq_comm]

/-- Each edge of the actual decorated graph separates its own
cut. In particular every edge subset is a spanning forest in
the manuscript's edge-deletion formulation. -/
theorem decorated_subsets_forest (G : Type*) [Group G] (r : ℕ)
    (S : Finset (DecoratedEdge r)) : SpanningForest (decoratedTree G r) S := by
  classical
  let D := decoratedTree G r
  intro e _ h
  have lift {x y : DecoratedVertex r} (h : Relation.EqvGen (selectedEdge D (↑(S.erase e))) x y) :
      decoratedCut e x ↔ decoratedCut e y := by
    induction h with
    | rel x y he =>
      obtain ⟨f,hf,rfl,rfl⟩ := he
      exact decoratedCut_preserves G r e f (Finset.mem_erase.mp hf).1
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact decoratedCut_separates G r e (lift h)

theorem decorated_connected (G : Type*) [Group G] (r : ℕ) : Connected (decoratedTree G r) := by
  let D := decoratedTree G r
  let root : DecoratedVertex r := .inl false
  let rel := (componentSetoid D Set.univ).r
  have step (e : DecoratedEdge r) : rel (D.tail e) (D.head e) :=
    Relation.EqvGen.rel _ _ ⟨e,Set.mem_univ _,rfl,rfl⟩
  have symm {x y : DecoratedVertex r} : rel x y → rel y x :=
    (componentSetoid D Set.univ).iseqv.symm
  have trans {x y z : DecoratedVertex r} : rel x y → rel y z → rel x z :=
    (componentSetoid D Set.univ).iseqv.trans
  have hBase : rel root (.inl true) := step (.inl ())
  have reach (x : DecoratedVertex r) : rel root x := by
    rcases x with ((_|_)|⟨(_|_),i,(_|_)⟩)
    · exact (componentSetoid D Set.univ).iseqv.refl _
    · exact hBase
    · exact symm (step (.inr (false,i,false)))
    · exact trans (symm (step (.inr (false,i,false)))) (symm (step (.inr (false,i,true))))
    · exact trans hBase (step (.inr (true,i,false)))
    · exact trans (trans hBase (step (.inr (true,i,false)))) (step (.inr (true,i,true)))
  intro x y
  exact trans (symm (reach x)) (reach y)

theorem decorated_no_alternate_path (G : Type*) [Group G] (r : ℕ) (e : DecoratedEdge r) :
    ¬ (componentSetoid (decoratedTree G r) (↑((Finset.univ : Finset (DecoratedEdge r)).erase e))).r
      ((decoratedTree G r).tail e) ((decoratedTree G r).head e) :=
  decorated_subsets_forest G r Finset.univ e (Finset.mem_univ e)

end Saf.OrderedWitness
