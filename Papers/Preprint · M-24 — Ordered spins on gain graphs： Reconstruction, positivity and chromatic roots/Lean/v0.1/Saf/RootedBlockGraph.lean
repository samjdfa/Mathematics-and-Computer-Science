import Saf.BlockGeometry

open scoped BigOperators

namespace Saf.Articulation

variable (G : Type) [Group G]

structure RootedBlockGraph where
  Vertex : Type
  Edge : Type
  vertFinite : Fintype Vertex
  vertEq : DecidableEq Vertex
  edgeFinite : Fintype Edge
  edgeOrder : LinearOrder Edge
  digraph : GainDigraph Vertex Edge G
  root : Vertex
  rank : Vertex → ℤ
  paint : Vertex → Bool
  connected : Connected digraph
  simple : letI := vertFinite; letI := edgeFinite; Scalar.SimpleArcs digraph
  rising : RisingRank digraph rank
  colored : ProperColor digraph paint
  noAlternate : NoAlternate digraph

variable {G}

instance (D : RootedBlockGraph G) : Fintype D.Vertex := D.vertFinite
instance (D : RootedBlockGraph G) : DecidableEq D.Vertex := D.vertEq
instance (D : RootedBlockGraph G) : Fintype D.Edge := D.edgeFinite
instance (D : RootedBlockGraph G) : LinearOrder D.Edge := D.edgeOrder
instance (D : RootedBlockGraph G) : Nonempty D.Vertex := ⟨D.root⟩

noncomputable def coordinateOrder (A : Type) [Fintype A] : LinearOrder A :=
  LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective

noncomputable def RootedBlockGraph.attach (D : RootedBlockGraph G) (x : D.Vertex)
    (H : RootedBlockGraph G) : RootedBlockGraph G where
  Vertex := Join D.Vertex H.Vertex H.root
  Edge := D.Edge ⊕ H.Edge
  vertFinite := inferInstance
  vertEq := inferInstance
  edgeFinite := inferInstance
  edgeOrder := coordinateOrder _
  digraph := glue x H.root D.digraph H.digraph
  root := .inl D.root
  rank := glueRank x H.root D.rank H.rank
  paint := glueColor x H.root D.paint H.paint
  connected := glue_connected x H.root D.digraph H.digraph D.connected H.connected
  simple := glue_simple x H.root D.digraph H.digraph D.simple H.simple
    (fun e he => (D.rising e).ne he)
  rising := rising_glueRank x H.root D.digraph H.digraph D.rank H.rank D.rising H.rising
  colored := proper_glueColor x H.root D.digraph H.digraph D.paint H.paint D.colored H.colored
  noAlternate := glue_no_alternate x H.root D.digraph H.digraph D.noAlternate H.noAlternate
    D.rank H.rank D.rising H.rising

private theorem unit_step_no_alternate {V E : Type*} (D : GainDigraph V E G) (π : V → ℤ)
    (hπ : ∀ e, π (D.head e)=π (D.tail e)+1) : NoAlternate D := by
  have hLength {a b : V} {g : G} {n : ℕ} (h : GainWalk D Set.univ a b g n) : π b=π a+n := by
    induction h with
    | nil => simp
    | cons e _ _ ih =>
      rw [ih,hπ e]
      push_cast
      ring
  intro e g n hn h
  have he := hLength h
  rw [hπ e] at he
  omega

noncomputable def pointBlock (G : Type) [Group G] : RootedBlockGraph G where
  Vertex := Unit
  Edge := Empty
  vertFinite := inferInstance
  vertEq := inferInstance
  edgeFinite := inferInstance
  edgeOrder := coordinateOrder _
  digraph := ⟨Empty.elim,Empty.elim,Empty.elim⟩
  root := ()
  rank := fun _ => 0
  paint := fun _ => false
  connected := fun x y => by cases x; cases y; exact Relation.EqvGen.refl _
  simple := fun e => e.elim
  rising := fun e => e.elim
  colored := fun e => e.elim
  noAlternate := fun e => e.elim

noncomputable def edgeBlock (G : Type) [Group G] : RootedBlockGraph G where
  Vertex := Bool
  Edge := Unit
  vertFinite := inferInstance
  vertEq := inferInstance
  edgeFinite := inferInstance
  edgeOrder := coordinateOrder _
  digraph := identityEdge G
  root := false
  rank := fun x => if x then 1 else 0
  paint := id
  connected := by
    have h : (componentSetoid (identityEdge G) Set.univ).r false true :=
      Relation.EqvGen.rel _ _ ⟨(),trivial,rfl,rfl⟩
    intro x y
    cases x <;> cases y
    · exact Relation.EqvGen.refl _
    · exact h
    · exact Relation.EqvGen.symm _ _ h
    · exact Relation.EqvGen.refl _
  simple := fun e d _ _ => Subsingleton.elim e d
  rising := fun _ => by simp [identityEdge]
  colored := fun _ => by simp [identityEdge]
  noAlternate := unit_step_no_alternate (identityEdge G) (fun x => if x then 1 else 0)
    (fun _ => by simp [identityEdge])

open Saf.MarkedSquare
open Saf.MarkedSquare.Vertex Saf.MarkedSquare.Edge

noncomputable def squareBlock (g : G) (root : Vertex) : RootedBlockGraph G where
  Vertex := Vertex
  Edge := Edge
  vertFinite := inferInstance
  vertEq := inferInstance
  edgeFinite := inferInstance
  edgeOrder := coordinateOrder _
  digraph := square g
  root := root
  rank := fun v => match v with
    | source => 0 | left | right => 1 | sink => 2
  paint := fun v => match v with
    | source | sink => false | left | right => true
  connected := by
    let S := componentSetoid (square g) Set.univ
    have step (e : Edge) : S.r ((square g).tail e) ((square g).head e) :=
      Relation.EqvGen.rel _ _ ⟨e,trivial,rfl,rfl⟩
    have h (u : Vertex) : S.r source u := by
      cases u
      · exact S.iseqv.refl _
      · exact step a
      · exact step c
      · exact S.iseqv.trans (step a) (step b)
    exact fun u v => S.iseqv.trans (S.iseqv.symm (h u)) (h v)
  simple := by
    intro e d h₁ h₂
    cases e <;> cases d <;> simp_all [square]
  rising := by intro e; cases e <;> norm_num [square]
  colored := by intro e; cases e <;> simp [square]
  noAlternate := unit_step_no_alternate (square g)
    (fun v => match v with | source => 0 | left | right => 1 | sink => 2)
    (fun e => by cases e <;> norm_num [square])

variable {Q : Type} [Fintype Q] [Nonempty Q] [PartialOrder Q]

noncomputable def RootedBlockGraph.value (D : RootedBlockGraph G) (useDijoins : Bool)
    (A : RightAction G Q) (z : ℝ) (s : Q) : ℝ :=
  conditionalValue useDijoins A D.digraph D.root s z

theorem attached_value (D H : RootedBlockGraph G) (x : D.Vertex)
    (useDijoins : Bool) (A : RightAction G Q) (z : ℝ) (s : Q) :
    (D.attach x H).value useDijoins A z s=
      terminalValue useDijoins A D.digraph D.root x s z (H.value useDijoins A z) := by
  unfold RootedBlockGraph.value
  exact conditionalValue_glue_terminal useDijoins A D.root x H.root D.digraph H.digraph s z

theorem attached_root_value (D H : RootedBlockGraph G)
    (useDijoins : Bool) (A : RightAction G Q) (z : ℝ) (s : Q) :
    (D.attach D.root H).value useDijoins A z s=
      D.value useDijoins A z s*H.value useDijoins A z s := by
  unfold RootedBlockGraph.value
  exact conditionalValue_glue useDijoins A D.root H.root D.digraph H.digraph s z

theorem pointBlock_value (useDijoins : Bool) (A : RightAction G Q) (z : ℝ) (s : Q) :
    (pointBlock G).value useDijoins A z s=1 := by
  classical
  have hJ : selections useDijoins (pointBlock G).digraph={∅} := by
    ext J
    have hEmpty : J=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun e _ => e.elim)
    have hD : Dijoin (pointBlock G).digraph ↑J := fun _ h => by
      obtain ⟨e,_⟩ := h.1
      exact e.elim
    simp [selections,hEmpty,hD]
  have hSpin : conditionalSuccessful A (pointBlock G).digraph ∅ () s={fun _ => s} := by
    ext f
    rw [mem_conditional A (pointBlock G).digraph,Finset.mem_singleton]
    simp only [Finset.notMem_empty,false_implies,implies_true,true_and]
    exact ⟨fun h => funext (fun u => by cases u; exact h),fun h => congrFun h ()⟩
  unfold RootedBlockGraph.value conditionalValue
  rw [hJ,Finset.sum_singleton]
  unfold conditionalTerm
  dsimp only
  rw [hSpin,componentsCard_empty]
  simp [pointBlock]

end Saf.Articulation
