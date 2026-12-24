import EqualBOrientations.DenseGraph

namespace EqualBOrientations

open Finset
open scoped BigOperators

def pairVertex (v : FrameSink) : GadgetVertex := .inl (.inr v)

/-- The underlying graph of T before adjoining the terminal edge. -/
def stubAdj (x y : GadgetVertex) : Bool :=
  match x, y with
  | .inr _, .inr _ => false
  | _, _ => gadgetArc true x y || gadgetArc true y x

def stubDegree (x : GadgetVertex) : ℕ :=
  ∑ y : GadgetVertex, if stubAdj x y then 1 else 0

def degreeThreeNeighbors (x : GadgetVertex) : ℕ :=
  ∑ y : GadgetVertex, if stubAdj x y = true ∧ stubDegree y = 3 then 1 else 0

theorem degree_preserved (e : Equiv.Perm GadgetVertex)
    (h : ∀ x y, stubAdj (e x) (e y) = stubAdj x y) (x : GadgetVertex) :
    stubDegree (e x) = stubDegree x := by
  unfold stubDegree
  apply Fintype.sum_equiv e.symm
  intro y
  have he := h x (e.symm y)
  simpa only [e.apply_symm_apply, he]

theorem degreeThree_preserved (e : Equiv.Perm GadgetVertex)
    (h : ∀ x y, stubAdj (e x) (e y) = stubAdj x y) (x : GadgetVertex) :
    degreeThreeNeighbors (e x) = degreeThreeNeighbors x := by
  unfold degreeThreeNeighbors
  apply Fintype.sum_equiv e.symm
  intro y
  have he := h x (e.symm y)
  have hd := degree_preserved e h (e.symm y)
  rw [e.apply_symm_apply] at he hd
  rw [he, hd]

private theorem degree_two_terminals :
    ∀ x : GadgetVertex, stubDegree x = 2 → ∃ b : Bool, x = terminal b := by
  decide

private theorem terminal_degree (b : Bool) : stubDegree (terminal b) = 2 := by
  revert b
  decide

private theorem root_invariant :
    ∀ x : GadgetVertex, (stubDegree x ≥ 6 ∧ degreeThreeNeighbors x = 3) ↔ isRoot x = true := by
  decide

private theorem auxiliary_invariant :
    ∀ x : GadgetVertex,
      (stubDegree x = 6 ∧ degreeThreeNeighbors x = 2) ↔ isAuxiliary x = true := by
  decide

def candidateRoots (flip : Bool) (r : Fin 4) : Fin 4 := if flip then swapBits r else r

private theorem root_signature :
    ∀ (flip : Bool) (r : Fin 4) (v : GadgetVertex),
      isRoot v = true →
      stubAdj v (terminal flip) = stubAdj (rootVertex r) (terminal false) →
      stubAdj v (terminal (!flip)) = stubAdj (rootVertex r) (terminal true) →
      v = rootVertex (candidateRoots flip r) := by
  decide

private theorem pair_signature :
    ∀ (flip : Bool) (p : FrameSink) (v : GadgetVertex),
      stubDegree v = stubDegree (pairVertex p) →
      (∀ r : Fin 4, stubAdj v (rootVertex (candidateRoots flip r)) =
        stubAdj (pairVertex p) (rootVertex r)) →
      v = pairVertex (frameSinkMap (candidateRoots flip) p) := by
  decide

private theorem auxiliary_signature :
    ∀ (flip : Bool) (c : Fin 3) (v : GadgetVertex),
      isAuxiliary v = true →
      (∀ p : Fin 6,
        stubAdj v (pairVertex (frameSinkMap (candidateRoots flip) (.inl p))) =
          stubAdj (auxiliaryVertex c) (pairVertex (.inl p))) →
      v = auxiliaryVertex (matchingMap (candidateRoots flip) c) := by
  decide

private theorem identity_signatures :
    (∀ r : Fin 4, candidateRoots false r = r) ∧
    (∀ p : FrameSink, frameSinkMap (candidateRoots false) p = p) ∧
    (∀ c : Fin 3, matchingMap (candidateRoots false) c = c) := by
  decide

private theorem odd_candidate_fails :
    stubAdj (auxiliaryVertex (matchingMap (candidateRoots true) 1))
        (pairVertex (frameSinkMap (candidateRoots true) (.inr 0))) ≠
      stubAdj (auxiliaryVertex 1) (pairVertex (.inr 0)) := by
  decide

/-- The underlying graph of T has no nonidentity automorphism. Degree
and degree-three neighborhoods recover the vertex classes. The two
terminal neighborhoods then fix all roots up to the forbidden swap. -/
theorem stub_rigid (e : Equiv.Perm GadgetVertex)
    (h : ∀ x y, stubAdj (e x) (e y) = stubAdj x y) : ∀ x, e x = x := by
  obtain ⟨flip, hf⟩ := degree_two_terminals (e (terminal false))
    ((degree_preserved e h _).trans (terminal_degree false))
  obtain ⟨b, hb⟩ := degree_two_terminals (e (terminal true))
    ((degree_preserved e h _).trans (terminal_degree true))
  have hnot : b ≠ flip := by
    intro he
    apply (by decide : terminal true ≠ terminal false)
    exact e.injective (hb.trans ((congrArg terminal he).trans hf.symm))
  have ht : e (terminal true) = terminal (!flip) := by
    have he : b = !flip := by cases b <;> cases flip <;> simp_all
    rw [hb, he]
  have roots (r : Fin 4) : e (rootVertex r) = rootVertex (candidateRoots flip r) := by
    apply root_signature flip r
    · apply (root_invariant _).mp
      rw [degree_preserved e h, degreeThree_preserved e h]
      exact (root_invariant _).mpr rfl
    · rw [← hf, h]
    · rw [← ht, h]
  have pairs (p : FrameSink) :
      e (pairVertex p) = pairVertex (frameSinkMap (candidateRoots flip) p) := by
    apply pair_signature flip p
    · exact degree_preserved e h _
    · intro r
      rw [← roots, h]
  have aux (c : Fin 3) :
      e (auxiliaryVertex c) = auxiliaryVertex (matchingMap (candidateRoots flip) c) := by
    apply auxiliary_signature flip c
    · apply (auxiliary_invariant _).mp
      rw [degree_preserved e h, degreeThree_preserved e h]
      exact (auxiliary_invariant _).mpr rfl
    · intro p
      rw [← pairs, h]
  cases flip with
  | false =>
      intro x
      rcases x with ((r | c) | p) | b
      · exact (roots r).trans (congrArg rootVertex (identity_signatures.1 r))
      · exact (aux c).trans (congrArg auxiliaryVertex (identity_signatures.2.2 c))
      · exact (pairs p).trans (congrArg pairVertex (identity_signatures.2.1 p))
      · cases b
        · exact hf
        · exact ht
  | true =>
      exfalso
      apply odd_candidate_fails
      simpa only [aux, pairs] using h (auxiliaryVertex 1) (pairVertex (.inr 0))

def gadgetAdj (x y : GadgetVertex) : Bool := gadgetArc true x y || gadgetArc true y x

def gadgetDegree (x : GadgetVertex) : ℕ :=
  ∑ y : GadgetVertex, if gadgetAdj x y then 1 else 0

private theorem recover_stub :
    ∀ x y : GadgetVertex, stubAdj x y =
      (gadgetAdj x y && !decide (gadgetDegree x ≤ 4 ∧ gadgetDegree y ≤ 4)) := by
  decide

theorem gadget_rigid (e : Equiv.Perm GadgetVertex)
    (h : ∀ x y, gadgetAdj (e x) (e y) = gadgetAdj x y) : ∀ x, e x = x := by
  have hd (x : GadgetVertex) : gadgetDegree (e x) = gadgetDegree x := by
    unfold gadgetDegree
    apply Fintype.sum_equiv e.symm
    intro y
    have he := h x (e.symm y)
    rw [e.apply_symm_apply] at he
    rw [he]
  apply stub_rigid e
  intro x y
  simp only [recover_stub, hd, h]

theorem gadget_underlying (d : Bool) (x y : GadgetVertex) :
    (gadgetArc d x y || gadgetArc d y x) = gadgetAdj x y := by
  revert d x y
  decide

/-- Rigidity distinguishes both orientations, even against their reverses.
The two orientations disagree on the terminal edge, while they keep
the direction of each frame arc. -/
theorem gadget_not_iso (d : Bool) (e : Equiv.Perm GadgetVertex) :
    (¬ ∀ x y, gadgetArc d (e x) (e y) = gadgetArc (!d) x y) ∧
    (∀ d', ¬ ∀ x y, gadgetArc d (e x) (e y) = gadgetArc d' y x) := by
  constructor
  · intro h
    have hund (x y) : gadgetAdj (e x) (e y) = gadgetAdj x y := by
      rw [← gadget_underlying d (e x) (e y), h, h, gadget_underlying]
    have fix := gadget_rigid e hund
    have he := h (terminal false) (terminal true)
    rw [fix, fix] at he
    cases d <;> simp [gadgetArc, terminal, tailTerminal, headTerminal] at he
  · intro d' h
    have hund (x y) : gadgetAdj (e x) (e y) = gadgetAdj x y := by
      rw [← gadget_underlying d (e x) (e y), h, h, Bool.or_comm, gadget_underlying]
    have fix := gadget_rigid e hund
    have he := h (rootVertex 0) (pairVertex (.inl 0))
    rw [fix, fix] at he
    simp [rootVertex, pairVertex, gadgetArc, frameArc, firstRoot] at he

end EqualBOrientations
