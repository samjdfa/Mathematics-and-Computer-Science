import Saf.ScalarTargetSize
import Saf.ScalarIsolates

open scoped BigOperators

namespace Saf.Scalar

variable {V E V' E' G A : Type*} [Group G]

structure SwitchingIso (D : GainDigraph V E G) (D' : GainDigraph V' E' G) where
  vertices : V ≃ V'
  arcs : E ≃ E'
  switch : V → G
  tail_eq : ∀ e, D'.tail (arcs e)=vertices (D.tail e)
  head_eq : ∀ e, D'.head (arcs e)=vertices (D.head e)
  gain_eq : ∀ e, D'.gain (arcs e)=(switch (D.tail e))⁻¹*D.gain e*switch (D.head e)

/-- The exact map between assignment sets used by switching
invariance, with the vertex permutation and the right action
both applied at their original labelled vertex. -/
def SwitchingIso.assignments {D : GainDigraph V E G} {D' : GainDigraph V' E' G}
    (h : SwitchingIso D D') [PartialOrder A] (B : RightAction G A) :
    (V → A) ≃ (V' → A) where
  toFun f y := B.act (f (h.vertices.symm y)) (h.switch (h.vertices.symm y))
  invFun f x := B.act (f (h.vertices x)) (h.switch x)⁻¹
  left_inv f := by
    funext x
    simp [← B.act_mul,B.act_one]
  right_inv f := by
    funext x
    simp [← B.act_mul,B.act_one]

theorem SwitchingIso.assignments_tail_arc {D : GainDigraph V E G} {D' : GainDigraph V' E' G}
    (h : SwitchingIso D D') [PartialOrder A] (B : RightAction G A)
    (f : V → A) (e : E) :
    B.act (h.assignments B f (D'.tail (h.arcs e))) (D'.gain (h.arcs e)) =
      B.act (B.act (f (D.tail e)) (D.gain e)) (h.switch (D.head e)) := by
  rw [h.tail_eq,h.gain_eq]
  simp [assignments,← B.act_mul,mul_assoc]

theorem SwitchingIso.assignments_head_arc {D : GainDigraph V E G} {D' : GainDigraph V' E' G}
    (h : SwitchingIso D D') [PartialOrder A] (B : RightAction G A)
    (f : V → A) (e : E) :
    h.assignments B f (D'.head (h.arcs e)) = B.act (f (D.head e)) (h.switch (D.head e)) := by
  simp [h.head_eq,assignments]

/-- Switching or directed relabelling preserves the original
positive scalar, including contributions of all marker images. -/
theorem SwitchingIso.scalarInteger_eq
    [PartialOrder A] [Fintype A] [DecidableLE A]
    [Fintype V] [Fintype V'] [Fintype E] [Fintype E']
    {D : GainDigraph V E G} {D' : GainDigraph V' E' G} (h : SwitchingIso D D')
    (B : RightAction G A) {v : Anchors A → ℕ}
    (hv : ∀ a g, v (actedAnchors B a g)=v a) :
    scalarInteger D B hv = scalarInteger D' B hv := by
  classical
  letI : Fintype (V → Marked v) := Fintype.ofFinite _
  letI : Fintype (V' → Marked v) := Fintype.ofFinite _
  letI := markerOrder v
  let C := markerRightAction B v hv
  have hLen (f : V → Marked v) :
      totalLength D B hv f=totalLength D' B hv (h.assignments C f) := by
    unfold totalLength
    apply Fintype.sum_equiv h.arcs
    intro e
    change markedIntervalCount (C.act (f (D.tail e)) (D.gain e)) (f (D.head e)) =
      markedIntervalCount (C.act (h.assignments C f (D'.tail (h.arcs e))) (D'.gain (h.arcs e)))
        (h.assignments C f (D'.head (h.arcs e)))
    rw [h.assignments_tail_arc C,h.assignments_head_arc C]
    exact (invariant_marked_interval B v hv _ _ (h.switch (D.head e))).symm
  unfold scalarInteger
  exact Fintype.sum_equiv (h.assignments C) _ _ (fun f => by rw [hLen])

/-- Factor the original scalar over the actual weak components.
This is the same assignment decomposition used by the decoder,
with the interval exponent factor retained on every arc. -/
theorem scalarInteger_component_product [PartialOrder A] [Fintype A] [DecidableLE A]
    [Fintype V] [Fintype E] (D : GainDigraph V E G)
    (B : RightAction G A) {v : Anchors A → ℕ}
    (hv : ∀ a g, v (actedAnchors B a g)=v a) :
    letI : Fintype (Components D Set.univ) := Fintype.ofFinite _
    letI : ∀ c : Components D Set.univ, Fintype (ComponentArc D c) := fun _ => Fintype.ofFinite _
    letI : ∀ c : Components D Set.univ, Fintype (ComponentVertex D c) := fun _ => Fintype.ofFinite _
    scalarInteger D B hv = ∏ c : Components D Set.univ, scalarInteger (componentDigraph D c) B hv := by
  classical
  letI : Fintype (Components D Set.univ) := Fintype.ofFinite _
  letI : ∀ c : Components D Set.univ, Fintype (ComponentArc D c) := fun _ => Fintype.ofFinite _
  letI : ∀ c : Components D Set.univ, Fintype (ComponentVertex D c) := fun _ => Fintype.ofFinite _
  letI : Fintype (Marked v) := Fintype.ofFinite _
  letI := markerOrder v
  letI : DecidableLE (Marked v) := Classical.decRel _
  let K (e : E) (x y : Marked v) : ℕ := 2^markedIntervalCount (markedAct B v hv x (D.gain e)) y
  have hExpand (f : V → Marked v) :
      2^totalLength D B hv f = ∏ e, K e (f (D.tail e)) (f (D.head e)) := by
    simp [K,totalLength,Finset.prod_pow_eq_pow_sum]
  have hLocal (c : Components D Set.univ) (f : ComponentVertex D c → Marked v) :
      2^totalLength (componentDigraph D c) B hv f =
        ∏ e : ComponentArc D c, K e.val (f ((componentDigraph D c).tail e))
          (f ((componentDigraph D c).head e)) := by
    simp [K,totalLength,componentDigraph,Finset.prod_pow_eq_pow_sum]
  unfold scalarInteger
  simp_rw [hExpand,hLocal]
  exact component_product D K

/-- The maximal-arc polynomial factors over the same actual weak
components as the original integer scalar. -/
theorem scalarPolynomial_component_product [PartialOrder A] [Fintype A] [DecidableLE A]
    [Fintype V] [Fintype E] (D : GainDigraph V E G)
    (B : RightAction G A) (R : Type*) [CommSemiring R] (w : Anchors A → ℕ) :
    letI : Fintype (Components D Set.univ) := Fintype.ofFinite _
    letI : ∀ c : Components D Set.univ, Fintype (ComponentArc D c) := fun _ => Fintype.ofFinite _
    letI : ∀ c : Components D Set.univ, Fintype (ComponentVertex D c) := fun _ => Fintype.ofFinite _
    scalarPolynomial D B R w = ∏ c : Components D Set.univ,
      scalarPolynomial (componentDigraph D c) B R w := by
  classical
  unfold scalarPolynomial
  exact component_product D (scalarKernel D B (R := R) w)

end Saf.Scalar
