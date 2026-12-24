import EqualBOrientations.ColorSlices

namespace EqualBOrientations

open Finset
open scoped BigOperators

section

variable {Q A : Type*} [Fintype Q] [CommSemiring A]

def classWeight (U C L : Q → A) (v : GadgetVertex) : Q → A :=
  match v with
  | .inl (.inl (.inl _)) => U
  | .inl (.inl (.inr _)) => C
  | _ => L

def gadgetColorEquiv :
    (GadgetVertex → Q) ≃ (Q × Q) × FrameColoring Q where
  toFun f := ((f (terminal false), f (terminal true)),
    (fun x => f (.inl (.inl x))), fun y => f (.inl (.inr y)))
  invFun g
    | .inl (.inl x) => g.2.1 x
    | .inl (.inr y) => g.2.2 y
    | .inr false => g.1.1
    | .inr true => g.1.2
  left_inv f := by
    funext z
    rcases z with (x | y) | b
    · rfl
    · rfl
    · cases b <;> rfl
  right_inv g := by rcases g with ⟨⟨s, t⟩, u, v⟩; rfl

theorem vertex_product_frame (U C L : Q → A) (f : GadgetVertex → Q) :
    (∏ x, classWeight U C L x (f x)) =
      (∏ x : FrameSource, sourceWeight U C x (f (.inl (.inl x)))) *
        (∏ y : FrameSink, L (f (.inl (.inr y)))) * L (f (terminal false)) * L (f (terminal true)) := by
  simp only [GadgetVertex, Fintype.prod_sum_type, Fintype.prod_bool, terminal]
  have he (x : FrameSource) : classWeight U C L (.inl (.inl x)) = sourceWeight U C x := by
    cases x <;> rfl
  simp only [he, classWeight]
  ac_rfl

theorem root_to_terminals_product (M : Q → Q → A) (f : GadgetVertex → Q)
    (d : Bool) :
    (∏ x : Fin 4, ∏ b : Bool, if gadgetArc d (rootVertex x) (terminal b) then
        M (f (rootVertex x)) (f (terminal b)) else 1) =
      terminalWeight M (f (terminal false)) (f (terminal true)) (fun x => f (rootVertex x)) := by
  simp [Fin.prod_univ_succ, Fintype.prod_bool, gadgetArc, rootVertex, terminal, terminalWeight]
  ac_rfl

theorem frame_arcs_product (M : Q → Q → A) (f : GadgetVertex → Q) (d : Bool) :
    (∏ x : GadgetVertex, ∏ y : GadgetVertex, if gadgetArc d x y then M (f x) (f y) else 1) =
      (∏ x : FrameSource, ∏ y : FrameSink,
        if frameArc x y then M (f (.inl (.inl x))) (f (.inl (.inr y))) else 1) *
      terminalWeight M (f (terminal false)) (f (terminal true)) (fun x => f (rootVertex x)) *
      (if d then M (f (terminal false)) (f (terminal true))
        else M (f (terminal true)) (f (terminal false))) := by
  have frameSource (x : FrameSource) (y : FrameSink) :
      gadgetArc d (.inl (.inl x)) (.inl (.inr y)) = frameArc x y := rfl
  have rightSource (x y : FrameSource) :
      gadgetArc d (.inl (.inl x)) (.inl (.inl y)) = false := by cases x <;> cases y <;> rfl
  have auxTerm (x : Fin 3) (b : Bool) :
      gadgetArc d (.inl (.inl (.inr x))) (.inr b) = false := by cases b <;> rfl
  have sinkNoOut (x : FrameSink) (y : GadgetVertex) :
      gadgetArc d (.inl (.inr x)) y = false := by rcases y with (_ | _) | _ <;> rfl
  have termToFrame (b : Bool) (x : FrameSource ⊕ FrameSink) :
      gadgetArc d (.inr b) (.inl x) = false := by cases x <;> rfl
  have hroot :
      (∏ x : FrameSource, ∏ b : Bool, if gadgetArc d (.inl (.inl x)) (.inr b) then
        M (f (.inl (.inl x))) (f (.inr b)) else 1) =
        terminalWeight M (f (terminal false)) (f (terminal true)) (fun x => f (rootVertex x)) := by
    rw [Fintype.prod_sum_type]
    simp only [auxTerm, if_false, prod_const_one, mul_one]
    exact root_to_terminals_product M f d
  have hterm :
      (∏ a : Bool, ∏ b : Bool, if gadgetArc d (.inr a) (.inr b) then
        M (f (.inr a)) (f (.inr b)) else 1) =
        if d then M (f (terminal false)) (f (terminal true))
          else M (f (terminal true)) (f (terminal false)) := by
    cases d <;> simp [Fintype.prod_bool, gadgetArc, tailTerminal, headTerminal, terminal]
  simp only [GadgetVertex, Fintype.prod_sum_type, rightSource, frameSource, sinkNoOut,
    termToFrame, if_false, prod_const_one, one_mul, mul_one, prod_mul_distrib]
  rw [hroot, hterm]

/-- The partition sum of the actual oriented gadget, with all 47 arcs,
is the conditioned sum with the extra directed terminal factor. -/
theorem gadget_partition_eq (d : Bool) (M : Q → Q → A) (U C L : Q → A) :
    colorPartition (gadgetArc d) M (classWeight U C L) =
      withTerminalArc M U C L d := by
  unfold colorPartition withTerminalArc conditionedSum
  simp only [mul_sum, ← Fintype.sum_prod_type]
  apply Fintype.sum_equiv gadgetColorEquiv
  intro f
  rw [vertex_product_frame, frame_arcs_product]
  unfold conditionedWeight frameWeight
  change _ =
    ((∏ x : FrameSource, sourceWeight U C x (f (.inl (.inl x)))) *
      (∏ y : FrameSink, L (f (.inl (.inr y)))) *
      (∏ x : FrameSource, ∏ y : FrameSink,
        if frameArc x y then M (f (.inl (.inl x))) (f (.inl (.inr y))) else 1) *
      terminalWeight M (f (terminal false)) (f (terminal true)) (fun x => f (rootVertex x)) *
      L (f (terminal false)) * L (f (terminal true))) *
      (if d then M (f (terminal false)) (f (terminal true)) else M (f (terminal true)) (f (terminal false)))
  ac_rfl

end
end EqualBOrientations
