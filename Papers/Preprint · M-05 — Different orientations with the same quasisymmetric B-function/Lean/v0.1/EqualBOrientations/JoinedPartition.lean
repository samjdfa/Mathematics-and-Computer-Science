import EqualBOrientations.AugmentedRigidity

namespace EqualBOrientations

open Finset
open scoped BigOperators

noncomputable section
open scoped Classical

variable {Q A : Type*} [Fintype Q] [CommSemiring A]

def separatedWeight (u v : Q → A) (source : Bool) : Q → A :=
  if source then u else v

private theorem stub_arc_product (M : Q → Q → A) (f : GadgetVertex → Q) :
    (∏ x : GadgetVertex, ∏ y : GadgetVertex, if stubArc x y then M (f x) (f y) else 1) =
      (∏ x : FrameSource, ∏ y : FrameSink,
        if frameArc x y then M (f (.inl (.inl x))) (f (.inl (.inr y))) else 1) *
      terminalWeight M (f (terminal false)) (f (terminal true)) (fun x => f (rootVertex x)) := by
  have hframe (x : FrameSource) (y : FrameSink) :
      stubArc (.inl (.inl x)) (.inl (.inr y)) = frameArc x y := rfl
  have hterm (x : FrameSource) (b : Bool) :
      stubArc (.inl (.inl x)) (.inr b) = gadgetArc true (.inl (.inl x)) (.inr b) := rfl
  have hroot :
      (∏ x : FrameSource, ∏ b : Bool, if stubArc (.inl (.inl x)) (.inr b) then
        M (f (.inl (.inl x))) (f (.inr b)) else 1) =
        terminalWeight M (f (terminal false)) (f (terminal true)) (fun x => f (rootVertex x)) := by
    rw [Fintype.prod_sum_type]
    have hn (x : Fin 3) (b : Bool) : stubArc (.inl (.inl (.inr x))) (.inr b) = false := by
      cases b <;> rfl
    simp only [hn, if_false, prod_const_one, mul_one, hterm]
    exact root_to_terminals_product M f true
  have sink (x : FrameSink) (y : GadgetVertex) : stubArc (.inl (.inr x)) y = false := by
    rcases y with (_ | _) | _ <;> rfl
  have noReturn (b : Bool) (y : GadgetVertex) : stubArc (.inr b) y = false := by
    rcases y with (_ | _) | _ <;> rfl
  simp only [GadgetVertex, Fintype.prod_sum_type, hframe, sink, noReturn, if_false,
    prod_const_one, one_mul, mul_one, prod_mul_distrib]
  rw [hroot]
  rfl

private theorem stub_weight_frame (M : Q → Q → A) (u v : Q → A) (f : GadgetVertex → Q) :
    (∏ x, separatedWeight u v (stubSource x) (f x)) *
      (∏ x, ∏ y, if stubArc x y then M (f x) (f y) else 1) =
      conditionedWeight M u u v (gadgetColorEquiv f).1.1 (gadgetColorEquiv f).1.2
        (gadgetColorEquiv f).2 := by
  have hv (x : GadgetVertex) : separatedWeight u v (stubSource x) = classWeight u u v x := by
    rcases x with ((_ | _) | _) | _ <;> rfl
  simp_rw [hv, vertex_product_frame, stub_arc_product]
  unfold conditionedWeight frameWeight
  change _ = _ * _ * v (f (terminal false)) * v (f (terminal true))
  ac_rfl

def flipHalf (x : JoinedVertex) : JoinedVertex := (!x.1, x.2)

def joinedRenamedReverse (x y : JoinedVertex) : Bool :=
  joinedArc (flipHalf y) (flipHalf x)

def joinTerminalFactor (M : Q → Q → A) (send receive : GadgetVertex → Q) (rev : Bool) : A :=
  M (send (terminal false)) (receive (terminal false)) *
  M (send (terminal true)) (receive (terminal true)) *
    (if rev then M (send (terminal false)) (receive (terminal true))
      else M (send (terminal true)) (receive (terminal false)))

private theorem join_cross_factors (M : Q → Q → A) (send receive : GadgetVertex → Q)
    (rev : Bool) :
    (∏ x : GadgetVertex, ∏ y : GadgetVertex,
      if (if rev then joinedRenamedReverse else joinedArc) (false, x) (true, y)
      then M (send x) (receive y) else 1) =
      joinTerminalFactor M send receive rev := by
  simp only [GadgetVertex, Fintype.prod_sum_type, Fintype.prod_bool, joinedRenamedReverse,
    flipHalf, joinedArc, Prod.fst, Prod.snd, terminal]
  cases rev <;> simp [joinTerminalFactor, terminal] <;> ac_rfl

private theorem joined_fixed_colors (M : Q → Q → A) (u v : Q → A)
    (send receive : GadgetVertex → Q) (rev : Bool) :
    let f : JoinedVertex → Q := fun x => if x.1 then receive x.2 else send x.2
    ((∏ x, separatedWeight u v (joinedSource x) (f x)) *
      ∏ x, ∏ y, if (if rev then joinedRenamedReverse else joinedArc) x y then M (f x) (f y) else 1) =
      conditionedWeight (fun c d => M d c) v v u
        (gadgetColorEquiv send).1.1 (gadgetColorEquiv send).1.2 (gadgetColorEquiv send).2 *
      conditionedWeight M u u v
        (gadgetColorEquiv receive).1.1 (gadgetColorEquiv receive).1.2 (gadgetColorEquiv receive).2 *
      joinTerminalFactor M send receive rev := by
  intro f
  have hnone (x y : GadgetVertex) :
      (if rev then joinedRenamedReverse else joinedArc) (true, x) (false, y) = false := by
    cases rev <;> rfl
  have hsend (x y : GadgetVertex) :
      (if rev then joinedRenamedReverse else joinedArc) (false, x) (false, y) = stubArc y x := by
    cases rev <;> rfl
  have hreceive (x y : GadgetVertex) :
      (if rev then joinedRenamedReverse else joinedArc) (true, x) (true, y) = stubArc x y := by
    cases rev <;> rfl
  have hWeights (x : GadgetVertex) :
      separatedWeight u v (joinedSource (false, x)) =
        separatedWeight v u (stubSource x) := by
    unfold joinedSource separatedWeight
    cases stubSource x <;> rfl
  have transposeProduct :
      (∏ x : GadgetVertex, ∏ y : GadgetVertex,
        if stubArc y x then M (send x) (send y) else 1) =
      ∏ x : GadgetVertex, ∏ y : GadgetVertex,
        if stubArc x y then M (send y) (send x) else 1 := prod_comm
  rw [← stub_weight_frame (fun c d => M d c) v u send,
    ← stub_weight_frame M u v receive]
  simp only [JoinedVertex, Fintype.prod_prod_type, Fintype.prod_bool, prod_mul_distrib,
    hnone, hsend, hreceive, hWeights, f, if_false, if_true, prod_const_one, mul_one,
    one_mul]
  rw [join_cross_factors, transposeProduct]
  ac_rfl

private def splitJoinedColor : (JoinedVertex → Q) ≃ (GadgetVertex → Q) × (GadgetVertex → Q) where
  toFun f := (fun x => f (false, x), fun x => f (true, x))
  invFun f x := if x.1 then f.2 x.2 else f.1 x.2
  left_inv f := by funext x; rcases x with ⟨b, x⟩; cases b <;> rfl
  right_inv f := by rcases f with ⟨g, h⟩; rfl

def matrixJoinedContribution (M : Q → Q → A) (u v : Q → A) (rev : Bool) : A :=
  ∑ p : (Q × Q) × (Q × Q),
    conditionedSum M u u v p.1.1 p.1.2 *
      conditionedSum (fun c d => M d c) v v u p.2.1 p.2.2 *
      M p.2.1 p.1.1 * M p.2.2 p.1.2 *
      (if rev then M p.2.1 p.1.2 else M p.2.2 p.1.1)

/-- Eliminate the two halves independently for an arbitrary arc matrix. -/
theorem matrix_joined_partition_expansion (M : Q → Q → A) (u v : Q → A) (rev : Bool) :
    colorPartition (if rev then joinedRenamedReverse else joinedArc)
      M (fun x => separatedWeight u v (joinedSource x)) =
      matrixJoinedContribution M u v rev := by
  let term (s t : GadgetVertex → Q) :=
    conditionedWeight (fun c d => M d c) v v u
      (gadgetColorEquiv s).1.1 (gadgetColorEquiv s).1.2 (gadgetColorEquiv s).2 *
    conditionedWeight M u u v
      (gadgetColorEquiv t).1.1 (gadgetColorEquiv t).1.2 (gadgetColorEquiv t).2 *
    joinTerminalFactor M s t rev
  have first :
      colorPartition (if rev then joinedRenamedReverse else joinedArc) M
        (fun x => separatedWeight u v (joinedSource x)) =
        ∑ p : (GadgetVertex → Q) × (GadgetVertex → Q), term p.1 p.2 := by
    unfold colorPartition
    apply Fintype.sum_equiv splitJoinedColor
    intro f
    have he :
        (fun x : JoinedVertex => if x.1 then (splitJoinedColor f).2 x.2
          else (splitJoinedColor f).1 x.2) = f := splitJoinedColor.left_inv f
    simpa [term, he] using joined_fixed_colors M u v (splitJoinedColor f).1 (splitJoinedColor f).2 rev
  rw [first]
  let reindex := Equiv.prodCongr gadgetColorEquiv gadgetColorEquiv
  let part (p : ((Q × Q) × FrameColoring Q) × ((Q × Q) × FrameColoring Q)) :=
    conditionedWeight M u u v p.2.1.1 p.2.1.2 p.2.2 *
      conditionedWeight (fun c d => M d c) v v u p.1.1.1 p.1.1.2 p.1.2 *
      M p.1.1.1 p.2.1.1 * M p.1.1.2 p.2.1.2 *
        (if rev then M p.1.1.1 p.2.1.2 else M p.1.1.2 p.2.1.1)
  have second : (∑ p : (GadgetVertex → Q) × (GadgetVertex → Q), term p.1 p.2) =
      ∑ p, part p := by
    apply Fintype.sum_equiv reindex
    intro p
    simp only [part, term, joinTerminalFactor, reindex, Equiv.prodCongr_apply, gadgetColorEquiv]
    ac_rfl
  rw [second]
  let split :
      (((Q × Q) × FrameColoring Q) × ((Q × Q) × FrameColoring Q)) ≃
        ((Q × Q) × (Q × Q)) × (FrameColoring Q × FrameColoring Q) :=
    { toFun := fun p => ((p.2.1, p.1.1), (p.2.2, p.1.2))
      invFun := fun p => ((p.1.2, p.2.2), (p.1.1, p.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp split.symm part, Fintype.sum_prod_type]
  unfold matrixJoinedContribution
  apply sum_congr rfl
  intro p _
  unfold conditionedSum
  simp only [part, split]
  rw [Fintype.sum_prod_type]
  simp only [mul_sum, sum_mul]

variable [LinearOrder Q]

theorem joined_partition_expansion (y z : A) (u v : Q → A) (rev : Bool) :
    colorPartition (if rev then joinedRenamedReverse else joinedArc)
      (comparisonWeight y z) (fun x => separatedWeight u v (joinedSource x)) =
      joinedContribution y z u v rev := by
  simpa [matrixJoinedContribution, joinedContribution, receiving, sending] using
    matrix_joined_partition_expansion (comparisonWeight y z) u v rev

theorem joined_separated_opposite (y z : A) (u v : Q → A) :
    colorPartition joinedArc (comparisonWeight y z) (fun x => separatedWeight u v (joinedSource x)) =
      colorPartition joinedRenamedReverse (comparisonWeight y z)
        (fun x => separatedWeight u v (joinedSource x)) := by
  have h₁ := joined_partition_expansion y z u v false
  have h₂ := joined_partition_expansion y z u v true
  simp only [if_true, Bool.false_eq_true, if_false] at h₁ h₂
  rw [h₁, h₂]
  unfold joinedContribution
  simpa using opposite_join_equality y z u v

end
end EqualBOrientations
