import EqualBOrientations.PartitionIdentities

namespace EqualBOrientations

open Finset
open scoped BigOperators

section Absorption

variable {V W C Q A : Type*} [Fintype V] [CommSemiring A]

/-- Outside arcs of an entire vertex class contribute to one new weight
at each color. This handles both incoming and outgoing cut arcs. -/
def absorbColorWeight (x : Q → A) (M : Q → Q → A) (g : W → Q)
    (incoming outgoing : C → Finset W) (s : C) (d : Q) : A :=
  x d * (∏ w ∈ incoming s, M (g w) d) * (∏ w ∈ outgoing s, M d (g w))

theorem absorb_boundary (x : Q → A) (M : Q → Q → A) (g : W → Q)
    (incoming outgoing : C → Finset W) (classOf : V → C) (f : V → Q) :
    (∏ v, x (f v)) *
      (∏ v, ∏ w ∈ incoming (classOf v), M (g w) (f v)) *
      (∏ v, ∏ w ∈ outgoing (classOf v), M (f v) (g w)) =
    ∏ v, absorbColorWeight x M g incoming outgoing (classOf v) (f v) := by
  simp only [absorbColorWeight, prod_mul_distrib]

end Absorption

section Reversals

variable {I A : Type*} [Fintype I] [DecidableEq I]

private theorem update_agrees (σ τ : I → Bool) (i : I) :
    Function.update σ i (τ i) = fun j => if j = i then τ j else σ j := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h, Function.update_of_ne]

/-- Independent reversals follow from an identity for each single change,
even when the outside parameters vary with the other choices. -/
theorem independent_reversals (F : (I → Bool) → A)
    (single : ∀ i σ, F (Function.update σ i true) = F (Function.update σ i false))
    (σ τ : I → Bool) : F σ = F τ := by
  classical
  let choose (s : Finset I) (j : I) := if j ∈ s then τ j else σ j
  have one (v : I → Bool) (i : I) (b : Bool) : F (Function.update v i b) = F v := by
    have same : Function.update v i (v i) = v := by
      funext j
      by_cases h : j = i
      · subst j
        simp
      · simp [h, Function.update_of_ne]
    have hs := single i v
    calc
      _ = F (Function.update v i (v i)) := by
        cases b <;> cases v i <;> first | rfl | exact hs | exact hs.symm
      _ = F v := congrArg F same
  have all (s : Finset I) : F (choose s) = F σ := by
    induction s using Finset.induction_on with
    | empty => simp [choose]
    | @insert i s hi ih =>
        have he : choose (insert i s) = Function.update (choose s) i (τ i) := by
          rw [update_agrees]
          funext j
          by_cases h : j = i
          · subst j
            simp [choose]
          · simp [choose, h]
        rw [he, one, ih]
  simpa [choose] using (all univ).symm

end Reversals

section ConditionalSums

variable {I G Q A : Type*} [Fintype I] [DecidableEq I] [Fintype G]
  [Fintype Q] [CommSemiring A]

/-- A conditional partition sum of the actual gadget at one block,
with arbitrary outside boundary weights on the three vertex classes. -/
def conditionedBlockTotal (M : Q → Q → A) (outside : G → A)
    (U C L : G → Q → A) (d : Bool) : A :=
  ∑ g, outside g * withTerminalArc M (U g) (C g) (L g) d

theorem conditioned_block_flip (M : Q → Q → A) (outside : G → A)
    (U C L : G → Q → A)
    (localEq : ∀ u c l, withTerminalArc M u c l true = withTerminalArc M u c l false) :
    conditionedBlockTotal M outside U C L true =
      conditionedBlockTotal M outside U C L false := by
  unfold conditionedBlockTotal
  exact sum_congr rfl fun g _ => congrArg (outside g * ·) (localEq _ _ _)

/-- If the cross edges of every block are constant on each class,
fixing the exterior colors gives a conditional sum of this form.
Changing any set of terminal edges then leaves the full sum unchanged. -/
theorem dense_partition_invariant (M : Q → Q → A)
    (Z : (I → Bool) → A)
    (outside : I → (I → Bool) → G → A)
    (U C L : I → (I → Bool) → G → Q → A)
    (slice : ∀ i d b, Z (Function.update d i b) =
      conditionedBlockTotal M (outside i d) (U i d) (C i d) (L i d) b)
    (localEq : ∀ u c l, withTerminalArc M u c l true = withTerminalArc M u c l false)
    (d e : I → Bool) : Z d = Z e := by
  apply independent_reversals Z _ d e
  intro i σ
  rw [slice, slice]
  exact conditioned_block_flip M _ _ _ _ localEq

end ConditionalSums
end EqualBOrientations
