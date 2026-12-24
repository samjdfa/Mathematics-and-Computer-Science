import EqualBOrientations.JoinedPartition
import Mathlib.Algebra.MvPolynomial.Basic

namespace EqualBOrientations

open Finset
open scoped BigOperators

noncomputable section
open scoped Classical

variable {Q A : Type*} [Fintype Q] [LinearOrder Q] [CommSemiring A]

def flipAugmented {t : ℕ} : AugmentedVertex t → AugmentedVertex t
  | .inl x => .inl (flipHalf x)
  | .inr x => .inr (!x.1, x.2)

def augmentedWithJoin {t : ℕ} (rev : Bool) (x y : AugmentedVertex t) : Bool :=
  if rev then augmentedArc (flipAugmented y) (flipAugmented x) else augmentedArc x y

private theorem flip_old_source (x : JoinedVertex) : joinedSource (flipHalf x) = !joinedSource x := by
  cases h : x.1 <;> simp [joinedSource, flipHalf, h]

theorem augmented_reverse_form {t : ℕ} (x y : AugmentedVertex t) :
    augmentedWithJoin (t := t) true x y =
      match x, y with
      | .inl a, .inl b => joinedRenamedReverse a b
      | _, _ => augmentedArc x y := by
  rcases x with a | ⟨b, i⟩ <;> rcases y with c | ⟨d, j⟩
  · have h : ∀ a b : JoinedVertex, augmentedArc (t := 0) (.inl a) (.inl b) = joinedArc a b := by decide
    exact h (flipHalf c) (flipHalf a)
  · cases b <;> cases he : joinedSource a <;>
      simp [augmentedWithJoin, augmentedArc, flipAugmented, augmentedAdj, augmentedSource,
        flip_old_source, he]
  · cases b <;> cases he : joinedSource c <;>
      simp [augmentedWithJoin, augmentedArc, flipAugmented, augmentedAdj, augmentedSource,
        flip_old_source, he]
  · cases b <;> cases d <;>
      simp [augmentedWithJoin, augmentedArc, flipAugmented, augmentedAdj, augmentedSource,
        missingNew_symm j i]

private def augmentColors {t : ℕ} :
    (AugmentedVertex t → Q) ≃ ((Fin t → Q) × (Fin t → Q)) × (JoinedVertex → Q) where
  toFun f := ((fun i => f (.inr (true, i)), fun j => f (.inr (false, j))), f ∘ Sum.inl)
  invFun f
    | .inl x => f.2 x
    | .inr (true, i) => f.1.1 i
    | .inr (false, j) => f.1.2 j
  left_inv f := by funext x; rcases x with x | ⟨b, i⟩; rfl; cases b <;> rfl
  right_inv f := by rcases f with ⟨⟨a, b⟩, g⟩; rfl

private theorem augmented_old_arcs {t : ℕ} (rev : Bool) (x y : JoinedVertex) :
    augmentedWithJoin (t := t) rev (.inl x) (.inl y) =
      (if rev then joinedRenamedReverse else joinedArc) x y := by
  cases rev with
  | false =>
      have h : ∀ x y : JoinedVertex, augmentedArc (t := 0) (.inl x) (.inl y) = joinedArc x y := by decide
      exact h x y
  | true => exact augmented_reverse_form _ _

private theorem augmented_new_arcs {t : ℕ} (rev : Bool)
    (x y : Bool × Fin t) :
    augmentedWithJoin rev (.inr x) (.inr y) =
      decide (x.1 = true ∧ y.1 = false ∧ ¬ missingNew x.2 y.2) := by
  have h : augmentedWithJoin rev (.inr x) (.inr y) = augmentedArc (.inr x) (.inr y) := by
    cases rev
    · rfl
    · exact augmented_reverse_form _ _
  rw [h]
  rcases x with ⟨a, i⟩
  rcases y with ⟨b, j⟩
  cases a <;> cases b <;> simp [augmentedArc, augmentedAdj, augmentedSource]

private theorem old_to_new {t : ℕ} (rev : Bool) (x : JoinedVertex) (y : Bool × Fin t) :
    augmentedWithJoin rev (.inl x) (.inr y) = decide (joinedSource x = true ∧ y.1 = false) := by
  have h : augmentedWithJoin rev (.inl x) (.inr y) = augmentedArc (.inl x) (.inr y) := by
    cases rev
    · rfl
    · exact augmented_reverse_form _ _
  rw [h]
  rcases y with ⟨b, j⟩
  cases hx : joinedSource x <;> cases b <;> simp [augmentedArc, augmentedAdj, augmentedSource, hx]

private theorem new_to_old {t : ℕ} (rev : Bool) (x : Bool × Fin t) (y : JoinedVertex) :
    augmentedWithJoin rev (.inr x) (.inl y) = decide (x.1 = true ∧ joinedSource y = false) := by
  have h : augmentedWithJoin rev (.inr x) (.inl y) = augmentedArc (.inr x) (.inl y) := by
    cases rev
    · rfl
    · exact augmented_reverse_form _ _
  rw [h]
  rcases x with ⟨b, j⟩
  cases hy : joinedSource y <;> cases b <;> simp [augmentedArc, augmentedAdj, augmentedSource, hy]

/-- Factor out the actual new vertices' weights. The cross terms
multiply the color weights of the appropriate old side. -/
theorem augmented_partition_expansion (t : ℕ) (y z : A) (u v : Q → A) (rev : Bool) :
    colorPartition (augmentedWithJoin (t := t) rev) (comparisonWeight y z)
      (fun x => separatedWeight u v (augmentedSource x)) = augmentedContribution t y z u v rev := by
  let K := comparisonWeight (Q := Q) y z
  have expand (α β : Fin t → Q) (g : JoinedVertex → Q) :
      let f := (augmentColors (t := t)).symm ((α, β), g)
      (∏ x, separatedWeight u v (augmentedSource x) (f x)) *
        (∏ x, ∏ y, if augmentedWithJoin rev x y then K (f x) (f y) else 1) =
      newContribution y z u v α β *
        ((∏ x, separatedWeight (augmentedSourceWeight y z u β)
            (augmentedSinkWeight y z v α) (joinedSource x) (g x)) *
          ∏ x, ∏ y, if (if rev then joinedRenamedReverse else joinedArc) x y
            then K (g x) (g y) else 1) := by
    intro f
    simp only [AugmentedVertex, Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool,
      prod_mul_distrib, augmented_old_arcs, augmented_new_arcs, old_to_new, new_to_old,
      augmentColors, augmentedSource, separatedWeight, newContribution,
      augmentedSourceWeight, augmentedSinkWeight, K, f]
    have incoming (x : JoinedVertex) :
        (∏ i : Fin t, if joinedSource x = false then K (α i) (g x) else 1) *
          (if joinedSource x then u (g x) else v (g x)) *
          (∏ j : Fin t, if joinedSource x = true then K (g x) (β j) else 1) =
        if joinedSource x then u (g x) * ∏ j, K (g x) (β j)
        else v (g x) * ∏ i, K (α i) (g x) := by
      cases h : joinedSource x <;> simp [h] <;> ac_rfl
    simp_rw [prod_comm (s := (univ : Finset (Fin t))) (t := (univ : Finset JoinedVertex))]
    simp only [← prod_mul_distrib, incoming, K]
    ac_rfl
  unfold colorPartition augmentedContribution
  have he : (∑ f : AugmentedVertex t → Q,
      (∏ x, separatedWeight u v (augmentedSource x) (f x)) *
        (∏ x, ∏ y, if augmentedWithJoin rev x y then K (f x) (f y) else 1)) =
      ∑ p : ((Fin t → Q) × (Fin t → Q)) × (JoinedVertex → Q),
        newContribution y z u v p.1.1 p.1.2 *
          ((∏ x, separatedWeight (augmentedSourceWeight y z u p.1.2)
              (augmentedSinkWeight y z v p.1.1) (joinedSource x) (p.2 x)) *
            ∏ x, ∏ y, if (if rev then joinedRenamedReverse else joinedArc) x y
              then K (p.2 x) (p.2 y) else 1) := by
    apply Fintype.sum_equiv augmentColors
    intro f
    simpa only [Equiv.symm_apply_apply] using
      expand (augmentColors f).1.1 (augmentColors f).1.2 (augmentColors f).2
  rw [he, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  rw [← mul_sum]
  congr 1
  exact joined_partition_expansion y z _ _ rev

theorem augmented_separated_opposite (t : ℕ) (y z : A) (u v : Q → A) :
    colorPartition (augmentedArc (t := t)) (comparisonWeight y z)
      (fun x => separatedWeight u v (augmentedSource x)) =
    colorPartition (augmentedWithJoin (t := t) true) (comparisonWeight y z)
      (fun x => separatedWeight u v (augmentedSource x)) := by
  have h := augmented_partition_expansion t y z u v false
  change colorPartition (augmentedArc (t := t)) (comparisonWeight y z)
    (fun x => separatedWeight u v (augmentedSource x)) = augmentedContribution t y z u v false at h
  -- The right side was already the relabeled reverse before rewriting.
  exact h.trans ((augmented_opposite_equality t y z u v).trans
    (augmented_partition_expansion t y z u v true).symm)

end
end EqualBOrientations
