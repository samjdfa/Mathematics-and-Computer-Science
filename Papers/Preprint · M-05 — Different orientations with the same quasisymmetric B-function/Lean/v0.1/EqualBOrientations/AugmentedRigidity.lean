import EqualBOrientations.AugmentedGraph

namespace EqualBOrientations

open Finset

noncomputable section
open scoped Classical

private theorem augmented_degree_preserved {t : ℕ} (e : Equiv.Perm (AugmentedVertex t))
    (h : ∀ x y, augmentedAdj (e x) (e y) = augmentedAdj x y) (x : AugmentedVertex t) :
    (augmentedNeighbors (e x)).card = (augmentedNeighbors x).card := by
  have he : (augmentedNeighbors x).map e.toEmbedding = augmentedNeighbors (e x) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨mem_univ _, (h x z).trans (mem_filter.mp hz).2⟩
    · intro hy
      refine mem_map.mpr ⟨e.symm y, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.apply_symm_apply y⟩
      rw [← h, e.apply_symm_apply]
      exact (mem_filter.mp hy).2
  rw [← he, card_map]

private theorem old_image_is_old {t : ℕ} (e : Equiv.Perm (AugmentedVertex t))
    (h : ∀ x y, augmentedAdj (e x) (e y) = augmentedAdj x y) (x : JoinedVertex) :
    ∃ y : JoinedVertex, e (.inl x) = .inl y := by
  cases he : e (Sum.inl x) with
  | inl y => exact ⟨y, rfl⟩
  | inr z =>
      obtain ⟨b, i⟩ := z
      have hd := augmented_degree_preserved e h (Sum.inl x)
      rw [he] at hd
      have hs := old_new_degree_separation x b i
      omega

theorem augmented_rigid {t : ℕ} (ht : 0 < t) (e : Equiv.Perm (AugmentedVertex t))
    (h : ∀ x y, augmentedAdj (e x) (e y) = augmentedAdj x y) : ∀ x, e x = x := by
  let f (x : JoinedVertex) := (old_image_is_old e h x).choose
  have hold (x : JoinedVertex) : e (.inl x) = .inl (f x) := (old_image_is_old e h x).choose_spec
  have hinj : Function.Injective f := by
    intro x y he
    exact Sum.inl.inj (e.injective ((hold x).trans ((congrArg Sum.inl he).trans (hold y).symm)))
  let p := Equiv.ofBijective f (Finite.bijective_of_injective hinj)
  have oldFix (x : JoinedVertex) : e (.inl x) = .inl x := by
    rw [hold]
    apply congrArg Sum.inl
    apply joined_rigid p
    intro x y
    simpa only [hold, augmentedAdj] using h (.inl x) (.inl y)
  have hnew (x : Bool × Fin t) : ∃ y, e (.inr x) = .inr y := by
    cases he : e (Sum.inr x) with
    | inr y => exact ⟨y, rfl⟩
    | inl x' =>
        have hi := e.injective (he.trans (oldFix x').symm)
        contradiction
  let g (x : Bool × Fin t) := (hnew x).choose
  have hg (x : Bool × Fin t) : e (.inr x) = .inr (g x) := (hnew x).choose_spec
  have ginj : Function.Injective g := by
    intro x y he
    exact Sum.inr.inj (e.injective ((hg x).trans ((congrArg Sum.inr he).trans (hg y).symm)))
  let q := Equiv.ofBijective g (Finite.bijective_of_injective ginj)
  have side (x : Bool × Fin t) : (q x).1 = x.1 := by
    have hex : ((univ : Finset JoinedVertex).filter fun y => joinedSource y = x.1).Nonempty := by
      apply card_pos.mp
      rw [joinedSource_counts]
      norm_num
    obtain ⟨y, hy⟩ := hex
    have hs := (mem_filter.mp hy).2
    have he := h (Sum.inl y) (Sum.inr x)
    rw [oldFix, hg] at he
    change decide (joinedSource y ≠ (q x).1) = decide (joinedSource y ≠ x.1) at he
    rw [hs, decide_eq_false (not_not_intro rfl)] at he
    exact (not_ne_iff.mp (of_decide_eq_false he)).symm
  have adj (x y : Bool × Fin t) :
      ((q x).1 ≠ (q y).1 ∧ missingNew (q x).2 (q y).2) ↔
        x.1 ≠ y.1 ∧ missingNew x.2 y.2 := by
    have he := h (Sum.inr x) (Sum.inr y)
    rw [hg, hg] at he
    change decide ((q x).1 ≠ (q y).1 ∧ ¬ missingNew (q x).2 (q y).2) =
      decide (x.1 ≠ y.1 ∧ ¬ missingNew x.2 y.2) at he
    have hh := decide_eq_decide_iff.mp he
    rw [side, side] at hh ⊢
    tauto
  intro x
  rcases x with x | x
  · exact oldFix x
  · exact (hg x).trans (congrArg Sum.inr (omitted_side_preserving_rigid ht q side adj x))

private theorem joinedAdj_recovered (x y : JoinedVertex) :
    (augmentedArc (t := 0) (.inl x) (.inl y) ||
      augmentedArc (.inl y) (.inl x)) = joinedAdj x y := by
  revert x y
  decide

private theorem augmentedAdj_symm {t : ℕ} (x y : AugmentedVertex t) :
    augmentedAdj x y = augmentedAdj y x := by
  rcases x with x | x <;> rcases y with y | y
  · exact Bool.or_comm _ _
  · exact decide_congr ne_comm
  · exact decide_congr ne_comm
  · exact decide_congr (and_congr ne_comm (not_congr (missingNew_symm _ _)))

theorem augmented_orientation_underlying {t : ℕ} (x y : AugmentedVertex t) :
    (augmentedArc x y || augmentedArc y x) = augmentedAdj x y := by
  rcases x with x | x <;> rcases y with y | y
  · exact joinedAdj_recovered x y
  · rcases y with ⟨b, i⟩
    cases h : joinedSource x <;> cases b <;> simp [augmentedArc, augmentedAdj, augmentedSource, h]
  · rcases x with ⟨b, i⟩
    cases h : joinedSource y <;> cases b <;> simp [augmentedArc, augmentedAdj, augmentedSource, h]
  · rcases x with ⟨b, i⟩
    rcases y with ⟨c, j⟩
    cases b <;> cases c <;>
      simp [augmentedArc, augmentedAdj, augmentedSource, missingNew_symm j i]

theorem augmented_not_isomorphic_reverse {t : ℕ} (ht : 0 < t)
    (e : Equiv.Perm (AugmentedVertex t)) :
    ¬ ∀ x y, augmentedArc (e x) (e y) = augmentedArc y x := by
  intro h
  have hund (x y) : augmentedAdj (e x) (e y) = augmentedAdj x y := by
    rw [← augmented_orientation_underlying, h, h, Bool.or_comm,
      augmented_orientation_underlying]
  have fix := augmented_rigid ht e hund
  have he := h (.inl (false, terminal false)) (.inl (true, terminal false))
  rw [fix, fix] at he
  simp [augmentedArc, augmentedAdj, augmentedSource, joinedAdj, joinedArc,
    joinedSource, stubSource, terminal] at he

end
end EqualBOrientations
