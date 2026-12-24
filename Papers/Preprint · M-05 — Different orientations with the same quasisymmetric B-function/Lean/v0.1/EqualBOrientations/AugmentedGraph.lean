import EqualBOrientations.DenseTheorem

namespace EqualBOrientations

open Finset

noncomputable section
open scoped Classical

abbrev AugmentedVertex (t : ℕ) := JoinedVertex ⊕ (Bool × Fin t)

def stubSource : GadgetVertex → Bool
  | .inl (.inl _) => true
  | _ => false

def joinedSource (x : JoinedVertex) : Bool := if x.1 then stubSource x.2 else !stubSource x.2

def augmentedSource {t : ℕ} : AugmentedVertex t → Bool
  | .inl x => joinedSource x
  | .inr x => x.1

theorem joinedSource_counts (b : Bool) :
    ((univ : Finset JoinedVertex).filter fun x => joinedSource x = b).card = 21 := by
  revert b
  decide

theorem joined_alternating :
    ∀ x y : JoinedVertex, joinedArc x y = true → joinedSource x = true ∧ joinedSource y = false := by
  decide

def augmentedAdj {t : ℕ} : AugmentedVertex t → AugmentedVertex t → Bool
  | .inl x, .inl y => joinedAdj x y
  | .inl x, .inr y => decide (joinedSource x ≠ y.1)
  | .inr x, .inl y => decide (x.1 ≠ joinedSource y)
  | .inr x, .inr y => decide (x.1 ≠ y.1 ∧ ¬ missingNew x.2 y.2)

def augmentedArc {t : ℕ} (x y : AugmentedVertex t) : Bool :=
  augmentedAdj x y && augmentedSource x && !augmentedSource y

theorem augmented_alternating {t : ℕ} (x y : AugmentedVertex t)
    (h : augmentedArc x y = true) : augmentedSource x = true ∧ augmentedSource y = false := by
  simp only [augmentedArc, Bool.and_eq_true, and_assoc, Bool.not_eq_true] at h
  exact h.2

theorem augmented_vertex_count (t : ℕ) : Fintype.card (AugmentedVertex t) = 42 + 2 * t := by
  simp [AugmentedVertex, joined_vertex_count, Nat.mul_comm]

def augmentedNeighbors {t : ℕ} (x : AugmentedVertex t) : Finset (AugmentedVertex t) :=
  univ.filter fun y => augmentedAdj x y = true

private def oldEmbed (t : ℕ) : JoinedVertex ↪ AugmentedVertex t := ⟨Sum.inl, Sum.inl_injective⟩
private def newEmbed {t : ℕ} (b : Bool) : Fin t ↪ AugmentedVertex t :=
  ⟨fun x => .inr (b, x), fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)⟩

private theorem joined_degree_bounds :
    ∀ x : JoinedVertex,
      3 ≤ ((univ : Finset JoinedVertex).filter fun y => joinedAdj x y = true).card ∧
      ((univ : Finset JoinedVertex).filter fun y => joinedAdj x y = true).card ≤ 8 := by
  decide

theorem old_augmented_degree {t : ℕ} (x : JoinedVertex) :
    (augmentedNeighbors (t := t) (.inl x)).card =
      ((univ : Finset JoinedVertex).filter fun y => joinedAdj x y = true).card + t := by
  let A := ((univ : Finset JoinedVertex).filter fun y => joinedAdj x y = true).map (oldEmbed t)
  let B := (univ : Finset (Fin t)).map (newEmbed (!joinedSource x))
  have hdis : Disjoint A B := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨a, _, rfl⟩ := mem_map.mp hz
    obtain ⟨b, _, he⟩ := mem_map.mp hw
    contradiction
  have he : augmentedNeighbors (t := t) (.inl x) = A ∪ B := by
    ext z
    rcases z with y | ⟨b, y⟩
    · simp [augmentedNeighbors, augmentedAdj, A, B, oldEmbed, newEmbed]
    · cases hx : joinedSource x <;> cases b <;>
        simp [augmentedNeighbors, augmentedAdj, A, B, oldEmbed, newEmbed, hx]
  rw [he, card_union_of_disjoint hdis, card_map, card_map, card_univ, Fintype.card_fin]

theorem new_augmented_degree {t : ℕ} (b : Bool) (i : Fin t) :
    (augmentedNeighbors (.inr (b, i))).card =
      21 + (t - ((univ : Finset (Fin t)).filter fun j => missingNew i j).card) := by
  let A := ((univ : Finset JoinedVertex).filter fun y => joinedSource y = !b).map (oldEmbed t)
  let B := ((univ : Finset (Fin t)).filter fun j => ¬ missingNew i j).map (newEmbed (!b))
  have hdis : Disjoint A B := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨a, _, rfl⟩ := mem_map.mp hz
    obtain ⟨_, _, he⟩ := mem_map.mp hw
    contradiction
  have he : augmentedNeighbors (.inr (b, i)) = A ∪ B := by
    ext z
    rcases z with y | ⟨b', y⟩
    · cases b <;> cases hy : joinedSource y <;>
        simp [augmentedNeighbors, augmentedAdj, A, B, oldEmbed, newEmbed, hy]
    · cases b <;> cases b' <;>
        simp [augmentedNeighbors, augmentedAdj, A, B, oldEmbed, newEmbed]
  have hpart := filter_card_add_filter_neg_card_eq_card
    (s := (univ : Finset (Fin t))) (p := fun j => missingNew i j)
  rw [card_univ, Fintype.card_fin] at hpart
  rw [he, card_union_of_disjoint hdis, card_map, card_map, joinedSource_counts]
  omega

theorem old_new_degree_separation {t : ℕ} (x : JoinedVertex) (b : Bool) (i : Fin t) :
    (augmentedNeighbors (t := t) (.inl x)).card ≤ t + 8 ∧
      t + 19 ≤ (augmentedNeighbors (.inr (b, i))).card := by
  have h₁ := joined_degree_bounds x
  have h₂ := missingNew_neighbor_bound i
  rw [old_augmented_degree, new_augmented_degree]
  omega

theorem augmented_min_degree_lower {t : ℕ} (x : AugmentedVertex t) :
    t + 3 ≤ (augmentedNeighbors x).card := by
  rcases x with x | ⟨b, i⟩
  · rw [old_augmented_degree]
    have h := (joined_degree_bounds x).1
    omega
  · have h := (old_new_degree_separation (terminal false, terminal false) b i).2
    omega

/-- The two new vertices on a fixed side have at least (21+t-4)
common neighbors. They therefore connect through a surviving vertex
after deleting any (t+2) vertices. -/
theorem new_same_side_connected {t : ℕ} (b : Bool) (i j : Fin t)
    (deleted : Finset (AugmentedVertex t)) (hdel : deleted.card ≤ t + 2) :
    ∃ z ∉ deleted, augmentedAdj (.inr (b, i)) z = true ∧ augmentedAdj (.inr (b, j)) z = true := by
  let A := ((univ : Finset JoinedVertex).filter fun y => joinedSource y = !b).map (oldEmbed t)
  let M₁ := (univ : Finset (Fin t)).filter fun k => missingNew i k
  let M₂ := (univ : Finset (Fin t)).filter fun k => missingNew j k
  let B := ((M₁ ∪ M₂)ᶜ).map (newEmbed (!b))
  have hA : A.card = 21 := by simp [A, joinedSource_counts]
  have hB : t - 4 ≤ B.card := by
    have h₁ := missingNew_neighbor_bound i
    have h₂ := missingNew_neighbor_bound j
    have h₃ := card_union_le (s := M₁) (t := M₂)
    simp [B, card_compl]
    omega
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨a, _, rfl⟩ := mem_map.mp hz
    obtain ⟨_, _, he⟩ := mem_map.mp hw
    contradiction
  by_contra! none
  have hsub : A ∪ B ⊆ deleted := by
    intro z hz
    by_contra h
    apply none z h
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨v, hv, rfl⟩ := mem_map.mp hz
      have hv' := (mem_filter.mp hv).2
      cases b <;> simp [augmentedAdj, hv']
    · obtain ⟨k, hk, rfl⟩ := mem_map.mp hz
      simp only [mem_compl, mem_union, M₁, M₂, mem_filter, mem_univ, true_and, not_or] at hk
      cases b <;> simp [augmentedAdj, hk.1, hk.2]
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hd, hA] at hc
  omega

end
end EqualBOrientations
