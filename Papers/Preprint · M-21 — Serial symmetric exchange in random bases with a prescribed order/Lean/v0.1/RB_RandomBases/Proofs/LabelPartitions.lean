import RB_RandomBases.Proofs.MatrixDecisions

namespace BasisExchange.RB

open Set
open scoped Classical
noncomputable section

variable {N J Z : Type} [Fintype N] [Fintype J] [Fintype Z]

abbrev FreeLabels (picked : J ↪ N) (protected : Z ↪ N) :=
  {i : N // i ∉ range picked ∧ i ∉ range protected}

/-- The exposed-history partition is available after each concrete
prefix: previously exchanged and protected labels are disjoint.
The free labels are exactly the complement of the two ranges. -/
def partitionLabels (picked : J ↪ N) (protected : Z ↪ N)
    (hDisj : Disjoint (range picked) (range protected)) :
    J ⊕ (FreeLabels picked protected ⊕ Z) ≃ N := by
  let e : J ⊕ (FreeLabels picked protected ⊕ Z) → N :=
    Sum.elim picked (Sum.elim Subtype.val protected)
  apply Equiv.ofBijective e
  constructor
  · rintro (j | (i | z)) (j' | (i' | z')) h
    · exact congrArg Sum.inl (picked.injective h)
    · exact (i'.property.1 ⟨j,h⟩).elim
    · exact (Set.disjoint_left.mp hDisj ⟨j,rfl⟩ ⟨z',h.symm⟩).elim
    · exact (i.property.1 ⟨j',h.symm⟩).elim
    · exact congrArg (fun i => Sum.inr (Sum.inl i)) (Subtype.ext h)
    · exact (i.property.2 ⟨z',h.symm⟩).elim
    · exact (Set.disjoint_left.mp hDisj ⟨j',rfl⟩ ⟨z,h⟩).elim
    · exact (i'.property.2 ⟨z,h⟩).elim
    · exact congrArg (fun z => Sum.inr (Sum.inr z)) (protected.injective h)
  · intro i
    by_cases hi : i ∈ range picked
    · obtain ⟨j,rfl⟩ := hi
      exact ⟨.inl j,rfl⟩
    · by_cases hj : i ∈ range protected
      · obtain ⟨z,rfl⟩ := hj
        exact ⟨.inr (.inr z),rfl⟩
      · exact ⟨.inr (.inl ⟨i,hi,hj⟩),rfl⟩

theorem freeLabels_card (picked : J ↪ N) (protected : Z ↪ N)
    (hDisj : Disjoint (range picked) (range protected)) :
    Fintype.card (FreeLabels picked protected) = Fintype.card N-Fintype.card J-Fintype.card Z := by
  have h := Fintype.card_congr (partitionLabels picked protected hDisj)
  simp only [Fintype.card_sum] at h
  omega

/-- Find the position of a label in an explicit finite list. -/
def positionIn {α : Type} [DecidableEq α] (i : α) : (c : List α) → i ∈ c → Fin c.length
  | [], h => False.elim (by simpa using h)
  | j::rest, h =>
    if h' : i = j then ⟨0,by simp⟩
    else (positionIn i rest ((List.mem_cons.mp h).resolve_left h')).succ

theorem get_positionIn {α : Type} [DecidableEq α] (i : α) (c : List α) (h : i ∈ c) :
    c.get (positionIn i c h) = i := by
  induction c with
  | nil => simp at h
  | cons j c ih =>
    by_cases he : i = j
    · simp [positionIn,he]
    · simpa [positionIn,he] using ih ((List.mem_cons.mp h).resolve_left he)

theorem finList_contains_all {n : ℕ} (c : List (Fin n)) (hl : c.length = n) (hd : c.Nodup) :
    ∀ j : Fin n, j ∈ c := by
  have he : c.toFinset = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [List.toFinset_card_of_nodup hd,hl])
  exact fun j => List.mem_toFinset.mp (he.symm ▸ Finset.mem_univ j)

/-- A complete label list gives a permutation with an explicit inverse. -/
def permutationOfList {n : ℕ} (c : List (Fin n)) (hl : c.length = n) (hd : c.Nodup) :
    Equiv.Perm (Fin n) where
  toFun i := c.get (Fin.cast hl.symm i)
  invFun j := Fin.cast hl (positionIn j c (finList_contains_all c hl hd j))
  left_inv i := by
    apply Fin.ext
    have he := get_positionIn (c.get (Fin.cast hl.symm i)) c (finList_contains_all c hl hd _)
    exact congrArg Fin.val ((List.nodup_iff_injective_get.mp hd) he)
  right_inv i := by simpa only [Fin.cast_cast,Fin.cast_eq_self] using
    get_positionIn i c (finList_contains_all c hl hd i)

/-- Index the chosen columns by their actual exchange order. -/
def pickedColumns {n : ℕ} (chosen : List (Fin n)) (h : chosen.Nodup) :
    Fin chosen.length ↪ Fin n :=
  ⟨chosen.get,(List.nodup_iff_injective_get.mp h)⟩

theorem pickedColumns_range {n : ℕ} (chosen : List (Fin n)) (h : chosen.Nodup) :
    range (pickedColumns chosen h) = (↑chosen.toFinset : Set (Fin n)) := by
  ext j
  exact ⟨fun ⟨i,hi⟩ => List.mem_toFinset.mpr (hi ▸ List.get_mem _ _),fun hj => by
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem (List.mem_toFinset.mp hj)
    exact ⟨⟨i,hi⟩,he⟩⟩

end
end BasisExchange.RB
