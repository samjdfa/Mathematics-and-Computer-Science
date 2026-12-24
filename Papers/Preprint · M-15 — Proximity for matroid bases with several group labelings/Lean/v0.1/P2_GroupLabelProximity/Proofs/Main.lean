import P2_GroupLabelProximity.Proofs.Dense

namespace BasisExchange.P2

open Finset

variable {E ι : Type} [DecidableEq E] {G : ι → Type} [∀ i, AddCommGroup (G i)]
variable {M : Matroid E} {s : Finset ι} {ψ : E → (i : ι) → G i}
variable {f : (i : ι) → G i} {A B : Finset E}

def proximityBound (k : ℕ) : ℕ := 2 ^ k * (2 * k * 4 ^ k) ^ (2 * k) - 1

theorem sdiff_card_eq_of_bases (hA : M.IsBase (A : Set E))
    (hB : M.IsBase (B : Set E)) : (A \ B).card = (B \ A).card := by
  have left : A \ (A ∩ B) = A \ B := by ext x; simp only [mem_sdiff, mem_inter]; tauto
  have right : B \ (A ∩ B) = B \ A := by ext x; simp only [mem_sdiff, mem_inter]; tauto
  rw [← left, ← right, card_sdiff_of_subset inter_subset_left,
    card_sdiff_of_subset inter_subset_right, bases_card_eq hA hB]

/-- The degree split for a balanced complementary pair. -/
theorem balanced_rank_lt [DecidableEq ι] (pair : UniquePair M s ψ f A B)
    (balanced : Balanced s ψ (2 * s.card * (2 ^ s.card) ^ 2) A B) :
    A.card < 2 ^ s.card := by
  classical
  let m := 2 ^ s.card
  by_contra! rank
  have hn : 0 < A.card := (pow_pos (by decide : (0 : ℕ) < 2) _).trans_le rank
  let U := B.filter fun b => (2 * m) * (neighbors M A B b).card ≤ A.card
  let V := B.filter fun b => A.card < (2 * m) * (neighbors M A B b).card
  by_cases half : A.card ≤ 2 * U.card
  · obtain ⟨T, ok, closer⟩ := sparse_improve pair.first_base pair.feasible pair.disjoint
      hn (show U ⊆ B from filter_subset _ _) half
      (fun b hb => (mem_filter.mp hb).2)
    rw [pair.unique T ok] at closer
    exact (lt_irrefl _) closer
  · have split : U.card + V.card = B.card := by
      have disj : Disjoint U V := Finset.disjoint_left.mpr fun b hu hv =>
        (not_lt_of_ge (mem_filter.mp hu).2) (mem_filter.mp hv).2
      have union : U ∪ V = B := by
        ext b
        constructor
        · intro hb
          rcases mem_union.mp hb with hu | hv
          · exact (mem_filter.mp hu).1
          · exact (mem_filter.mp hv).1
        · intro hb
          by_cases low : (2 * m) * (neighbors M A B b).card ≤ A.card
          · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hb, low⟩))
          · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hb, lt_of_not_ge low⟩))
      rw [← card_union_of_disjoint disj, union]
    rw [bases_card_eq pair.feasible.1 pair.first_base] at split
    have dense : A.card < 2 * V.card := by omega
    exact dense_impossible pair rank balanced (show V ⊆ B from filter_subset _ _)
      dense (fun b hb => (mem_filter.mp hb).2)

/-- The least attainable distance is represented by a feasible basis.
This uses the well ordering of distances and needs no enumeration
of the ground set. -/
theorem choose_nearest_basis (existsB : ∃ B, Feasible M s ψ f B) :
    ∃ B, Feasible M s ψ f B ∧
      ∀ T, Feasible M s ψ f T → (B \ A).card ≤ (T \ A).card := by
  classical
  let P (n : ℕ) := ∃ T, Feasible M s ψ f T ∧ (T \ A).card = n
  have existsDistance : ∃ n, P n := by
    obtain ⟨D, hD⟩ := existsB
    exact ⟨(D \ A).card, D, hD, rfl⟩
  obtain ⟨B,hB,dist⟩ := Nat.find_spec existsDistance
  exact ⟨B,hB,fun T hT => dist.symm ▸ Nat.find_min' existsDistance
    (show P (T \ A).card from ⟨T,hT,rfl⟩)⟩

theorem zero_constraint_proximity [DecidableEq ι] (h : s.card=0)
    (hA : M.IsBase (A : Set E)) :
    ∃ B, Feasible M s ψ f B ∧ (A \ B).card ≤ proximityBound s.card := by
  refine ⟨A,⟨hA,?_⟩,by simp⟩
  have empty : s=∅ := Finset.card_eq_zero.mp h
  simp [empty]

/-- Theorem 1.1, with arbitrary abelian label groups. The number of
constraints is the cardinality of the finite index set s. -/
theorem group_label_proximity [DecidableEq ι]
    (nonempty : 0 < s.card) (hA : M.IsBase (A : Set E))
    (existsB : ∃ B, Feasible M s ψ f B) :
    ∃ B, Feasible M s ψ f B ∧ (A \ B).card ≤ proximityBound s.card := by
  classical
  obtain ⟨B,hB,min⟩ := choose_nearest_basis (A := A) existsB
  refine ⟨B, hB, ?_⟩
  rw [sdiff_card_eq_of_bases hA hB.1]
  let m := 2 ^ s.card
  let H := 2 * s.card * m ^ 2
  have hH : 0 < H := by dsimp [H, m]; positivity
  have H_eq : H = 2 * s.card * 4 ^ s.card := by
    dsimp [H, m]
    congr 1
    calc
      (2 ^ s.card) ^ 2 = 2 ^ (s.card * 2) := by rw [pow_mul]
      _ = (2 ^ 2) ^ s.card := by rw [pow_mul, Nat.mul_comm 2 s.card]
      _ = _ := rfl
  suffices lt : (B \ A).card < m * H ^ (2 * s.card) by
    unfold proximityBound
    rw [← H_eq]
    change (B \ A).card ≤ m * H ^ (2 * s.card) - 1
    omega
  by_contra! large
  obtain ⟨_,pair⟩ := nearest_pair_exists hA hB min
  have size : (A \ B).card = (B \ A).card := sdiff_card_eq_of_bases hA hB.1
  obtain ⟨M', f', A', B', pair', balanced, _, _, big⟩ :=
    balanced_pair hH pair (by rwa [size])
  exact (not_lt_of_ge big) (balanced_rank_lt pair' balanced)

end BasisExchange.P2
