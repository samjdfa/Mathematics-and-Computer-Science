import EqualBOrientations.ComplementGeometry

namespace EqualBOrientations

open Finset

private theorem auxiliary_nonneighbors_card (c : Fin 3) :
    ((univ : Finset GadgetVertex).filter fun x => gadgetAdj (auxiliaryVertex c) x = false).card = 15 := by
  revert c
  decide

def blockEmbedding {r s : ℕ} (i : Fin r) : GadgetVertex ↪ DenseVertex r s :=
  ⟨fun x => .inl (i, x), by
    intro x y h
    exact congrArg Prod.snd (Sum.inl.inj h)⟩

def rootsEmbedding {r s : ℕ} (i : Fin r) : Fin 4 ↪ DenseVertex r s :=
  ⟨fun x => .inl (i, rootVertex x), by
    intro x y h
    have he := congrArg Prod.snd (Sum.inl.inj h)
    exact Sum.inl.inj (Sum.inl.inj (Sum.inl.inj he))⟩

/-- Retain the auxiliary vertex, its fourteen internal nonneighbors,
and the four roots of the successor block. These nineteen vertices
exhibit a cut of size n-19. -/
def retainedCutWitness {r s : ℕ} (i j : Fin r) (c : Fin 3) : Finset (DenseVertex r s) :=
  ((univ.filter fun x => gadgetAdj (auxiliaryVertex c) x = false).map (blockEmbedding i)) ∪
    (univ.map (rootsEmbedding j))

theorem retainedCutWitness_card {r s : ℕ} {i j : Fin r} (hne : i ≠ j) (c : Fin 3) :
    (retainedCutWitness (s := s) i j c).card = 19 := by
  have hdis :
      Disjoint ((univ.filter fun x => gadgetAdj (auxiliaryVertex c) x = false).map
        (blockEmbedding (s := s) i)) (univ.map (rootsEmbedding j)) := by
    apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨v, _, rfl⟩ := mem_map.mp hi
    obtain ⟨k, _, hk⟩ := mem_map.mp hj
    exact hne (congrArg Prod.fst (Sum.inl.inj hk.symm))
  unfold retainedCutWitness
  rw [card_union_of_disjoint hdis, card_map, card_map, auxiliary_nonneighbors_card, card_univ]
  decide

theorem retainedCutWitness_isolated {r s : ℕ} (d : Fin r → Bool)
    {i j : Fin r} (hnext : j.val = i.val + 1) (c : Fin 3) :
    (.inl (i, auxiliaryVertex c) : DenseVertex r s) ∈ retainedCutWitness i j c ∧
      ∀ x ∈ retainedCutWitness i j c, denseAdj d (.inl (i, auxiliaryVertex c)) x = false := by
  constructor
  · apply mem_union_left
    refine mem_map.mpr ⟨auxiliaryVertex c, ?_, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, by simp [gadgetAdj, gadgetArc, auxiliaryVertex]⟩
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
      exact (within_block_denseAdj d i _ _).trans (mem_filter.mp hv).2
    · obtain ⟨k, _, rfl⟩ := mem_map.mp hx
      have hij : i < j := by change i.val < j.val; omega
      exact (across_blocks_missing d hij _ _).mpr ⟨hnext, rfl, rfl⟩

private theorem roots_filter_card :
    ((univ : Finset GadgetVertex).filter fun x => isRoot x = true).card = 4 := by decide

private theorem auxiliary_filter_card :
    ((univ : Finset GadgetVertex).filter fun x => isAuxiliary x = true).card = 3 := by decide

private theorem roots_nonadjacent :
    ∀ x y : GadgetVertex, isRoot x = true → isRoot y = true → gadgetAdj x y = false := by
  decide

private theorem auxiliary_nonadjacent :
    ∀ x y : GadgetVertex,
      isAuxiliary x = true → isAuxiliary y = true → gadgetAdj x y = false := by
  decide

private theorem root_degree_lb :
    ∀ x : GadgetVertex, isRoot x = true →
      ((univ : Finset GadgetVertex).filter fun y => gadgetAdj x y = false).card ≤ 15 := by
  decide

/-- If one side of a cut sits in the left of two consecutive blocks,
the right block contributes at most four vertices and the left block
at most fifteen. The nonempty right part forces the left side into the
auxiliary class. -/
theorem left_block_cut_bound {r s : ℕ} (d : Fin r → Bool) {i j : Fin r}
    (hij : i < j) (A B C : Finset GadgetVertex) (ha : A.Nonempty) (hc : C.Nonempty)
    (left : ∀ a ∈ A, ∀ b ∈ B, denseAdj (s := s) d (.inl (i, a)) (.inl (i, b)) = false)
    (across : ∀ a ∈ A, ∀ c ∈ C, denseAdj (s := s) d (.inl (i, a)) (.inl (j, c)) = false) :
    (A ∪ B).card + C.card ≤ 19 := by
  obtain ⟨a₀, ha₀⟩ := ha
  obtain ⟨c₀, hc₀⟩ := hc
  have haux (x : GadgetVertex) (hx : x ∈ A) : isAuxiliary x = true :=
    ((across_blocks_missing d hij x c₀).mp (across x hx c₀ hc₀)).2.1
  have hroot (x : GadgetVertex) (hx : x ∈ C) : isRoot x = true :=
    ((across_blocks_missing d hij a₀ x).mp (across a₀ ha₀ x hx)).2.2
  have hcr : C.card ≤ 4 := by
    rw [← roots_filter_card]
    exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, hroot x hx⟩
  have hab : (A ∪ B).card ≤ 15 := by
    have hcap : ((univ : Finset GadgetVertex).filter fun y =>
        gadgetAdj a₀ y = false).card = 15 := by
      have hex : ∀ x : GadgetVertex, isAuxiliary x = true → ∃ i, x = auxiliaryVertex i := by decide
      obtain ⟨i, rfl⟩ := hex a₀ (haux a₀ ha₀)
      exact auxiliary_nonneighbors_card i
    rw [← hcap]
    apply card_le_card
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hx with ha | hb
    · exact auxiliary_nonadjacent _ _ (haux a₀ ha₀) (haux x ha)
    · rw [← within_block_denseAdj (s := s) d i]
      exact left a₀ ha₀ x hb
  omega

/-- With a one-block side in the right block, the left block contributes
at most three vertices, leaving at most eighteen retained vertices. -/
theorem right_block_cut_bound {r s : ℕ} (d : Fin r → Bool) {i j : Fin r}
    (hij : i < j) (A B C : Finset GadgetVertex) (ha : A.Nonempty) (hc : C.Nonempty)
    (right : ∀ a ∈ A, ∀ b ∈ B, denseAdj (s := s) d (.inl (j, a)) (.inl (j, b)) = false)
    (across : ∀ a ∈ A, ∀ c ∈ C, denseAdj (s := s) d (.inl (i, c)) (.inl (j, a)) = false) :
    (A ∪ B).card + C.card ≤ 18 := by
  obtain ⟨a₀, ha₀⟩ := ha
  obtain ⟨c₀, hc₀⟩ := hc
  have hroot (x : GadgetVertex) (hx : x ∈ A) : isRoot x = true :=
    ((across_blocks_missing d hij c₀ x).mp (across x hx c₀ hc₀)).2.2
  have haux (x : GadgetVertex) (hx : x ∈ C) : isAuxiliary x = true :=
    ((across_blocks_missing d hij x a₀).mp (across a₀ ha₀ x hx)).2.1
  have hcr : C.card ≤ 3 := by
    rw [← auxiliary_filter_card]
    exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, haux x hx⟩
  have hab : (A ∪ B).card ≤ 15 := by
    apply le_trans _ (root_degree_lb a₀ (hroot a₀ ha₀))
    apply card_le_card
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hx with ha | hb
    · exact roots_nonadjacent _ _ (hroot a₀ ha₀) (hroot x ha)
    · rw [← within_block_denseAdj (s := s) d j]
      exact right a₀ ha₀ x hb
  omega

/-- If both sides meet both consecutive blocks, every retained vertex
belongs to the missing 3-by-4 rectangle. -/
theorem cut_both_sides_both_blocks {r s : ℕ} (d : Fin r → Bool) {i j : Fin r}
    (hij : i < j) (A B C D : Finset GadgetVertex)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (hd : D.Nonempty)
    (leftToRight : ∀ a ∈ A, ∀ d' ∈ D,
      denseAdj (s := s) d (.inl (i, a)) (.inl (j, d')) = false)
    (rightToLeft : ∀ b ∈ B, ∀ c ∈ C,
      denseAdj (s := s) d (.inl (i, b)) (.inl (j, c)) = false) :
    (A ∪ B).card + (C ∪ D).card ≤ 7 := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, hc⟩ := hc
  obtain ⟨d', hd⟩ := hd
  have hl : (A ∪ B).card ≤ 3 := by
    rw [← auxiliary_filter_card]
    apply card_le_card
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hx with h | h
    · exact ((across_blocks_missing d hij _ _).1 (leftToRight x h d' hd)).2.1
    · exact ((across_blocks_missing d hij _ _).1 (rightToLeft x h c hc)).2.1
  have hr : (C ∪ D).card ≤ 4 := by
    rw [← roots_filter_card]
    apply card_le_card
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hx with h | h
    · exact ((across_blocks_missing d hij _ _).1 (rightToLeft b hb x h)).2.2
    · exact ((across_blocks_missing d hij _ _).1 (leftToRight a ha x h)).2.2
  omega

end EqualBOrientations
