import EqualBOrientations.MinimumCutWitness

namespace EqualBOrientations

open Finset

def missingNeighbors {r s : ℕ} (d : Fin r → Bool) (x : DenseVertex r s) :
    Finset (DenseVertex r s) :=
  univ.filter fun y => y ≠ x ∧ denseAdj d x y = false

def lastBlock {r : ℕ} (hr : 0 < r) : Fin r := ⟨r - 1, by omega⟩

private def extraEmbedding (r s : ℕ) : Fin s ↪ DenseVertex r s :=
  ⟨Sum.inr, Sum.inr_injective⟩

private def classEmbedding {r s : ℕ} (i : Fin r) : Fin 3 ↪ DenseVertex r s :=
  ⟨fun c => .inl (i, auxiliaryVertex c), by
    intro x y h
    have he := congrArg Prod.snd (Sum.inl.inj h)
    exact Sum.inr.inj (Sum.inl.inj (Sum.inl.inj he))⟩

theorem extra_nonadj_iff {r s : ℕ} (d : Fin r → Bool) {i j : Fin s}
    (hne : i ≠ j) :
    denseAdj d (.inr i) (.inr j) = false ↔ j.val = i.val + 1 ∨ i.val = j.val + 1 := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · have h : r + i.val < r + j.val := by exact Nat.add_lt_add_left hij _
    have hj : ¬ r + j.val < r + i.val := not_lt_of_gt h
    have hn : i.val ≠ j.val + 1 := by have : i.val < j.val := hij; omega
    simp [denseAdj, denseArc, partIndex, omitted, h, hj, hn]
  · have h : r + j.val < r + i.val := by exact Nat.add_lt_add_left hji _
    have hj : ¬ r + i.val < r + j.val := not_lt_of_gt h
    have hn : j.val ≠ i.val + 1 := by have : j.val < i.val := hji; omega
    simp [denseAdj, denseArc, partIndex, omitted, h, hj, hn]

private theorem isAuxiliary_iff (x : GadgetVertex) :
    isAuxiliary x = true ↔ ∃ c, x = auxiliaryVertex c := by
  rcases x with ((r | c) | p) | b
  · simp [isAuxiliary, auxiliaryVertex]
  · exact ⟨fun _ => ⟨c, rfl⟩, fun _ => rfl⟩
  · simp [isAuxiliary, auxiliaryVertex]
  · simp [isAuxiliary, auxiliaryVertex]

/-- In the complement, an extra vertex has at most four neighbors.
Only index zero can meet a block, and there it meets just the final
three auxiliary vertices and at most one extra vertex. -/
theorem extra_missing_degree_le {r s : ℕ} (d : Fin r → Bool) (hr : 0 < r) (j : Fin s) :
    (missingNeighbors d (.inr j)).card ≤ 4 := by
  classical
  let last := lastBlock hr
  let blockNeighbors := (univ : Finset (Fin 3)).map (classEmbedding (s := s) last)
  let next := ((univ : Finset (Fin s)).filter fun k => k.val = j.val + 1).map (extraEmbedding r s)
  let prev := ((univ : Finset (Fin s)).filter fun k => j.val = k.val + 1).map (extraEmbedding r s)
  have next_le : next.card ≤ 1 := by
    rw [card_map]
    apply card_le_one.mpr
    intro k hk l hl
    exact Fin.ext ((mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm)
  have prev_le : prev.card ≤ 1 := by
    rw [card_map]
    apply card_le_one.mpr
    intro k hk l hl
    apply Fin.ext
    have := (mem_filter.mp hk).2
    have := (mem_filter.mp hl).2
    omega
  have extra_le (k : Fin s) (hk : .inr k ∈ missingNeighbors d (.inr j)) :
      (.inr k : DenseVertex r s) ∈ next ∪ prev := by
    obtain ⟨hn, he⟩ := (mem_filter.mp hk).2
    have hne : j ≠ k := by rintro rfl; exact hn rfl
    rcases (extra_nonadj_iff d hne).mp he with h | h
    · exact mem_union_left _ (mem_map.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩)
    · exact mem_union_right _ (mem_map.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩)
  have block_case (i : Fin r) (x : GadgetVertex)
      (hx : .inl (i, x) ∈ missingNeighbors d (.inr j)) :
      j.val = 0 ∧ (.inl (i, x) : DenseVertex r s) ∈ blockNeighbors := by
    have he := (mem_filter.mp hx).2.2
    rw [show denseAdj d (.inr j) (.inl (i, x)) = denseAdj d (.inl (i, x)) (.inr j) by
      unfold denseAdj; rw [Bool.or_comm]] at he
    obtain ⟨⟨hi, hj⟩, hx⟩ := (across_extra_missing d i j x).mp he
    obtain ⟨c, rfl⟩ := (isAuxiliary_iff x).mp hx
    have hi' : i = last := Fin.ext (by dsimp [last, lastBlock]; omega)
    exact ⟨hj, mem_map.mpr ⟨c, mem_univ _, by simp [classEmbedding, hi']⟩⟩
  by_cases hj : j.val = 0
  · have hp : prev = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨k, hk, _⟩ := mem_map.mp hx
      have := (mem_filter.mp hk).2
      omega
    have hsub : missingNeighbors d (.inr j) ⊆ blockNeighbors ∪ next := by
      intro x hx
      rcases x with ⟨i, v⟩ | k
      · exact mem_union_left _ (block_case i v hx).2
      · exact mem_union_right _ (by simpa [hp] using extra_le k hx)
    have hb : blockNeighbors.card = 3 := by simp [blockNeighbors]
    exact (card_le_card hsub).trans (card_union_le.trans (by omega))
  · have hsub : missingNeighbors d (.inr j) ⊆ next ∪ prev := by
      intro x hx
      rcases x with ⟨i, v⟩ | k
      · exact (hj (block_case i v hx).1).elim
      · exact extra_le k hx
    exact (card_le_card hsub).trans (card_union_le.trans (by omega))

/-- If both sides of a separated set contain an extra vertex, their
combined size is at most eight. -/
theorem cut_with_two_extras {r s : ℕ} (d : Fin r → Bool) (hr : 0 < r)
    (A B : Finset (DenseVertex r s)) (dis : Disjoint A B)
    (cut : ∀ x ∈ A, ∀ y ∈ B, denseAdj d x y = false)
    {i j : Fin s} (hi : .inr i ∈ A) (hj : .inr j ∈ B) :
    A.card + B.card ≤ 8 := by
  have hA : A ⊆ missingNeighbors d (.inr j) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rintro rfl
      exact disjoint_left.mp dis hx hj
    · unfold denseAdj
      rw [Bool.or_comm]
      exact cut x hx _ hj
  have hB : B ⊆ missingNeighbors d (.inr i) := by
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _, ?_, cut _ hi _ hy⟩
    rintro rfl
    exact disjoint_left.mp dis hi hy
  exact add_le_add ((card_le_card hA).trans (extra_missing_degree_le d hr j))
    ((card_le_card hB).trans (extra_missing_degree_le d hr i))

private theorem last_aux_internal_count (c : Fin 3) :
    ((univ : Finset GadgetVertex).filter fun x =>
      x ≠ auxiliaryVertex c ∧ gadgetAdj (auxiliaryVertex c) x = false).card = 14 := by
  revert c
  decide

private theorem denseAdj_comm {r s : ℕ} (d : Fin r → Bool) (x y : DenseVertex r s) :
    denseAdj d x y = denseAdj d y x := Bool.or_comm _ _

theorem last_aux_missing_le_fifteen {r s : ℕ} (d : Fin r → Bool) (hr : 0 < r)
    (c : Fin 3) : (missingNeighbors (s := s) d (.inl (lastBlock hr, auxiliaryVertex c))).card ≤ 15 := by
  classical
  let i := lastBlock hr
  let internal := ((univ : Finset GadgetVertex).filter fun x =>
    x ≠ auxiliaryVertex c ∧ gadgetAdj (auxiliaryVertex c) x = false).map (blockEmbedding (s := s) i)
  let extra := ((univ : Finset (Fin s)).filter fun j => j.val = 0).map (extraEmbedding r s)
  have hsub : missingNeighbors (s := s) d (.inl (i, auxiliaryVertex c)) ⊆ internal ∪ extra := by
    intro x hx
    obtain ⟨hne, hmiss⟩ := (mem_filter.mp hx).2
    rcases x with ⟨j, y⟩ | j
    · by_cases hej : j = i
      · subst j
        rw [within_block_denseAdj] at hmiss
        refine mem_union_left _ (mem_map.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, ?_, hmiss⟩, rfl⟩)
        rintro rfl
        exact hne rfl
      · have hji : j < i := by
          change j.val < i.val
          have hj := j.isLt
          have hi : i.val = r - 1 := rfl
          have hd : j.val ≠ i.val := fun h => hej (Fin.ext h)
          omega
        rw [denseAdj_comm] at hmiss
        have impossible := ((across_blocks_missing d hji _ _).mp hmiss).2.2
        simp [isRoot, auxiliaryVertex] at impossible
    · have h := (across_extra_missing d i j _).mp hmiss
      exact mem_union_right _ (mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, h.1.2⟩, rfl⟩)
  have hinternal : internal.card = 14 := by simp [internal, last_aux_internal_count]
  have hextra : extra.card ≤ 1 := by
    rw [card_map]
    apply card_le_one.mpr
    intro x hx y hy
    exact Fin.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  exact (card_le_card hsub).trans (card_union_le.trans (by omega))

/-- An extra in one cut side forces an opposite side of block vertices
into the three auxiliary vertices of the last block. The resulting
retained set has at most eighteen vertices. -/
theorem cut_with_one_extra_side {r s : ℕ} (d : Fin r → Bool) (hr : 0 < r)
    (A B : Finset (DenseVertex r s)) (dis : Disjoint A B) (hb : B.Nonempty)
    (cut : ∀ x ∈ A, ∀ y ∈ B, denseAdj d x y = false)
    {i : Fin s} (hi : .inr i ∈ A) (noExtra : ∀ j : Fin s, .inr j ∉ B) :
    A.card + B.card ≤ 18 := by
  classical
  let j := lastBlock hr
  let aux := (univ : Finset (Fin 3)).map (classEmbedding (s := s) j)
  have hsub : B ⊆ aux := by
    intro x hx
    rcases x with ⟨k, v⟩ | l
    · have he := cut _ hi _ hx
      rw [denseAdj_comm] at he
      obtain ⟨⟨hk, _⟩, hv⟩ := (across_extra_missing d k i v).mp he
      obtain ⟨c, rfl⟩ := (isAuxiliary_iff v).mp hv
      have hk' : k = j := Fin.ext (by dsimp [j, lastBlock]; omega)
      exact mem_map.mpr ⟨c, mem_univ _, by simp [classEmbedding, hk']⟩
    · exact (noExtra l hx).elim
  have hbc : B.card ≤ 3 := by simpa [aux] using card_le_card hsub
  obtain ⟨x, hx⟩ := hb
  obtain ⟨c, _, hcx⟩ := mem_map.mp (hsub hx)
  have ha : A ⊆ missingNeighbors d (.inl (j, auxiliaryVertex c)) := by
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro he
      exact disjoint_left.mp dis hy (he.symm ▸ (hcx.symm ▸ hx))
    · rw [denseAdj_comm]
      have hh := cut y hy x hx
      simpa [← hcx, classEmbedding] using hh
  have hac := (card_le_card ha).trans (last_aux_missing_le_fifteen d hr c)
  omega

end EqualBOrientations
