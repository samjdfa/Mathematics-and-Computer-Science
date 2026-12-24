import EqualBOrientations.AugmentedRigidity

namespace EqualBOrientations

open Finset
open scoped BigOperators Classical

noncomputable section

private theorem augmented_symm {t : ℕ} (x y : AugmentedVertex t) :
    augmentedAdj x y = augmentedAdj y x := by
  rcases x with x | x <;> rcases y with y | y
  · exact Bool.or_comm _ _
  · exact decide_congr ne_comm
  · exact decide_congr ne_comm
  · exact decide_congr (and_congr ne_comm (not_congr (missingNew_symm _ _)))

private theorem no_same_side_edge {t : ℕ} (x y : AugmentedVertex t)
    (h : augmentedSource x = augmentedSource y) : augmentedAdj x y = false := by
  rcases x with x | x <;> rcases y with y | y
  · have hf : ∀ a b : JoinedVertex, joinedSource a = joinedSource b → joinedAdj a b = false := by decide
    exact hf x y h
  · simp [augmentedAdj, augmentedSource] at h ⊢
    exact h
  · simp [augmentedAdj, augmentedSource] at h ⊢
    exact h
  · simp [augmentedAdj, augmentedSource, h]

private theorem old_edges_survive (deleted : Finset JoinedVertex) (hd : deleted.card ≤ 5) :
    ∃ x y : JoinedVertex, x ∉ deleted ∧ y ∉ deleted ∧ joinedAdj x y = true := by
  let arcs := (univ : Finset (JoinedVertex × JoinedVertex)).filter
    fun p => joinedArc p.1 p.2 = true
  let incident (x : JoinedVertex) := arcs.filter fun p => p.1 = x ∨ p.2 = x
  have hdeg : ∀ x, (incident x).card ≤ 8 := by decide
  by_contra! none
  have hs : arcs ⊆ deleted.biUnion incident := by
    intro p hp
    obtain ⟨x, y⟩ := p
    have hxy : joinedAdj x y = true := by
      simp [joinedAdj, (mem_filter.mp hp).2]
    by_cases hx : x ∈ deleted
    · exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hp, Or.inl rfl⟩⟩
    · have hy : y ∈ deleted := by
        by_contra h
        exact (none x y hx h) hxy
      exact mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨hp, Or.inr rfl⟩⟩
  have hc : 95 ≤ ∑ x ∈ deleted, (incident x).card := by
    simpa [arcs, joined_arc_count] using (card_le_card hs).trans (card_biUnion_le)
  have hu : (∑ x ∈ deleted, (incident x).card) ≤ deleted.card * 8 := by
    simpa using (sum_le_sum (s := deleted) fun x _ => hdeg x)
  omega

private def oldDeleted {t : ℕ} (D : Finset (AugmentedVertex t)) : Finset JoinedVertex :=
  univ.filter fun z => Sum.inl z ∈ D

private def newSurvivors {t : ℕ} (D : Finset (AugmentedVertex t)) :
    Finset (Bool × Fin t) :=
  univ.filter fun z => Sum.inr z ∉ D

private theorem deletion_count {t : ℕ} (D : Finset (AugmentedVertex t)) :
    (oldDeleted D).card + (2 * t - (newSurvivors D).card) = D.card := by
  let A := (oldDeleted D).map ⟨Sum.inl, Sum.inl_injective⟩
  let B := (newSurvivors D)ᶜ.map ⟨Sum.inr, Sum.inr_injective⟩
  have he : A ∪ B = D := by
    ext x
    rcases x with x | x <;> simp [A, B, oldDeleted, newSurvivors]
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, _, rfl⟩ := mem_map.mp hx
    obtain ⟨z, _, h⟩ := mem_map.mp hy
    contradiction
  rw [← he, card_union_of_disjoint hd, card_map, card_map, card_compl]
  simp [Nat.mul_comm]

private theorem old_delete_at_most_one (D : Finset JoinedVertex) (hd : D.card ≤ 1) :
    ∃ opt : Option JoinedVertex, opt.toFinset = D := by
  by_cases he : D = ∅
  · exact ⟨none, by simp [he]⟩
  · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr he
    have heq : D = {x} := by
      apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
      simpa
    exact ⟨some x, by simp [heq]⟩

/-- Removing at most t+2 vertices cannot separate the augmented graph.
The proof uses a surviving old edge only in the case where both new
sides survive but have no surviving edge between them. -/
theorem augmented_no_small_cut {t : ℕ} (ht : 0 < t)
    (deleted : Finset (AugmentedVertex t)) (hdel : deleted.card ≤ t + 2) :
    ¬ Separates augmentedAdj deleted := by
  rintro ⟨A, B, ha, hb, dis, cover, cut⟩
  have survives (x : AugmentedVertex t) : x ∉ deleted ↔ x ∈ A ∪ B := by
    simp [cover]
  have transferA {x y : AugmentedVertex t} (hx : x ∈ A) (hy : y ∉ deleted)
      (edge : augmentedAdj x y = true) : y ∈ A := by
    rcases mem_union.mp (survives y |>.mp hy) with h | h
    · exact h
    · exact False.elim (by rw [cut x hx y h] at edge; contradiction)
  have neighbor {x : AugmentedVertex t} : ∃ y ∉ deleted, augmentedAdj x y = true := by
    by_contra! none
    have hsub : augmentedNeighbors x ⊆ deleted := by
      intro y hy
      by_contra hyn
      exact none y hyn ((mem_filter.mp hy).2)
    have hmin := augmented_min_degree_lower x
    have h := card_le_card hsub
    omega
  have same (i j : Fin t) (b : Bool)
      (hi : (Sum.inr (b, i) : AugmentedVertex t) ∉ deleted)
      (hj : (Sum.inr (b, j) : AugmentedVertex t) ∉ deleted) :
      (Sum.inr (b, i) : AugmentedVertex t) ∈ A ↔ Sum.inr (b, j) ∈ A := by
    obtain ⟨z, hz, hi', hj'⟩ := new_same_side_connected b i j deleted hdel
    exact ⟨fun h => transferA (transferA h hz hi') hj ((augmented_symm _ _).trans hj'),
      fun h => transferA (transferA h hz hj') hi ((augmented_symm _ _).trans hi')⟩
  by_cases anyNew : (newSurvivors deleted).Nonempty
  · obtain ⟨⟨side, a⟩, ha'⟩ := anyNew
    have ha0 := (mem_filter.mp ha').2
    by_cases both : ∃ b : Fin t, (Sum.inr (!side, b) : AugmentedVertex t) ∉ deleted
    · obtain ⟨b, hb0⟩ := both
      have every (x : AugmentedVertex t) (hx : x ∉ deleted) :
          (x ∈ A ↔ (Sum.inr (side, a) : AugmentedVertex t) ∈ A) ∨
          (x ∈ A ↔ (Sum.inr (!side, b) : AugmentedVertex t) ∈ A) := by
        rcases x with x | ⟨s, k⟩
        · by_cases h : joinedSource x = side
          · apply Or.inr
            have he : augmentedAdj (.inl x) (.inr (!side, b)) = true := by
              cases side <;> simp [augmentedAdj, h]
            exact ⟨fun h => transferA h hb0 he, fun h => transferA h hx ((augmented_symm _ _).trans he)⟩
          · apply Or.inl
            have he : augmentedAdj (.inl x) (.inr (side, a)) = true := decide_eq_true h
            exact ⟨fun h => transferA h ha0 he, fun h => transferA h hx ((augmented_symm _ _).trans he)⟩
        · cases side <;> cases s <;> first
            | exact Or.inl (same k a _ hx ha0)
            | exact Or.inr (same k b _ hx hb0)
      have joined : (Sum.inr (side, a) : AugmentedVertex t) ∈ A ↔ Sum.inr (!side, b) ∈ A := by
        by_cases edge : ∃ i j : Fin t,
            (Sum.inr (side, i) : AugmentedVertex t) ∉ deleted ∧
            (Sum.inr (!side, j) : AugmentedVertex t) ∉ deleted ∧
            augmentedAdj (.inr (side, i)) (.inr (!side, j)) = true
        · obtain ⟨i, j, hi, hj, he⟩ := edge
          exact (same a i _ ha0 hi).trans
            ((Iff.intro (fun h => transferA h hj he) (fun h => transferA h hi ((augmented_symm _ _).trans he))).trans
              (same j b _ hj hb0))
        · have hs₁ : ((univ : Finset (Fin t)).filter fun i =>
              (Sum.inr (side, i) : AugmentedVertex t) ∉ deleted).card ≤ 2 := by
            apply le_trans _ (missingNew_neighbor_bound b)
            apply card_le_card
            intro i hi
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            by_contra hn
            apply edge
            exact ⟨i, b, (mem_filter.mp hi).2, hb0, by
              cases side <;> simp [augmentedAdj, missingNew_symm i b, hn]⟩
          have hs₂ : ((univ : Finset (Fin t)).filter fun j =>
              (Sum.inr (!side, j) : AugmentedVertex t) ∉ deleted).card ≤ 2 := by
            apply le_trans _ (missingNew_neighbor_bound a)
            apply card_le_card
            intro j hj
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            by_contra hn
            exact edge ⟨a, j, ha0, (mem_filter.mp hj).2, by cases side <;> simp [augmentedAdj, hn]⟩
          have hn : (newSurvivors deleted).card ≤ 4 := by
            have he : (newSurvivors deleted).card =
                ((univ : Finset (Fin t)).filter fun i =>
                  (Sum.inr (side, i) : AugmentedVertex t) ∉ deleted).card +
                ((univ : Finset (Fin t)).filter fun i =>
                  (Sum.inr (!side, i) : AugmentedVertex t) ∉ deleted).card := by
              simp only [newSurvivors, card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
              cases side <;> simp [card_filter, add_comm]
            omega
          have hd := deletion_count deleted
          have hOld : (oldDeleted deleted).card ≤ 5 := by omega
          obtain ⟨x, y, hx, hy, he⟩ := old_edges_survive (oldDeleted deleted) hOld
          have hx' : (Sum.inl x : AugmentedVertex t) ∉ deleted := by simpa [oldDeleted] using hx
          have hy' : (Sum.inl y : AugmentedVertex t) ∉ deleted := by simpa [oldDeleted] using hy
          have hxy : joinedSource x ≠ joinedSource y := by
            intro eq
            have h := no_same_side_edge (Sum.inl x : AugmentedVertex t) (.inl y) eq
            exact Bool.false_ne_true (h.symm.trans he)
          have connect (x y : JoinedVertex) (hx : (Sum.inl x : AugmentedVertex t) ∉ deleted)
              (hy : (Sum.inl y : AugmentedVertex t) ∉ deleted) (hxy : joinedAdj x y = true)
              (sx : joinedSource x = !side) (sy : joinedSource y = side) :
              (Sum.inr (side, a) : AugmentedVertex t) ∈ A ↔ Sum.inr (!side, b) ∈ A := by
            have xedge : augmentedAdj (Sum.inl x) (.inr (side, a)) = true := by
              cases side <;> simp [augmentedAdj, sx]
            have yedge : augmentedAdj (Sum.inl y) (.inr (!side, b)) = true := by
              cases side <;> simp [augmentedAdj, sy]
            exact ⟨fun h => transferA (transferA (transferA h hx ((augmented_symm _ _).trans xedge))
                hy hxy) hb0 yedge,
              fun h => transferA (transferA (transferA h hy ((augmented_symm _ _).trans yedge))
                hx ((augmented_symm _ _).trans hxy)) ha0 xedge⟩
          cases hs : joinedSource x <;> cases hs' : joinedSource y <;> cases side <;>
            simp_all [joinedSource] <;>
            first | exact connect x y hx' hy' he hs hs'
                  | exact connect y x hy' hx' ((augmented_symm _ _).trans he) hs' hs
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      have xmem := (survives x).2 (mem_union_left B hx)
      have ymem := (survives y).2 (mem_union_right A hy)
      have toA (w : AugmentedVertex t) (hw : w ∉ deleted) :
          w ∈ A ↔ (Sum.inr (side, a) : AugmentedVertex t) ∈ A := by
        rcases every w hw with h | h
        · exact h
        · exact h.trans joined.symm
      exact (disjoint_left.mp dis) ((toA y ymem).2 ((toA x xmem).1 hx)) hy
    · have sameAs (x : AugmentedVertex t) (hx : x ∉ deleted) :
          x ∈ A ↔ (Sum.inr (side, a) : AugmentedVertex t) ∈ A := by
        have opposite_old (v : JoinedVertex) (hv : (Sum.inl v : AugmentedVertex t) ∉ deleted)
            (hs : joinedSource v ≠ side) :
            (Sum.inl v : AugmentedVertex t) ∈ A ↔ Sum.inr (side, a) ∈ A := by
          have he : augmentedAdj (Sum.inl v) (.inr (side, a)) = true := decide_eq_true hs
          exact ⟨fun h => transferA h ha0 he,
            fun h => transferA h hv ((augmented_symm _ _).trans he)⟩
        rcases x with x | ⟨s, k⟩
        · by_cases hs : joinedSource x = side
          · obtain ⟨y, hy, he⟩ := neighbor (x := Sum.inl x)
            have hside : augmentedSource y ≠ side := by
              intro h
              have hfalse := no_same_side_edge (.inl x) y (hs.trans h.symm)
              rw [hfalse] at he
              contradiction
            rcases y with v | ⟨s, k⟩
            · exact (Iff.intro (fun h => transferA h hy he)
                (fun h => transferA h hx ((augmented_symm _ _).trans he))).trans (opposite_old v hy hside)
            · have hflip : s = !side := by cases s <;> cases side <;> simp_all [augmentedSource]
              subst s
              exact (both ⟨k, hy⟩).elim
          · exact opposite_old x hx hs
        · by_cases hs : s = side
          · subst s
            exact same k a side hx ha0
          · have hflip : s = !side := by cases s <;> cases side <;> simp_all
            subst s
            exact (both ⟨k, hx⟩).elim
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      have hax := (sameAs x ((survives x).2 (mem_union_left B hx))).1 hx
      have hay := (sameAs y ((survives y).2 (mem_union_right A hy))).2 hax
      exact disjoint_left.mp dis hay hy
  · have hzero : (newSurvivors deleted).card = 0 :=
      card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp anyNew)
    have hcount := deletion_count deleted
    have hsmall : (oldDeleted deleted).card ≤ 1 := by omega
    obtain ⟨opt, hopt⟩ := old_delete_at_most_one (oldDeleted deleted) hsmall
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    have toOld (z : AugmentedVertex t) (hz : z ∈ A ∪ B) : ∃ w, z = .inl w := by
      rcases z with z | z
      · exact ⟨z, rfl⟩
      · exact (anyNew ⟨z, mem_filter.mpr ⟨mem_univ _, (survives _).2 hz⟩⟩).elim
    obtain ⟨x, rfl⟩ := toOld x (mem_union_left B hx)
    obtain ⟨y, rfl⟩ := toOld y (mem_union_right A hy)
    have hx' : x ∉ opt.toFinset := by
      rw [hopt]
      simpa [oldDeleted] using (survives _).2 (mem_union_left B hx)
    have hy' : y ∉ opt.toFinset := by
      rw [hopt]
      simpa [oldDeleted] using (survives _).2 (mem_union_right A hy)
    have walk := joined_connected_after_one opt hx' hy'
    have hyA : (Sum.inl y : AugmentedVertex t) ∈ A := by
      induction walk with
      | refl => exact hx
      | tail _ h ih =>
          apply transferA ih _ h.2.2
          rw [hopt] at h
          simpa [oldDeleted] using h.2.1
    exact disjoint_left.mp dis hyA hy

/-- A degree-three pair sink in the old graph supplies a cut of size
(t+3), matching the lower bound above. -/
theorem augmented_cut_attained {t : ℕ} (ht : 0 < t) :
    ∃ D : Finset (AugmentedVertex t), Separates augmentedAdj D ∧ D.card = t + 3 := by
  let x : JoinedVertex := (true, pairVertex (.inl 0))
  let D := augmentedNeighbors (t := t) (.inl x)
  have hc : D.card = t + 3 := by
    rw [old_augmented_degree]
    have h : ((univ : Finset JoinedVertex).filter fun y => joinedAdj x y = true).card = 3 := by decide
    omega
  have hx : (Sum.inl x : AugmentedVertex t) ∉ D := by
    simp [D, augmentedNeighbors, no_same_side_edge]
  let B := Dᶜ.erase (Sum.inl x)
  have hb : B.Nonempty := by
    apply card_pos.mp
    dsimp [B]
    rw [card_erase_of_mem (mem_compl.mpr hx), card_compl, augmented_vertex_count, hc]
    omega
  refine ⟨D, ⟨{Sum.inl x}, B, ⟨_, mem_singleton_self _⟩, hb, ?_, ?_, ?_⟩, hc⟩
  · exact disjoint_left.mpr (fun y hy h => (mem_erase.mp h).1 (mem_singleton.mp hy))
  · simpa [B] using insert_erase (mem_compl.mpr hx)
  · intro y hy z hz
    obtain rfl := mem_singleton.mp hy
    have he : z ∉ D := mem_compl.mp (mem_erase.mp hz).2
    simpa [D, augmentedNeighbors] using he

end
end EqualBOrientations
