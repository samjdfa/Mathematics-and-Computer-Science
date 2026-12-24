import EqualBOrientations.AugmentedPath

namespace EqualBOrientations

open Finset

noncomputable section
open scoped Classical

private theorem pair_covers_small_deletion (D : Finset GadgetVertex) (hD : D.card ≤ 2)
    {x y : GadgetVertex} (hx : x ∉ D) (hy : y ∉ D) :
    ∃ a b, D ⊆ ({a, b} : Finset GadgetVertex) ∧
      x ∉ ({a, b} : Finset GadgetVertex) ∧ y ∉ ({a, b} : Finset GadgetVertex) := by
  by_cases he : D = ∅
  · have outside : ∃ a : GadgetVertex, a ≠ x ∧ a ≠ y := by
      by_contra! hn
      have hsub : (univ : Finset GadgetVertex) ⊆ {x, y} := by
        intro a _
        simpa only [mem_insert, mem_singleton] using hn a
      have hcard := card_le_card hsub
      have hsmall : ({x, y} : Finset GadgetVertex).card ≤ 2 := by
        exact (card_insert_le _ _).trans (by simp)
      rw [card_univ, gadget_card] at hcard
      omega
    obtain ⟨a, hax, hay⟩ := outside
    exact ⟨a, a, by simp [he], by simp [Ne.symm hax], by simp [Ne.symm hay]⟩
  · obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr he
    by_cases hs : D.erase a = ∅
    · have haD : D = {a} := by
        rw [← insert_erase ha, hs]
      exact ⟨a, a, by simp [haD], by simpa [haD] using hx, by simpa [haD] using hy⟩
    · obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.mpr hs
      have hsmall : (D.erase a).card ≤ 1 := by
        rw [card_erase_of_mem ha]
        omega
      have heq : D.erase a = {b} := by
        apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hb)
        simpa
      have hwhole : D = {a, b} := by rw [← insert_erase ha, heq]
      exact ⟨a, b, hwhole.le, hwhole ▸ hx, hwhole ▸ hy⟩

theorem internal_cut_bound (A B : Finset GadgetVertex)
    (ha : A.Nonempty) (hb : B.Nonempty) (dis : Disjoint A B)
    (sep : ∀ x ∈ A, ∀ y ∈ B, gadgetAdj x y = false) : (A ∪ B).card ≤ 18 := by
  by_contra! h
  let deleted := (A ∪ B)ᶜ
  have hd : deleted.card ≤ 2 := by
    simp [deleted, card_compl, gadget_card]
    omega
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  obtain ⟨a, b, hsub, hx', hy'⟩ := pair_covers_small_deletion deleted hd
    (by simp [deleted, hx]) (by simp [deleted, hy])
  have path := gadget_connected_after_two a b hx' hy'
  have yA : y ∈ A := by
    induction path with
    | refl => exact hx
    | @tail z w _ he ih =>
        have hw : w ∈ A ∪ B := by
          by_contra! hn
          exact he.2.1 (hsub (by simpa [deleted] using hn))
        rcases mem_union.mp hw with hA | hB
        · exact hA
        · have hzero := sep z ih w hB
          rw [hzero] at he
          simp at he
  exact disjoint_left.mp dis yA hy

def blockFiber {r : ℕ} (A : Finset (BlockVertices r)) (i : Fin r) : Finset GadgetVertex :=
  univ.filter fun x => (i, x) ∈ A

theorem blockFiber_union {r : ℕ} (A B : Finset (BlockVertices r)) (i : Fin r) :
    blockFiber (A ∪ B) i = blockFiber A i ∪ blockFiber B i := by
  ext x
  simp [blockFiber]

theorem union_card_two_blocks {r : ℕ} (A : Finset (BlockVertices r)) {i j : Fin r}
    (hne : i ≠ j) (cover : ∀ x ∈ A, x.1 = i ∨ x.1 = j) :
    A.card = (blockFiber A i).card + (blockFiber A j).card := by
  let e (k : Fin r) : GadgetVertex ↪ BlockVertices r :=
    ⟨fun x => (k, x), by intro x y he; exact congrArg Prod.snd he⟩
  have he : (blockFiber A i).map (e i) ∪ (blockFiber A j).map (e j) = A := by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨z, hz, rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp hz).2
      · obtain ⟨z, hz, rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp hz).2
    · intro hx
      obtain ⟨k, v⟩ := x
      rcases cover (k, v) hx with rfl | rfl
      · exact mem_union_left _ (mem_map.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩)
      · exact mem_union_right _ (mem_map.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩)
  have hd : Disjoint ((blockFiber A i).map (e i)) ((blockFiber A j).map (e j)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨z, _, rfl⟩ := mem_map.mp hx
    obtain ⟨y, _, h⟩ := mem_map.mp hy
    exact hne (congrArg Prod.fst h.symm)
  rw [← he, card_union_of_disjoint hd, card_map, card_map]

/-- All retained sets separated into two nonempty groups of block
vertices have size at most nineteen. -/
theorem block_cut_bound {r s : ℕ} (d : Fin r → Bool)
    (A B : Finset (BlockVertices r)) (ha : A.Nonempty) (hb : B.Nonempty)
    (dis : Disjoint A B)
    (sep : ∀ x ∈ A, ∀ y ∈ B, denseAdj (s := s) d (.inl x) (.inl y) = false) :
    (A ∪ B).card ≤ 19 := by
  by_cases one : ∃ i, ∀ x ∈ A ∪ B, x.1 = i
  · obtain ⟨i, hi⟩ := one
    let e : GadgetVertex ↪ BlockVertices r :=
      ⟨fun x => (i, x), by intro x y h; exact congrArg Prod.snd h⟩
    have he : (blockFiber (A ∪ B) i).map e = A ∪ B := by
      ext x
      constructor
      · intro h
        obtain ⟨z, hz, rfl⟩ := mem_map.mp h
        exact (mem_filter.mp hz).2
      · intro hx
        obtain ⟨j, v⟩ := x
        have hij := hi (j, v) hx
        change j = i at hij
        subst j
        exact mem_map.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
    have hna : (blockFiber A i).Nonempty := by
      obtain ⟨⟨j, x⟩, hx⟩ := ha
      have hj := hi (j, x) (mem_union_left B hx)
      change j = i at hj
      subst j
      exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    have hnb : (blockFiber B i).Nonempty := by
      obtain ⟨⟨j, x⟩, hx⟩ := hb
      have hj := hi (j, x) (mem_union_right A hx)
      change j = i at hj
      subst j
      exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    have hd : Disjoint (blockFiber A i) (blockFiber B i) := disjoint_left.mpr
      fun x hx hy => (disjoint_left.mp dis) (mem_filter.mp hx).2 (mem_filter.mp hy).2
    rw [← he, card_map, blockFiber_union]
    apply (internal_cut_bound _ _ hna hnb hd ?_).trans (by omega)
    intro x hx y hy
    rw [← within_block_denseAdj (s := s) d i]
    exact sep _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2
  · have two : ∃ x ∈ A ∪ B, ∃ y ∈ A ∪ B, x.1 < y.1 := by
      obtain ⟨x, hx⟩ := ha
      have hy : ∃ y ∈ A ∪ B, y.1 ≠ x.1 := by
        by_contra! hh
        exact one ⟨x.1, hh⟩
      obtain ⟨y, hy, hne⟩ := hy
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨y, hy, x, mem_union_left B hx, h⟩
      · exact ⟨x, mem_union_left B hx, y, hy, h⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := two
    let i := x.1
    let j := y.1
    have hj : j.val = i.val + 1 := separated_blocks_are_consecutive d A B ha hb sep hx hy hxy
    have cover (z : BlockVertices r) (hz : z ∈ A ∪ B) : z.1 = i ∨ z.1 = j := by
      rcases lt_trichotomy z.1 i with h | h | h
      · have le := separated_blocks_are_consecutive d A B ha hb sep hz hy (h.trans hxy)
        change z.1.val < i.val at h
        omega
      · exact Or.inl h
      · have he := separated_blocks_are_consecutive d A B ha hb sep hx hz h
        exact Or.inr (Fin.ext (he.trans hj.symm))
    have hsum := union_card_two_blocks (A ∪ B) (ne_of_lt hxy) cover
    rw [blockFiber_union, blockFiber_union] at hsum
    let AL := blockFiber A i
    let AR := blockFiber A j
    let BL := blockFiber B i
    let BR := blockFiber B j
    have cuts (u v : Fin r) (x ∈ blockFiber A u) (y ∈ blockFiber B v) :
        denseAdj (s := s) d (.inl (u, x)) (.inl (v, y)) = false :=
      sep _ (mem_filter.mp ‹x ∈ blockFiber A u›).2 _ (mem_filter.mp ‹y ∈ blockFiber B v›).2
    have hcut (U V W Z : Finset GadgetVertex) :
        U.Nonempty → V.Nonempty → W.Nonempty → Z.Nonempty →
        (∀ x ∈ U, ∀ y ∈ Z, denseAdj (s := s) d (.inl (i, x)) (.inl (j, y)) = false) →
        (∀ x ∈ W, ∀ y ∈ V, denseAdj (s := s) d (.inl (i, x)) (.inl (j, y)) = false) →
          (U ∪ W).card + (V ∪ Z).card ≤ 19 := by
      intro a b c e f g
      exact (cut_both_sides_both_blocks d hxy _ _ _ _ a c b e f g).trans (by omega)
    have side (Q : Finset (BlockVertices r)) (hn : Q.Nonempty) (hQ : Q ⊆ A ∪ B)
        (he : blockFiber Q j = ∅) : (blockFiber Q i).Nonempty := by
      obtain ⟨⟨z, v⟩, hv⟩ := hn
      rcases cover (z, v) (hQ hv) with hl | hr
      · change z = i at hl
        subst z
        exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
      · change z = j at hr
        subst z
        have hm : v ∈ blockFiber Q j := mem_filter.mpr ⟨mem_univ _, hv⟩
        rw [he] at hm
        simp at hm
    have side' (Q : Finset (BlockVertices r)) (hn : Q.Nonempty) (hQ : Q ⊆ A ∪ B)
        (he : blockFiber Q i = ∅) : (blockFiber Q j).Nonempty := by
      obtain ⟨⟨z, v⟩, hv⟩ := hn
      rcases cover (z, v) (hQ hv) with hl | hr
      · change z = i at hl
        subst z
        have hm : v ∈ blockFiber Q i := mem_filter.mpr ⟨mem_univ _, hv⟩
        rw [he] at hm
        simp at hm
      · change z = j at hr
        subst z
        exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
    have rightExists : (AR ∪ BR).Nonempty :=
      ⟨y.2, by rw [← blockFiber_union]; exact mem_filter.mpr ⟨mem_univ _, hy⟩⟩
    have leftExists : (AL ∪ BL).Nonempty :=
      ⟨x.2, by rw [← blockFiber_union]; exact mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    change (A ∪ B).card = (AL ∪ BL).card + (AR ∪ BR).card at hsum
    rw [hsum]
    by_cases hAL : AL.Nonempty
    · by_cases hAR : AR.Nonempty
      · by_cases hBL : BL.Nonempty
        · by_cases hBR : BR.Nonempty
          · exact hcut _ _ _ _ hAL hAR hBL hBR
              (fun x hx y hy => cuts i j x hx y hy)
              (fun x hx y hy => (Bool.or_comm _ _).trans (cuts j i y hy x hx))
          · have he := not_nonempty_iff_eq_empty.mp hBR
            rw [he, union_empty, union_comm AL BL]
            exact left_block_cut_bound d hxy _ _ _ hBL hAR
              (fun x hx y hy => (Bool.or_comm _ _).trans (cuts i i y hy x hx))
              (fun x hx y hy => (Bool.or_comm _ _).trans (cuts j i y hy x hx))
        · have he := not_nonempty_iff_eq_empty.mp hBL
          have hBR : BR.Nonempty := side' B hb subset_union_right he
          rw [he, union_empty, union_comm AR BR, add_comm]
          exact (right_block_cut_bound d hxy _ _ _ hBR hAL
            (fun x hx y hy => (Bool.or_comm _ _).trans (cuts j j y hy x hx))
            (fun x hx y hy => cuts i j y hy x hx)).trans (by omega)
      · have he := not_nonempty_iff_eq_empty.mp hAR
        have hBR : BR.Nonempty := by simpa [he] using rightExists
        rw [he, empty_union]
        exact left_block_cut_bound d hxy _ _ _ hAL hBR
          (fun x hx y hy => cuts i i x hx y hy) (fun x hx y hy => cuts i j x hx y hy)
    · have he := not_nonempty_iff_eq_empty.mp hAL
      have hAR : AR.Nonempty := side' A ha subset_union_left he
      have hBL : BL.Nonempty := by simpa [he] using leftExists
      rw [he, empty_union, add_comm]
      exact (right_block_cut_bound d hxy _ _ _ hAR hBL
        (fun x hx y hy => cuts j j x hx y hy)
        (fun x hx y hy => (Bool.or_comm _ _).trans (cuts j i x hx y hy))).trans (by omega)

/-- The largest disconnected retained set has nineteen vertices. The
upper bound applies to all partitions of retained vertices into two
nonempty sides. -/
theorem dense_separated_upper {r s : ℕ} (d : Fin r → Bool) (hr : 0 < r)
    (A B : Finset (DenseVertex r s)) (ha : A.Nonempty) (hb : B.Nonempty)
    (dis : Disjoint A B)
    (sep : ∀ x ∈ A, ∀ y ∈ B, denseAdj d x y = false) :
    A.card + B.card ≤ 19 := by
  by_cases extraA : ∃ i : Fin s, Sum.inr i ∈ A
  · obtain ⟨i, hi⟩ := extraA
    by_cases extraB : ∃ j : Fin s, Sum.inr j ∈ B
    · obtain ⟨j, hj⟩ := extraB
      exact (cut_with_two_extras d hr A B dis sep hi hj).trans (by omega)
    · exact (cut_with_one_extra_side d hr A B dis hb sep hi
        (fun j hj => extraB ⟨j, hj⟩)).trans (by omega)
  by_cases extraB : ∃ j : Fin s, Sum.inr j ∈ B
  · obtain ⟨j, hj⟩ := extraB
    rw [add_comm]
    apply (cut_with_one_extra_side d hr B A dis.symm ha _ hj
      (fun i hi => extraA ⟨i, hi⟩)).trans (by omega)
    intro x hx y hy
    exact (Bool.or_comm _ _).trans (sep y hy x hx)
  let AA := (univ : Finset (BlockVertices r)).filter fun x => Sum.inl x ∈ A
  let BB := (univ : Finset (BlockVertices r)).filter fun x => Sum.inl x ∈ B
  let em : BlockVertices r ↪ DenseVertex r s := ⟨Sum.inl, Sum.inl_injective⟩
  have hMap (C : Finset (DenseVertex r s)) (hC : ¬ ∃ i : Fin s, Sum.inr i ∈ C) :
      ((univ : Finset (BlockVertices r)).filter fun x => Sum.inl x ∈ C).map em = C := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hv).2
    · intro hx
      rcases x with v | j
      · exact mem_map.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
      · exact (hC ⟨j, hx⟩).elim
  have hAA : AA.map em = A := hMap A extraA
  have hBB : BB.map em = B := hMap B extraB
  have hAN : AA.Nonempty := by
    obtain ⟨x, hx⟩ := ha
    rw [← hAA] at hx
    obtain ⟨v, hv, _⟩ := mem_map.mp hx
    exact ⟨v, hv⟩
  have hBN : BB.Nonempty := by
    obtain ⟨x, hx⟩ := hb
    rw [← hBB] at hx
    obtain ⟨v, hv, _⟩ := mem_map.mp hx
    exact ⟨v, hv⟩
  have hdis : Disjoint AA BB := disjoint_left.mpr fun x hx hy =>
    (disjoint_left.mp dis) (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have he := block_cut_bound d AA BB hAN hBN hdis
    (fun x hx y hy => sep _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2)
  rw [card_union_of_disjoint hdis] at he
  rw [← hAA, ← hBB, card_map, card_map]
  exact he

/-- An attained maximum size for a nontrivial separation. Subtracting
from the full vertex count gives the exact minimum deletion size. -/
theorem dense_max_separated {r s : ℕ} (d : Fin r → Bool) (hr : 2 ≤ r) :
    (∀ A B : Finset (DenseVertex r s), A.Nonempty → B.Nonempty → Disjoint A B →
      (∀ x ∈ A, ∀ y ∈ B, denseAdj d x y = false) → A.card + B.card ≤ 19) ∧
    ∃ A B : Finset (DenseVertex r s), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      (∀ x ∈ A, ∀ y ∈ B, denseAdj d x y = false) ∧ A.card + B.card = 19 := by
  refine ⟨dense_separated_upper d (by omega), ?_⟩
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  let x : DenseVertex r s := .inl (i, auxiliaryVertex 0)
  let C := retainedCutWitness (s := s) i j 0
  have hne : i ≠ j := by
    intro he
    have := congrArg Fin.val he
    simp [i, j] at this
  have hcard : C.card = 19 := retainedCutWitness_card hne 0
  have hnext : j.val = i.val + 1 := rfl
  have ⟨hx, isolated⟩ := retainedCutWitness_isolated d hnext 0
  have hc : (C.erase x).card = 18 := by
    rw [card_erase_of_mem hx, hcard]
  refine ⟨{x}, C.erase x, ⟨x, mem_singleton_self _⟩, card_pos.mp (by omega),
    disjoint_left.mpr (fun y hy hz => ?_), ?_, by simp [hc]⟩
  · exact (mem_erase.mp hz).1 (mem_singleton.mp hy)
  · intro y hy z hz
    have he := mem_singleton.mp hy
    subst y
    exact isolated z (mem_erase.mp hz).2

end
end EqualBOrientations
