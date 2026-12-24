import EqualBOrientations.DenseTheorem

namespace EqualBOrientations

open Finset

noncomputable section
open scoped Classical

def internalNonneighbors (x : GadgetVertex) : Finset GadgetVertex :=
  univ.filter fun y => gadgetAdj x y = false

def rootsInBlock : Finset GadgetVertex := univ.filter fun x => isRoot x = true

private theorem rootsInBlock_card : rootsInBlock.card = 4 := by decide

private theorem auxiliary_recognize :
    ∀ x : GadgetVertex, isAuxiliary x = true → ∃ c, x = auxiliaryVertex c := by decide

private theorem auxiliary_independent :
    ∀ x y : GadgetVertex, isAuxiliary x = true → isAuxiliary y = true → gadgetAdj x y = false := by decide

private theorem auxiliary_nonneighbors_injective :
    ∀ a b : Fin 3,
      internalNonneighbors (auxiliaryVertex a) =
        internalNonneighbors (auxiliaryVertex b) → a = b := by decide

/-- Equality in the only consecutive-block case that can retain
nineteen vertices. All local nonneighbors and all successor roots are
retained, and the separated side is a singleton. -/
theorem left_block_cut_equality {r s : ℕ} (d : Fin r → Bool) {i j : Fin r}
    (hij : i < j) (A B C : Finset GadgetVertex) (ha : A.Nonempty) (hc : C.Nonempty)
    (left : ∀ a ∈ A, ∀ b ∈ B, denseAdj (s := s) d (.inl (i, a)) (.inl (i, b)) = false)
    (across : ∀ a ∈ A, ∀ c ∈ C, denseAdj (s := s) d (.inl (i, a)) (.inl (j, c)) = false)
    (full : (A ∪ B).card + C.card = 19) :
    ∃ c : Fin 3, j.val = i.val + 1 ∧ A = {auxiliaryVertex c} ∧
      A ∪ B = internalNonneighbors (auxiliaryVertex c) ∧ C = rootsInBlock := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨z, hz⟩ := hc
  have hnext := ((across_blocks_missing d hij a z).mp (across a ha z hz)).1
  have haux (x : GadgetVertex) (hx : x ∈ A) : isAuxiliary x = true :=
    ((across_blocks_missing d hij x z).mp (across x hx z hz)).2.1
  have hroots : C ⊆ rootsInBlock := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, ((across_blocks_missing d hij a x).mp (across a ha x hx)).2.2⟩
  have hC := card_le_card hroots
  rw [rootsInBlock_card] at hC
  have all (c : Fin 3) (hc : auxiliaryVertex c ∈ A) :
      A ∪ B ⊆ internalNonneighbors (auxiliaryVertex c) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hx with hA | hB
    · exact auxiliary_independent _ _ (haux _ hc) (haux _ hA)
    · rw [← within_block_denseAdj (s := s) d i]
      exact left _ hc _ hB
  obtain ⟨c, rfl⟩ := auxiliary_recognize a (haux a ha)
  have hlocal (b : Fin 3) : (internalNonneighbors (auxiliaryVertex b)).card = 15 :=
    auxiliary_nonneighbors_card b
  have hAB := card_le_card (all c ha)
  rw [hlocal] at hAB
  have hl : (A ∪ B).card = 15 := by omega
  have hR : C = rootsInBlock := eq_of_subset_of_card_le hroots (by rw [rootsInBlock_card]; omega)
  have hL (b : Fin 3) (hb : auxiliaryVertex b ∈ A) :
      A ∪ B = internalNonneighbors (auxiliaryVertex b) :=
    eq_of_subset_of_card_le (all b hb) (by rw [hlocal, hl])
  refine ⟨c, hnext, ?_, hL c ha, hR⟩
  apply subset_antisymm _ (singleton_subset_iff.mpr ha)
  intro x hx
  obtain ⟨b, rfl⟩ := auxiliary_recognize x (haux x hx)
  have he := auxiliary_nonneighbors_injective b c ((hL b hx).symm.trans (hL c ha))
  simp [he]

def openNeighborhood {r s : ℕ} (d : Fin r → Bool) (v : DenseVertex r s) :
    Finset (DenseVertex r s) := univ.filter fun x => denseAdj d v x = true

theorem retainedCutWitness_eq_compl_neighborhood {r s : ℕ} (d : Fin r → Bool)
    {i j : Fin r} (hnext : j.val = i.val + 1) (c : Fin 3) :
    retainedCutWitness (s := s) i j c = (openNeighborhood d (.inl (i, auxiliaryVertex c)))ᶜ := by
  ext x
  constructor
  · intro hx
    have he := (retainedCutWitness_isolated d hnext c).2 x hx
    simp [openNeighborhood, he]
  · intro hx
    have hmiss : denseAdj d (.inl (i, auxiliaryVertex c)) x = false := by
      simpa [openNeighborhood] using hx
    rcases x with ⟨k, v⟩ | e
    · rcases lt_trichotomy k i with h | rfl | h
      · have hsym : denseAdj (s := s) d (.inl (k, v)) (.inl (i, auxiliaryVertex c)) = false :=
          (Bool.or_comm _ _).trans hmiss
        have bad := ((across_blocks_missing d h v (auxiliaryVertex c)).mp hsym).2.2
        exact (Bool.false_ne_true bad).elim
      · apply mem_union_left
        exact mem_map.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, (within_block_denseAdj d i _ _).symm.trans hmiss⟩, rfl⟩
      · obtain ⟨hk, _, hv⟩ := (across_blocks_missing d h (auxiliaryVertex c) v).mp hmiss
        have heq : k = j := Fin.ext (hk.trans hnext.symm)
        subst k
        have hr : ∃ a : Fin 4, v = rootVertex a := by
          have finite : ∀ x : GadgetVertex, isRoot x = true → ∃ a, x = rootVertex a := by decide
          exact finite v hv
        obtain ⟨a, rfl⟩ := hr
        apply mem_union_right
        exact mem_map.mpr ⟨a, mem_univ _, rfl⟩
    · have hij : i < j := by change i.val < j.val; omega
      have hlast : i.val + 1 ≠ r := by omega
      have he : denseAdj (s := s) d (.inl (i, auxiliaryVertex c)) (.inr e) = true := by
        simp [denseAdj, denseArc, partIndex, omitted, hlast, show i.val < r + e.val by omega]
      rw [he] at hmiss
      contradiction

theorem cut_neighborhood_distinct {r s : ℕ} (d : Fin r → Bool) (i j : Fin r) (a b : Fin 3)
    (he : openNeighborhood (s := s) d (.inl (i, auxiliaryVertex a)) =
          openNeighborhood d (.inl (j, auxiliaryVertex b))) : i = j ∧ a = b := by
  have hii : i = j := by
    by_contra hne
    have cross : denseAdj (s := s) d (.inl (i, auxiliaryVertex a)) (.inl (j, auxiliaryVertex b)) = true := by
      rcases lt_or_gt_of_ne hne with h | h
      · cases hk : denseAdj (s := s) d (.inl (i, auxiliaryVertex a)) (.inl (j, auxiliaryVertex b))
        · have bad := ((across_blocks_missing d h (auxiliaryVertex a) (auxiliaryVertex b)).mp hk).2.2
          exact (Bool.false_ne_true bad).elim
        · rfl
      · have hh : denseAdj (s := s) d (.inl (j, auxiliaryVertex b)) (.inl (i, auxiliaryVertex a)) = true := by
          cases hk : denseAdj (s := s) d (.inl (j, auxiliaryVertex b)) (.inl (i, auxiliaryVertex a))
          · have bad := ((across_blocks_missing d h (auxiliaryVertex b) (auxiliaryVertex a)).mp hk).2.2
            exact (Bool.false_ne_true bad).elim
          · rfl
        exact (Bool.or_comm _ _).trans hh
    have hm : Sum.inl (j, auxiliaryVertex b) ∈ openNeighborhood (s := s) d (.inl (j, auxiliaryVertex b)) :=
      he ▸ mem_filter.mpr ⟨mem_univ _, cross⟩
    have self := (mem_filter.mp hm).2
    rw [within_block_denseAdj] at self
    rw [auxiliary_independent _ _ rfl rfl] at self
    contradiction
  subst j
  refine ⟨rfl, auxiliary_nonneighbors_injective a b ?_⟩
  ext x
  have hmem := congrArg (fun T : Finset (DenseVertex r s) => Sum.inl (i, x) ∈ T) he
  have hab : (gadgetAdj (auxiliaryVertex a) x = true) ↔
      (gadgetAdj (auxiliaryVertex b) x = true) := by simpa [openNeighborhood, within_block_denseAdj] using hmem
  simpa [internalNonneighbors] using not_congr hab

private theorem denseAdj_flip {r s : ℕ} (d : Fin r → Bool) (x y : DenseVertex r s) :
    denseAdj d x y = denseAdj d y x := Bool.or_comm _ _

private theorem retained_two_blocks {r s : ℕ} (d : Fin r → Bool)
    (A B : Finset (BlockVertices r)) (ha : A.Nonempty) (hb : B.Nonempty)
    (dis : Disjoint A B)
    (sep : ∀ x ∈ A, ∀ y ∈ B, denseAdj (s := s) d (.inl x) (.inl y) = false)
    (size : (A ∪ B).card = 19) :
    ∃ i j : Fin r, i < j ∧ (blockFiber (A ∪ B) i).Nonempty ∧
      (blockFiber (A ∪ B) j).Nonempty ∧ ∀ x ∈ A ∪ B, x.1 = i ∨ x.1 = j := by
  have singleImpossible : ¬ ∃ i, ∀ x ∈ A ∪ B, x.1 = i := by
    rintro ⟨i, cover⟩
    let emb : GadgetVertex ↪ BlockVertices r :=
      ⟨fun x => (i, x), fun _ _ h => congrArg Prod.snd h⟩
    have represent (C : Finset (BlockVertices r)) (hC : C ⊆ A ∪ B) :
        (blockFiber C i).map emb = C := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp hy).2
      · intro hx
        rcases x with ⟨j, y⟩
        have hj : j = i := cover (j, y) (hC hx)
        subst j
        exact mem_map.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
    have hA : (blockFiber A i).Nonempty := by simpa [← represent A subset_union_left] using ha
    have hB : (blockFiber B i).Nonempty := by simpa [← represent B subset_union_right] using hb
    have hdis : Disjoint (blockFiber A i) (blockFiber B i) := disjoint_left.mpr
      fun x hx hy => disjoint_left.mp dis (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have hcut := internal_cut_bound _ _ hA hB hdis (fun x hx y hy => by
      rw [← within_block_denseAdj (s := s) d i]
      exact sep _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2)
    rw [← blockFiber_union, ← card_map (f := emb), represent (A ∪ B) (Subset.refl _), size] at hcut
    omega
  obtain ⟨x, hxA⟩ := ha
  have hx := mem_union_left B hxA
  have other : ∃ y ∈ A ∪ B, y.1 ≠ x.1 := by
    by_contra! h
    exact singleImpossible ⟨x.1, h⟩
  obtain ⟨y, hy, hne⟩ := other
  have aux (x y : BlockVertices r) (hx : x ∈ A ∪ B) (hy : y ∈ A ∪ B) (hxy : x.1 < y.1) :
      ∃ i j : Fin r, i < j ∧ (blockFiber (A ∪ B) i).Nonempty ∧
        (blockFiber (A ∪ B) j).Nonempty ∧ ∀ z ∈ A ∪ B, z.1 = i ∨ z.1 = j := by
    refine ⟨x.1, y.1, hxy, ⟨x.2, ?_⟩, ⟨y.2, ?_⟩, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, hx⟩
    · exact mem_filter.mpr ⟨mem_univ _, hy⟩
    · intro z hz
      have hj := separated_blocks_are_consecutive d A B ha hb sep hx hy hxy
      rcases lt_trichotomy z.1 x.1 with h | h | h
      · have hn := separated_blocks_are_consecutive d A B ha hb sep hz hy (h.trans hxy)
        change z.1.val < x.1.val at h
        omega
      · exact Or.inl h
      · exact Or.inr (Fin.ext ((separated_blocks_are_consecutive d A B ha hb sep hx hz h).trans hj.symm))
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux y x hy hx h
  · exact aux x y hx hy h

theorem retained_cut_equality {r s : ℕ} (d : Fin r → Bool)
    (A B : Finset (BlockVertices r)) (ha : A.Nonempty) (hb : B.Nonempty)
    (dis : Disjoint A B)
    (sep : ∀ x ∈ A, ∀ y ∈ B, denseAdj (s := s) d (.inl x) (.inl y) = false)
    (size : (A ∪ B).card = 19) :
    ∃ i j : Fin r, ∃ c : Fin 3, j.val = i.val + 1 ∧
      (A ∪ B).map (⟨Sum.inl, Sum.inl_injective⟩ : BlockVertices r ↪ DenseVertex r s) =
        retainedCutWitness i j c := by
  obtain ⟨i, j, hij, hi, hj, cover⟩ := retained_two_blocks d A B ha hb dis sep size
  let AL := blockFiber A i
  let AR := blockFiber A j
  let BL := blockFiber B i
  let BR := blockFiber B j
  have hsize : (AL ∪ BL).card + (AR ∪ BR).card = 19 := by
    rw [← blockFiber_union, ← blockFiber_union, ← union_card_two_blocks (A ∪ B) (ne_of_lt hij) cover, size]
  have left : (AL ∪ BL).Nonempty := by simpa [AL, BL, ← blockFiber_union] using hi
  have right : (AR ∪ BR).Nonempty := by simpa [AR, BR, ← blockFiber_union] using hj
  have cc {a b : Fin r} {x y : GadgetVertex} (hx : x ∈ blockFiber A a) (hy : y ∈ blockFiber B b) :
      denseAdj (s := s) d (.inl (a, x)) (.inl (b, y)) = false :=
    sep _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2
  have side (Q : Finset (BlockVertices r)) (hq : Q.Nonempty) (hs : Q ⊆ A ∪ B)
      (hn : ¬ (blockFiber Q i).Nonempty) : (blockFiber Q j).Nonempty := by
    obtain ⟨⟨k, x⟩, hx⟩ := hq
    rcases cover (k, x) (hs hx) with he | he
    · subst k
      exact (hn ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩).elim
    · subst k
      exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  have hAL : AL.Nonempty := by
    by_contra hn
    have hAR := side A ha subset_union_left hn
    have he : AL = ∅ := not_nonempty_iff_eq_empty.mp hn
    have hBL : BL.Nonempty := by simpa [he] using left
    have hs := right_block_cut_bound d hij AR BR BL hAR hBL
      (fun x hx y hy => cc hx hy)
      (fun x hx y hy => (denseAdj_flip d _ _).trans (cc hx hy))
    rw [he, empty_union] at hsize
    omega
  have hBL : BL.Nonempty := by
    by_contra hn
    have hBR := side B hb subset_union_right hn
    have he : BL = ∅ := not_nonempty_iff_eq_empty.mp hn
    have hs := right_block_cut_bound d hij BR AR AL hBR hAL
      (fun x hx y hy => (denseAdj_flip d _ _).trans (cc hy hx))
      (fun x hx y hy => cc hy hx)
    rw [he, union_empty, union_comm AR BR] at hsize
    omega
  have oneRight :
      ∃ c : Fin 3, j.val = i.val + 1 ∧
        blockFiber (A ∪ B) i = internalNonneighbors (auxiliaryVertex c) ∧
        blockFiber (A ∪ B) j = rootsInBlock := by
    by_cases hAR : AR.Nonempty
    · have hBR : ¬ BR.Nonempty := by
        intro hBR
        have hs := cut_both_sides_both_blocks d hij AL BL AR BR hAL hBL hAR hBR
          (fun x hx y hy => cc hx hy)
          (fun x hx y hy => (denseAdj_flip d _ _).trans (cc hy hx))
        omega
      have he : BR = ∅ := not_nonempty_iff_eq_empty.mp hBR
      rw [he, union_empty, union_comm AL BL] at hsize
      obtain ⟨c, hnext, _, hL, hR⟩ := left_block_cut_equality d hij BL AL AR hBL hAR
        (fun x hx y hy => (denseAdj_flip d _ _).trans (cc hy hx))
        (fun x hx y hy => (denseAdj_flip d _ _).trans (cc hy hx)) hsize
      refine ⟨c, hnext, ?_, ?_⟩
      · simpa [blockFiber_union, ← union_comm AL BL] using hL
      · simpa [blockFiber_union, ← show blockFiber B j = BR from rfl, he] using hR
    · have he : AR = ∅ := not_nonempty_iff_eq_empty.mp hAR
      have hBR : BR.Nonempty := by simpa [he] using right
      rw [he, empty_union] at hsize
      obtain ⟨c, hnext, _, hL, hR⟩ := left_block_cut_equality d hij AL BL BR hAL hBR
        (fun x hx y hy => cc hx hy) (fun x hx y hy => cc hx hy) hsize
      exact ⟨c, hnext, by simpa [blockFiber_union] using hL,
        by simpa [blockFiber_union, ← show blockFiber A j = AR from rfl, he] using hR⟩
  obtain ⟨c, hnext, hL, hR⟩ := oneRight
  refine ⟨i, j, c, hnext, ?_⟩
  have roots_exact : ∀ x : GadgetVertex, isRoot x = true ↔ ∃ a, x = rootVertex a := by decide
  ext x
  constructor
  · intro hx
    obtain ⟨⟨z, v⟩, hv, rfl⟩ := mem_map.mp hx
    rcases cover (z, v) hv with hz | hz
    · subst z
      apply mem_union_left
      exact mem_map.mpr ⟨v, hL ▸ mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩
    · subst z
      have hm : v ∈ rootsInBlock := hR ▸ (mem_filter.mpr ⟨mem_univ _, hv⟩ : v ∈ blockFiber (A ∪ B) j)
      obtain ⟨a, rfl⟩ := (roots_exact v).mp (mem_filter.mp hm).2
      apply mem_union_right
      exact mem_map.mpr ⟨a, mem_univ _, rfl⟩
  · intro hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
      have hm : v ∈ blockFiber (A ∪ B) i := by simpa [hL, internalNonneighbors] using hv
      exact mem_map.mpr ⟨(i, v), (mem_filter.mp hm).2, rfl⟩
    · obtain ⟨a, _, rfl⟩ := mem_map.mp hx
      have hr : rootVertex a ∈ rootsInBlock := mem_filter.mpr ⟨mem_univ _, rfl⟩
      have hm : rootVertex a ∈ blockFiber (A ∪ B) j := by simpa [hR] using hr
      exact mem_map.mpr ⟨(j, rootVertex a), (mem_filter.mp hm).2, rfl⟩

/-- The full minimum-cut characterization for the dense construction. -/
theorem dense_minimum_cut_iff {r s : ℕ} (d : Fin r → Bool) (hr : 2 ≤ r)
    (D : Finset (DenseVertex r s)) :
    (Separates (denseAdj d) D ∧ D.card = 21 * r + s - 19) ↔
      ∃ i : Fin r, i.val + 1 < r ∧ ∃ c : Fin 3,
        D = openNeighborhood d (.inl (i, auxiliaryVertex c)) := by
  constructor
  · rintro ⟨⟨A, B, ha, hb, dis, cover, sep⟩, hd⟩
    have n : 19 ≤ 21 * r + s := by omega
    have hsize : A.card + B.card = 19 := by
      have he := congrArg Finset.card cover
      rw [card_union_of_disjoint dis, card_compl, dense_card, hd] at he
      omega
    have no_extras (U V : Finset (DenseVertex r s)) (hV : V.Nonempty)
        (hdis : Disjoint U V) (cut : ∀ x ∈ U, ∀ y ∈ V, denseAdj d x y = false)
        (hsize : U.card + V.card = 19) : ∀ i : Fin s, Sum.inr i ∉ U := by
      intro i hi
      by_cases h : ∃ j : Fin s, Sum.inr j ∈ V
      · obtain ⟨j, hj⟩ := h
        have hs := cut_with_two_extras d (by omega) U V hdis cut hi hj
        omega
      · have hs := cut_with_one_extra_side d (by omega) U V hdis hV cut hi (fun j hj => h ⟨j, hj⟩)
        omega
    let emb : BlockVertices r ↪ DenseVertex r s := ⟨Sum.inl, Sum.inl_injective⟩
    let pull (U : Finset (DenseVertex r s)) := (univ : Finset (BlockVertices r)).filter
      fun a => Sum.inl a ∈ U
    have img (U : Finset (DenseVertex r s)) (h : ∀ i : Fin s, Sum.inr i ∉ U) : (pull U).map emb = U := by
      ext x
      constructor
      · intro hx
        obtain ⟨z, hz, rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp hz).2
      · intro hx
        rcases x with x | j
        · exact mem_map.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
        · exact (h j hx).elim
    have ma := img A (no_extras A B hb dis sep hsize)
    have mb := img B (no_extras B A ha dis.symm
      (fun y hy x hx => (denseAdj_flip d _ _).trans (sep x hx y hy)) (by omega))
    have hmap : ((pull A) ∪ (pull B)).map emb = A ∪ B := by rw [map_union, ma, mb]
    have hpart : ((pull A) ∪ (pull B)).card = 19 := by
      rw [← card_map (f := emb), hmap, card_union_of_disjoint dis, hsize]
    have hpa : (pull A).Nonempty := by simpa [← ma] using ha
    have hpb : (pull B).Nonempty := by simpa [← mb] using hb
    have hpd : Disjoint (pull A) (pull B) := disjoint_left.mpr
      fun x hx hy => disjoint_left.mp dis (mem_filter.mp hx).2 (mem_filter.mp hy).2
    obtain ⟨i, j, c, hnext, he⟩ := retained_cut_equality d _ _ hpa hpb hpd
      (fun x hx y hy => sep _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2) hpart
    change ((pull A ∪ pull B).map emb) = _ at he
    rw [hmap, cover, retainedCutWitness_eq_compl_neighborhood d hnext c] at he
    refine ⟨i, hnext ▸ j.isLt, c, ?_⟩
    simpa only [compl_compl] using congrArg Finset.compl he
  · rintro ⟨i, hi, c, rfl⟩
    let j : Fin r := ⟨i.val + 1, hi⟩
    let x : DenseVertex r s := .inl (i, auxiliaryVertex c)
    let C := retainedCutWitness (s := s) i j c
    have hne : i ≠ j := by intro he; have hv := congrArg Fin.val he; simp [j] at hv
    have hC : C.card = 19 := retainedCutWitness_card hne c
    have hnext : j.val = i.val + 1 := rfl
    have he : C = (openNeighborhood d x)ᶜ :=
      retainedCutWitness_eq_compl_neighborhood d hnext c
    obtain ⟨hx, isolated⟩ := retainedCutWitness_isolated d hnext c
    have hrest : (C.erase x).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem hx, hC]
      decide
    refine ⟨⟨{x}, C.erase x, ⟨x, mem_singleton_self _⟩, hrest, ?_, ?_, ?_⟩, ?_⟩
    · exact disjoint_left.mpr fun y hy hz => (mem_erase.mp hz).1 (mem_singleton.mp hy)
    · rw [← he]
      simpa only [singleton_union] using insert_erase hx
    · intro a ha b hb
      obtain rfl := mem_singleton.mp ha
      exact isolated b (mem_erase.mp hb).2
    · have h := congrArg Finset.card he
      rw [hC, card_compl, dense_card] at h
      have hupper : (openNeighborhood d x).card ≤ 21 * r + s := by
        simpa [dense_card] using card_le_univ (openNeighborhood d x)
      omega

end
end EqualBOrientations
