import EqualBOrientations.DenseRigidity

namespace EqualBOrientations

open Finset

noncomputable section
open scoped Classical

def missingIncidence {r s : ℕ} (d : Fin r → Bool) (i j : Fin r) : Finset GadgetVertex :=
  univ.filter fun x =>
    ∃ y : GadgetVertex, denseAdj (s := s) d (.inl (i, x)) (.inl (j, y)) = false

private theorem aux_card :
    ((univ : Finset GadgetVertex).filter fun x => isAuxiliary x = true).card = 3 := by decide

private theorem root_card :
    ((univ : Finset GadgetVertex).filter fun x => isRoot x = true).card = 4 := by decide

private theorem incidence_ordered {r s : ℕ} (d : Fin r → Bool) {i j : Fin r} (hij : i < j) :
    (missingIncidence (s := s) d i j).card = if j.val = i.val + 1 then 3 else 0 := by
  by_cases hs : j.val = i.val + 1
  · have he :
        missingIncidence (s := s) d i j = univ.filter fun x => isAuxiliary x = true := by
      ext x
      simp only [missingIncidence, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨y, hy⟩
        exact ((across_blocks_missing d hij x y).mp hy).2.1
      · intro hx
        exact ⟨rootVertex 0, (across_blocks_missing d hij x _).mpr ⟨hs, hx, rfl⟩⟩
    rw [he, aux_card, if_pos hs]
  · have he : missingIncidence (s := s) d i j = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨y, hy⟩ := (mem_filter.mp hx).2
      exact hs ((across_blocks_missing d hij x y).mp hy).1
    simp [he, hs]

private theorem incidence_backward {r s : ℕ} (d : Fin r → Bool) {i j : Fin r} (hji : j < i) :
    (missingIncidence (s := s) d i j).card = if i.val = j.val + 1 then 4 else 0 := by
  have hsym (x y : GadgetVertex) :
      denseAdj (s := s) d (.inl (i, x)) (.inl (j, y)) =
      denseAdj d (.inl (j, y)) (.inl (i, x)) := Bool.or_comm _ _
  by_cases hs : i.val = j.val + 1
  · have he : missingIncidence (s := s) d i j = univ.filter fun x => isRoot x = true := by
      ext x
      simp only [missingIncidence, mem_filter, mem_univ, true_and, hsym]
      constructor
      · rintro ⟨y, hy⟩
        exact ((across_blocks_missing d hji y x).mp hy).2.2
      · intro hx
        exact ⟨auxiliaryVertex 0, (across_blocks_missing d hji _ x).mpr ⟨hs, rfl, hx⟩⟩
    rw [he, root_card, if_pos hs]
  · have he : missingIncidence (s := s) d i j = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨y, hy⟩ := (mem_filter.mp hx).2
      rw [hsym] at hy
      exact hs ((across_blocks_missing d hji y x).mp hy).1
    simp [he, hs]

theorem incidence_three_iff_successor {r s : ℕ} (d : Fin r → Bool) {i j : Fin r}
    (hne : i ≠ j) :
    (missingIncidence (s := s) d i j).card = 3 ↔ i.val + 1 = j.val := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [incidence_ordered d h]
    by_cases he : j.val = i.val + 1 <;> simp [he, eq_comm]
  · rw [incidence_backward d h]
    have hn : i.val + 1 ≠ j.val := by
      change j.val < i.val at h
      omega
    by_cases he : i.val = j.val + 1 <;> simp [he, hn]

/-- The induced automorphism fixes every labeled block and every
vertex within each block. -/
theorem dense_automorphism_fixes_blocks {r s : ℕ} (d : Fin r → Bool) (hr : 0 < r)
    (e : Equiv.Perm (DenseVertex r s))
    (h : ∀ x y, denseAdj d (e x) (e y) = denseAdj d x y) :
    ∀ (i : Fin r) (v : GadgetVertex), e (.inl (i, v)) = .inl (i, v) := by
  let p := blockRestriction d hr e h
  have hp (x y : BlockVertices r) :
      denseAdj (s := s) d (.inl (p x)) (.inl (p y)) = denseAdj d (.inl x) (.inl y) := by
    simpa only [blockRestriction_apply d hr e h] using h (.inl x) (.inl y)
  obtain ⟨order, ho⟩ := block_partition_preserved (s := s) d p hp
  let f (i : Fin r) (x : GadgetVertex) := (p (i, x)).2
  have form (i : Fin r) (x : GadgetVertex) : p (i, x) = (order i, f i x) := Prod.ext (ho i x) rfl
  have hinj (i : Fin r) : Function.Injective (f i) := by
    intro x y hxy
    have he : (i, x) = (i, y) := p.injective ((form i x).trans
      ((congrArg (fun z => (order i, z)) hxy).trans (form i y).symm))
    exact congrArg Prod.snd he
  let perm (i : Fin r) := Equiv.ofBijective (f i) (Finite.bijective_of_injective (hinj i))
  have adj (i j : Fin r) (x y : GadgetVertex) :
      denseAdj (s := s) d (.inl (order i, perm i x)) (.inl (order j, perm j y)) =
        denseAdj d (.inl (i, x)) (.inl (j, y)) := by
    change denseAdj d (.inl (order i, f i x)) (.inl (order j, f j y)) = _
    rw [← form, ← form]
    exact hp _ _
  have hinc (i j : Fin r) :
      (missingIncidence (s := s) d (order i) (order j)).card =
        (missingIncidence (s := s) d i j).card := by
    have he : (missingIncidence (s := s) d i j).map (perm i).toEmbedding =
        missingIncidence d (order i) (order j) := by
      ext x
      constructor
      · intro hx
        obtain ⟨z, hz, rfl⟩ := mem_map.mp hx
        obtain ⟨w, hw⟩ := (mem_filter.mp hz).2
        exact mem_filter.mpr ⟨mem_univ _, perm j w, (adj i j z w).trans hw⟩
      · intro hx
        obtain ⟨w, hw⟩ := (mem_filter.mp hx).2
        refine mem_map.mpr ⟨(perm i).symm x, mem_filter.mpr ⟨mem_univ _, (perm j).symm w, ?_⟩,
          (perm i).apply_symm_apply x⟩
        simpa using (adj i j ((perm i).symm x) ((perm j).symm w)).symm.trans hw
    rw [← he, card_map]
  have horder (i : Fin r) : order i = i := by
    apply oriented_successor_rigid order
    intro a b
    by_cases he : a = b
    · subst b
      omega
    · rw [← incidence_three_iff_successor (s := s) d (fun h => he (order.injective h)),
        hinc, incidence_three_iff_successor d he]
  have hperm (i : Fin r) (v : GadgetVertex) : perm i v = v := by
    apply gadget_rigid (perm i)
    intro x y
    have he := adj i i x y
    rw [within_block_denseAdj, within_block_denseAdj] at he
    exact he
  intro i v
  rw [blockRestriction_apply, show p (i, v) = (i, v) by
    exact (form i v).trans (Prod.ext (horder i) (hperm i v))]

/-- An automorphism of an undirected finite path fixing index zero
fixes every vertex, by excluding the already fixed predecessor. -/
theorem path_rigid_from_zero {s : ℕ} (p : Equiv.Perm (Fin s))
    (anchor : ∀ i : Fin s, i.val = 0 → (p i).val = 0)
    (preserve : ∀ i j, i.val + 1 = j.val →
      (p i).val + 1 = (p j).val ∨ (p j).val + 1 = (p i).val) :
    ∀ j, p j = j := by
  have fix (k : ℕ) : ∀ j : Fin s, j.val ≤ k → p j = j := by
    induction k with
    | zero =>
        intro j hj
        have hz : j.val = 0 := by omega
        exact Fin.ext ((anchor j hz).trans hz.symm)
    | succ k ih =>
        intro j hj
        by_cases hj' : j.val ≤ k
        · exact ih j hj'
        · have he : j.val = k + 1 := by omega
          let i : Fin s := ⟨k, by have := j.isLt; omega⟩
          have hi := ih i (by simp [i])
          have hn := preserve i j (by simpa [i] using he.symm)
          rw [hi] at hn
          rcases hn with hf | hb
          · exact Fin.ext (by dsimp [i] at hf; omega)
          · have hk : 0 < k := by dsimp [i] at hb; omega
            let old : Fin s := ⟨k - 1, by have := j.isLt; omega⟩
            have ho := ih old (by dsimp [old]; omega)
            have heq : p j = old := by
              apply Fin.ext
              dsimp [i] at hb
              dsimp [old]
              omega
            have impossible := congrArg Fin.val (p.injective (heq.trans ho.symm))
            dsimp [old] at impossible
            omega
  exact fun j => fix j.val j le_rfl

theorem dense_rigid {r s : ℕ} (d : Fin r → Bool) (hr : 0 < r)
    (e : Equiv.Perm (DenseVertex r s))
    (h : ∀ x y, denseAdj d (e x) (e y) = denseAdj d x y) : ∀ x, e x = x := by
  have block := dense_automorphism_fixes_blocks d hr e h
  have extra (j : Fin s) : ∃ k, e (.inr j) = .inr k := by
    cases hj : e (Sum.inr j) with
    | inr k => exact ⟨k, rfl⟩
    | inl v =>
        obtain ⟨i, x⟩ := v
        have impossible := e.injective (hj.trans (block i x).symm)
        contradiction
  let f (j : Fin s) := (extra j).choose
  have hf (j : Fin s) : e (.inr j) = .inr (f j) := (extra j).choose_spec
  have hinj : Function.Injective f := by
    intro i j he
    exact Sum.inr.inj (e.injective ((hf i).trans ((congrArg Sum.inr he).trans (hf j).symm)))
  let p := Equiv.ofBijective f (Finite.bijective_of_injective hinj)
  have anchor (j : Fin s) (hj : j.val = 0) : (p j).val = 0 := by
    let i := lastBlock hr
    have hi : i.val + 1 = r := by dsimp [i, lastBlock]; omega
    have hx : denseAdj d (.inl (i, auxiliaryVertex 0)) (.inr j) = false :=
      (across_extra_missing d i j _).2 ⟨⟨hi, hj⟩, rfl⟩
    have hy := h (.inl (i, auxiliaryVertex 0)) (.inr j)
    rw [block, hf, hx] at hy
    exact ((across_extra_missing d i (f j) _).mp hy).1.2
  have adjacent (i j : Fin s) (hij : i.val + 1 = j.val) :
      (p i).val + 1 = (p j).val ∨ (p j).val + 1 = (p i).val := by
    have hne : i ≠ j := by rintro rfl; omega
    have hi := (extra_nonadj_iff d hne).2 (Or.inl hij)
    have hh := h (.inr i) (.inr j)
    rw [hf, hf, hi] at hh
    exact (extra_nonadj_iff d (fun he => hne (hinj he))).1 hh
  intro x
  rcases x with ⟨i, v⟩ | j
  · exact block i v
  · exact (hf j).trans (congrArg Sum.inr (path_rigid_from_zero p anchor adjacent j))

theorem dense_same_underlying {r s : ℕ} (d e : Fin r → Bool) (x y : DenseVertex r s) :
    denseAdj d x y = denseAdj e x y := by
  rcases x with ⟨i, x⟩ | i <;> rcases y with ⟨j, y⟩ | j
  · by_cases he : i = j
    · subst j
      rw [within_block_denseAdj, within_block_denseAdj]
    · simp [denseAdj, denseArc, he, Ne.symm he]
  · rfl
  · rfl
  · rfl

/-- No different orientation choices are isomorphic, and none of the
completions is isomorphic to a reversed completion. -/
theorem dense_distinct_up_to_reversal {r s : ℕ} (hr : 2 ≤ r) (d f : Fin r → Bool)
    (p : Equiv.Perm (DenseVertex r s)) :
    ((∀ x y, denseArc d (p x) (p y) = denseArc f x y) → d = f) ∧
    ¬ (∀ x y, denseArc d (p x) (p y) = denseArc f y x) := by
  constructor
  · intro h
    have hu (x y) : denseAdj d (p x) (p y) = denseAdj d x y := by
      unfold denseAdj
      rw [h, h]
      exact dense_same_underlying f d x y
    have fix := dense_rigid d (by omega) p hu
    apply dense_orientation_injective (s := s)
    funext x y
    simpa only [fix] using h x y
  · intro h
    have hu (x y) : denseAdj d (p x) (p y) = denseAdj d x y := by
      unfold denseAdj
      rw [h, h, Bool.or_comm]
      exact dense_same_underlying f d x y
    have fix := dense_rigid d (by omega) p hu
    let i : Fin r := ⟨0, by omega⟩
    let j : Fin r := ⟨1, by omega⟩
    have he := h (.inl (i, rootVertex 0)) (.inl (j, rootVertex 0))
    rw [fix, fix] at he
    simp [denseArc, partIndex, omitted, i, j, rootVertex, isAuxiliary] at he


end
end EqualBOrientations
