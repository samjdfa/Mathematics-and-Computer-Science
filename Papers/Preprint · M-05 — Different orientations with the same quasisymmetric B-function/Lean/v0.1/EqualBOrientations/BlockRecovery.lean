import EqualBOrientations.ExtraVertexCuts

namespace EqualBOrientations

open Finset

abbrev BlockVertices (r : ℕ) := Fin r × GadgetVertex

def commonMissing {r s : ℕ} (d : Fin r → Bool) (x y : BlockVertices r) :
    Finset (BlockVertices r) :=
  univ.filter fun w => w ≠ x ∧ w ≠ y ∧
    denseAdj (s := s) d (.inl x) (.inl w) = false ∧ denseAdj d (.inl y) (.inl w) = false

def recoveryEdge {r s : ℕ} (d : Fin r → Bool) (x y : BlockVertices r) : Prop :=
  8 ≤ (commonMissing (s := s) d x y).card

private def hub : GadgetVertex := pairVertex (.inl 0)

private theorem hub_common_neighbors :
    ∀ x : GadgetVertex, x ≠ hub →
      8 ≤ ((univ : Finset GadgetVertex).filter fun y => y ≠ x ∧ y ≠ hub ∧
        gadgetAdj x y = false ∧ gadgetAdj hub y = false).card := by
  decide

private def auxEmbed {r : ℕ} (i : Fin r) : Fin 3 ↪ BlockVertices r :=
  ⟨fun c => (i, auxiliaryVertex c), by
    intro a b h
    have he := congrArg Prod.snd h
    exact Sum.inr.inj (Sum.inl.inj (Sum.inl.inj he))⟩

private def rootsEmbed {r : ℕ} (i : Fin r) : Fin 4 ↪ BlockVertices r :=
  ⟨fun c => (i, rootVertex c), by
    intro a b h
    have he := congrArg Prod.snd h
    exact Sum.inl.inj (Sum.inl.inj (Sum.inl.inj he))⟩

private theorem roots_shape (x : GadgetVertex) :
    isRoot x = true → ∃ r, x = rootVertex r := by
  rcases x with ((r | c) | p) | b <;> simp [isRoot, rootVertex]

private theorem auxiliary_shape (x : GadgetVertex) :
    isAuxiliary x = true → ∃ c, x = auxiliaryVertex c := by
  rcases x with ((r | c) | p) | b <;> simp [isAuxiliary, auxiliaryVertex]

theorem commonMissing_symm {r s : ℕ} (d : Fin r → Bool) (x y : BlockVertices r) :
    commonMissing (s := s) d x y = commonMissing d y x := by
  ext w
  simp only [commonMissing, mem_filter, mem_univ, true_and]
  tauto

theorem recovery_cross_le_seven {r s : ℕ} (d : Fin r → Bool)
    (x y : BlockVertices r) (hxy : x.1 ≠ y.1) :
    (commonMissing (s := s) d x y).card ≤ 7 := by
  classical
  have ordered (x y : BlockVertices r) (hlt : x.1 < y.1) :
      (commonMissing (s := s) d x y).card ≤ 7 := by
    let A := (univ : Finset (Fin 3)).map (auxEmbed x.1)
    let B := (univ : Finset (Fin 4)).map (rootsEmbed y.1)
    have hsub : commonMissing (s := s) d x y ⊆ A ∪ B := by
      intro w hw
      have h := (mem_filter.mp hw).2
      obtain ⟨_, (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)⟩ :=
        common_missing_geometry d hlt x.2 y.2 w.2 h.2.2.1 h.2.2.2
      · obtain ⟨c, hc⟩ := auxiliary_shape w.2 h₂
        exact mem_union_left _ (mem_map.mpr ⟨c, mem_univ _, Prod.ext h₁.symm hc.symm⟩)
      · obtain ⟨c, hc⟩ := roots_shape w.2 h₂
        exact mem_union_right _ (mem_map.mpr ⟨c, mem_univ _, Prod.ext h₁.symm hc.symm⟩)
    exact (card_le_card hsub).trans (card_union_le.trans (by simp [A, B]))
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ordered x y h
  · rw [commonMissing_symm]
    exact ordered y x h

theorem recovery_to_hub {r s : ℕ} (d : Fin r → Bool) (i : Fin r) {x : GadgetVertex}
    (hx : x ≠ hub) : recoveryEdge (s := s) d (i, x) (i, hub) := by
  classical
  let A := (univ : Finset GadgetVertex).filter fun y => y ≠ x ∧ y ≠ hub ∧
    gadgetAdj x y = false ∧ gadgetAdj hub y = false
  let e : GadgetVertex ↪ BlockVertices r := ⟨fun y => (i, y), fun _ _ h => congrArg Prod.snd h⟩
  have hs : A.map e ⊆ commonMissing (s := s) d (i, x) (i, hub) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
    have h := (mem_filter.mp hz).2
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, ?_, ?_, ?_⟩
    · exact fun he => h.1 (congrArg Prod.snd he)
    · exact fun he => h.2.1 (congrArg Prod.snd he)
    · exact (within_block_denseAdj d i x z).trans h.2.2.1
    · exact (within_block_denseAdj d i hub z).trans h.2.2.2
  exact (hub_common_neighbors x hx).trans (by simpa using card_le_card hs)

/-- The connected components of the manuscript's recovery graph are
precisely the original blocks. -/
theorem recovery_components {r s : ℕ} (d : Fin r → Bool) (x y : BlockVertices r) :
    Relation.ReflTransGen (recoveryEdge (s := s) d) x y ↔ x.1 = y.1 := by
  constructor
  · intro p
    induction p with
    | refl => rfl
    | tail _ h ih =>
        refine ih.trans ?_
        by_contra hn
        have hb := recovery_cross_le_seven d _ _ hn
        unfold recoveryEdge at h
        omega
  · rintro h
    obtain ⟨i, x⟩ := x
    obtain ⟨j, y⟩ := y
    change i = j at h
    subst j
    have toHub (v : GadgetVertex) :
        Relation.ReflTransGen (recoveryEdge (s := s) d) (i, v) (i, hub) := by
      by_cases he : v = hub
      · subst v
        exact .refl
      · exact .single (recovery_to_hub d i he)
    have fromHub (v : GadgetVertex) :
        Relation.ReflTransGen (recoveryEdge (s := s) d) (i, hub) (i, v) := by
      by_cases he : v = hub
      · subst v
        exact .refl
      · apply Relation.ReflTransGen.single
        unfold recoveryEdge
        rw [commonMissing_symm]
        exact recovery_to_hub d i he
    exact (toHub x).trans (fromHub y)

/-- Any permutation preserving the directed successor relation of the
recovered blocks fixes all block indices. -/
theorem oriented_successor_rigid {r : ℕ} (e : Equiv.Perm (Fin r))
    (h : ∀ i j, (e i).val + 1 = (e j).val ↔ i.val + 1 = j.val) : ∀ i, e i = i := by
  intro i
  have claim (n : ℕ) : ∀ j : Fin r, j.val = n → e j = j := by
    induction n with
    | zero =>
        intro j hz
        apply Fin.ext
        by_contra hn
        let a : Fin r := ⟨(e j).val - 1, by have := (e j).isLt; omega⟩
        have he : (e (e.symm a)).val + 1 = (e j).val := by
          rw [e.apply_symm_apply]
          dsimp [a]
          omega
        have := (h (e.symm a) j).mp he
        omega
    | succ n ih =>
        intro j hj
        let p : Fin r := ⟨n, by have := j.isLt; omega⟩
        have hp := ih p rfl
        have he := (h p j).mpr (by dsimp [p]; omega)
        rw [hp] at he
        exact Fin.ext (by simpa [p, hj] using he.symm)
  exact claim i.val i rfl

end EqualBOrientations
