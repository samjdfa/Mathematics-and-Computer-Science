import EqualBOrientations.AugmentedJoins

namespace EqualBOrientations

open Finset

def denseAdj {r s : ℕ} (d : Fin r → Bool) (x y : DenseVertex r s) : Bool :=
  denseArc d x y || denseArc d y x

/-- On distinct ordered blocks the only missing pairs are from the
auxiliary vertices of the left block to the roots of its successor. -/
theorem across_blocks_missing {r s : ℕ} (d : Fin r → Bool)
    {i j : Fin r} (hij : i < j) (x y : GadgetVertex) :
    denseAdj (s := s) d (.inl (i, x)) (.inl (j, y)) = false ↔
      j.val = i.val + 1 ∧ isAuxiliary x = true ∧ isRoot y = true := by
  have hne : i ≠ j := ne_of_lt hij
  have hnot : ¬ j < i := not_lt_of_gt hij
  simp [denseAdj, denseArc, partIndex, omitted, hne, Ne.symm hne, hij, hnot, and_assoc]

theorem within_block_denseAdj {r s : ℕ} (d : Fin r → Bool)
    (i : Fin r) (x y : GadgetVertex) :
    denseAdj (s := s) d (.inl (i, x)) (.inl (i, y)) = gadgetAdj x y := by
  simpa [denseAdj, denseArc] using gadget_underlying (d i) x y

theorem across_extra_missing {r s : ℕ} (d : Fin r → Bool)
    (i : Fin r) (j : Fin s) (x : GadgetVertex) :
    denseAdj d (.inl (i, x)) (.inr j) = false ↔
      (i.val + 1 = r ∧ j.val = 0) ∧ isAuxiliary x = true := by
  have hi : i.val < r + j.val := by have := i.isLt; omega
  have hj : ¬ r + j.val < i.val := not_lt_of_gt hi
  simp [denseAdj, denseArc, partIndex, omitted, hi, hj]

private theorem root_aux_disjoint :
    ∀ x : GadgetVertex, ¬ (isRoot x = true ∧ isAuxiliary x = true) := by
  decide

private theorem denseAdj_symm {r s : ℕ} (d : Fin r → Bool) (x y : DenseVertex r s) :
    denseAdj d x y = denseAdj d y x := Bool.or_comm _ _

/-- Common complement neighbors of two vertices in consecutive blocks
can only lie in the specified set of three auxiliary vertices or four
roots. Nonconsecutive blocks have no common complement neighbor among
the block vertices. -/
theorem common_missing_geometry {r s : ℕ} (d : Fin r → Bool)
    {i j k : Fin r} (hij : i < j) (x y z : GadgetVertex)
    (hx : denseAdj (s := s) d (.inl (i, x)) (.inl (k, z)) = false)
    (hy : denseAdj (s := s) d (.inl (j, y)) (.inl (k, z)) = false) :
    j.val = i.val + 1 ∧
      ((k = i ∧ isAuxiliary z = true) ∨ (k = j ∧ isRoot z = true)) := by
  by_cases hki : k = i
  · subst k
    rw [denseAdj_symm] at hy
    obtain ⟨hstep, haux, _⟩ := (across_blocks_missing d hij z y).1 hy
    exact ⟨hstep, Or.inl ⟨rfl, haux⟩⟩
  by_cases hkj : k = j
  · subst k
    obtain ⟨hstep, _, hroot⟩ := (across_blocks_missing d hij x z).1 hx
    exact ⟨hstep, Or.inr ⟨rfl, hroot⟩⟩
  exfalso
  rcases lt_or_gt_of_ne hki with hk_i | hi_k
  · rw [denseAdj_symm] at hy
    obtain ⟨hstep, _, _⟩ := (across_blocks_missing d (hk_i.trans hij) z y).1 hy
    change k.val < i.val at hk_i
    change i.val < j.val at hij
    omega
  rcases lt_or_gt_of_ne hkj with hk_j | hj_k
  · obtain ⟨_, _, hr⟩ := (across_blocks_missing d hi_k x z).1 hx
    rw [denseAdj_symm] at hy
    obtain ⟨_, ha, _⟩ := (across_blocks_missing d hk_j z y).1 hy
    exact root_aux_disjoint z ⟨hr, ha⟩
  · obtain ⟨hstep, _, _⟩ := (across_blocks_missing d (hij.trans hj_k) x z).1 hx
    change i.val < j.val at hij
    change j.val < k.val at hj_k
    omega

/-- In the absence of extra vertices, every disconnected retained set
meets at most two consecutive blocks, as witnessed by its nonempty
separation into A and B. -/
theorem separated_blocks_are_consecutive {r s : ℕ} (d : Fin r → Bool)
    (A B : Finset (Fin r × GadgetVertex)) (ha : A.Nonempty) (hb : B.Nonempty)
    (separated : ∀ x ∈ A, ∀ y ∈ B, denseAdj (s := s) d (.inl x) (.inl y) = false)
    {x y : Fin r × GadgetVertex} (hx : x ∈ A ∪ B) (hy : y ∈ A ∪ B)
    (hxy : x.1 < y.1) : y.1.val = x.1.val + 1 := by
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · obtain ⟨z, hz⟩ := hb
    exact (common_missing_geometry d hxy x.2 y.2 z.2
      (separated x hx z hz) (separated y hy z hz)).1
  · exact ((across_blocks_missing d hxy x.2 y.2).mp (separated x hx y hy)).1
  · have he := separated y hy x hx
    rw [denseAdj_symm] at he
    exact ((across_blocks_missing d hxy x.2 y.2).mp he).1
  · obtain ⟨z, hz⟩ := ha
    have h₁ := separated z hz x hx
    have h₂ := separated z hz y hy
    rw [denseAdj_symm] at h₁ h₂
    exact (common_missing_geometry d hxy x.2 y.2 z.2 h₁ h₂).1

end EqualBOrientations
