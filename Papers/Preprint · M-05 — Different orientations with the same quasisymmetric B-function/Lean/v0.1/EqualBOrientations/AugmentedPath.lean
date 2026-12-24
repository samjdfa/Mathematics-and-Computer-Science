import EqualBOrientations.OrderedBlocks

namespace EqualBOrientations

open Finset

private theorem path_anchor_endpoint {n : ℕ} (e : Equiv.Perm (Fin n))
    (adj : ∀ i j : Fin n,
      (e i).val + 1 = (e j).val ∨ (e j).val + 1 = (e i).val ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val)
    {z : Fin n} (hz : z.val = 0) :
    (e z).val = 0 ∨ (e z).val + 1 = n := by
  by_contra! h
  obtain ⟨h₀, h₁⟩ := h
  let l : Fin n := ⟨(e z).val - 1, by have := (e z).isLt; omega⟩
  let r : Fin n := ⟨(e z).val + 1, by have := (e z).isLt; omega⟩
  have left := (adj z (e.symm l)).mp (Or.inr (by rw [e.apply_symm_apply]; dsimp [l]; omega))
  have right := (adj z (e.symm r)).mp (Or.inl (by rw [e.apply_symm_apply]; rfl))
  have he : (e.symm l).val = (e.symm r).val := by omega
  have hlr := congrArg Fin.val (e.symm.injective (Fin.ext he))
  dsimp [l, r] at hlr
  omega

/-- Reflection is the only possible endpoint exchange of the omitted
path, and its endpoints have opposite source/sink roles. -/
theorem omitted_side_preserving_rigid {t : ℕ} (ht : 0 < t)
    (e : Equiv.Perm (Bool × Fin t))
    (side : ∀ x, (e x).1 = x.1)
    (adj : ∀ (x y : Bool × Fin t),
      ((e x).1 ≠ (e y).1 ∧ missingNew (e x).2 (e y).2) ↔
        x.1 ≠ y.1 ∧ missingNew x.2 y.2) :
    ∀ x, e x = x := by
  let rank (x : Bool × Fin t) : Fin (2 * t) := ⟨omittedPathRank x, omittedPathRank_lt x⟩
  have inj : Function.Injective rank := fun _ _ h => omittedPathRank_injective (congrArg Fin.val h)
  let order := Equiv.ofBijective rank ((Fintype.bijective_iff_injective_and_card rank).mpr
    ⟨inj, by simp [Nat.mul_comm]⟩)
  let p := order.symm.trans (e.trans order)
  have hpath (x y : Fin (2 * t)) :
      (p x).val + 1 = (p y).val ∨ (p y).val + 1 = (p x).val ↔
        x.val + 1 = y.val ∨ y.val + 1 = x.val := by
    obtain ⟨a, rfl⟩ := order.surjective x
    obtain ⟨b, rfl⟩ := order.surjective y
    change omittedPathRank (e (order.symm (order a))) + 1 =
        omittedPathRank (e (order.symm (order b))) ∨ _ ↔ _
    simp only [order.symm_apply_apply]
    exact (omitted_are_path_edges _ _ _ _).symm.trans
      ((adj a b).trans (omitted_are_path_edges _ _ _ _))
  have anchor (z : Fin (2 * t)) (hz : z.val = 0) : (p z).val = 0 := by
    rcases path_anchor_endpoint p hpath hz with h | h
    · exact h
    · exfalso
      let x := order.symm z
      have hx : omittedPathRank x = 0 := by
        change (order x).val = 0
        simpa [x] using hz
      have hy : omittedPathRank (e x) + 1 = 2 * t := h
      rcases hxv : x with ⟨a, i⟩
      rcases hyv : e x with ⟨b, j⟩
      have hside : a = b := by simpa [hxv, hyv] using (side x).symm
      subst b
      rw [hxv] at hx
      rw [hyv] at hy
      have hi := i.isLt
      have hj := j.isLt
      unfold omittedPathRank at hx hy
      split at hx <;> split at hy <;> try omega
      have he : i = j := Fin.ext (by omega)
      subst j
      contradiction
  have fix := path_rigid_from_zero p anchor (fun i j h => (hpath i j).2 (Or.inl h))
  intro x
  apply order.injective
  simpa [p] using fix (order x)

/-- Each of the two off-diagonal parts of the missing path has t-1
edges, and the middle edge supplies the last one. -/
theorem missing_path_count (t : ℕ) (ht : 0 < t) :
    ((univ : Finset (Fin t × Fin t)).filter fun p => missingNew p.1 p.2).card = 2 * t - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  let up : Fin n ↪ Fin (n + 1) × Fin (n + 1) :=
    ⟨fun i => (i.castSucc, i.succ), by
      intro i j h
      exact Fin.ext (congrArg (fun e : Fin (n + 1) × Fin (n + 1) => e.1.val) h)⟩
  let down : Fin n ↪ Fin (n + 1) × Fin (n + 1) :=
    ⟨fun i => (i.succ, i.castSucc), by
      intro i j h
      exact Fin.ext (congrArg (fun e : Fin (n + 1) × Fin (n + 1) => e.2.val) h)⟩
  let U := (univ : Finset (Fin n)).map up
  let D := (univ : Finset (Fin n)).map down
  have hU (p : Fin (n + 1) × Fin (n + 1)) : p ∈ U ↔ p.1.val + 1 = p.2.val := by
    constructor
    · rintro hp
      obtain ⟨i, _, rfl⟩ := mem_map.mp hp
      rfl
    · intro h
      let i : Fin n := ⟨p.1.val, by have := p.2.isLt; omega⟩
      exact mem_map.mpr ⟨i, mem_univ _, Prod.ext (Fin.ext rfl) (Fin.ext h)⟩
  have hD (p : Fin (n + 1) × Fin (n + 1)) : p ∈ D ↔ p.2.val + 1 = p.1.val := by
    constructor
    · rintro hp
      obtain ⟨i, _, rfl⟩ := mem_map.mp hp
      rfl
    · intro h
      let i : Fin n := ⟨p.2.val, by have := p.1.isLt; omega⟩
      exact mem_map.mpr ⟨i, mem_univ _, Prod.ext (Fin.ext h) (Fin.ext rfl)⟩
  have hdis : Disjoint U D := disjoint_left.mpr fun p hp hq => by
    have hu := (hU p).mp hp
    have hd := (hD p).mp hq
    omega
  have hzero : ((0, 0) : Fin (n + 1) × Fin (n + 1)) ∉ U ∪ D := by simp [hU, hD]
  have he : ((univ : Finset (Fin (n + 1) × Fin (n + 1))).filter fun p => missingNew p.1 p.2) =
      insert (0, 0) (U ∪ D) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_union, hU, hD, missingNew]
    have he : p = (0, 0) ↔ p.1.val = 0 ∧ p.2.val = 0 := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · exact fun h => Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    rw [he]
    tauto
  rw [he, card_insert_of_notMem hzero, card_union_of_disjoint hdis]
  simp [U, D]
  omega

theorem augmented_edge_arithmetic {t : ℕ} (ht : 0 < t) :
    95 + 42 * t + (t ^ 2 - (2 * t - 1)) = 96 + 40 * t + t ^ 2 := by
  have hsq : 2 * t - 1 ≤ t ^ 2 := by
    nlinarith [sq_nonneg ((t : ℤ) - 1)]
  omega

end EqualBOrientations
