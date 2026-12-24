import P2_GroupLabelProximity.Proofs.LatticeTransversal

namespace BasisExchange.P2

open Finset

variable {n : ℕ}

structure RowEquivalent (A B : IntMatrix n) where
  equiv : IntVector n ≃ IntVector n
  relates : ∀ x y, Coset A x y ↔ Coset B (equiv x) (equiv y)
  determinant : A.det = B.det

def RowEquivalent.refl (A : IntMatrix n) : RowEquivalent A A :=
  ⟨Equiv.refl _, fun _ _ => Iff.rfl, rfl⟩

def RowEquivalent.trans {A B C : IntMatrix n} (h : RowEquivalent A B)
    (g : RowEquivalent B C) : RowEquivalent A C :=
  ⟨h.equiv.trans g.equiv, fun x y => (h.relates x y).trans (g.relates _ _),
    h.determinant.trans g.determinant⟩

theorem RowEquivalent.transversal {A B : IntMatrix n} (h : RowEquivalent A B)
    {T : Finset (IntVector n)} (rep : Transversal B T) :
    ∃ U, Transversal A U ∧ U.card = T.card := by
  classical
  let U := T.map h.equiv.symm.toEmbedding
  refine ⟨U, ?_, by simp [U]⟩
  intro x
  obtain ⟨y, ⟨hy, coset⟩, unique⟩ := rep (h.equiv x)
  refine ⟨h.equiv.symm y, ⟨mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩, ?_⟩
  · apply (h.relates _ _).mpr
    simpa using coset
  · rintro z ⟨mem, hz⟩
    obtain ⟨t, ht, rfl⟩ := mem_map.mp mem
    have eq : t = y := unique t ⟨ht, by simpa using (h.relates _ _).mp hz⟩
    rw [eq]

def rowAddVec (i j : Fin n) (t : ℤ) (x : IntVector n) : IntVector n :=
  Function.update x i (x i + t * x j)

def rowAddMatrix (A : IntMatrix n) (i j : Fin n) (t : ℤ) : IntMatrix n :=
  A.updateRow i (fun k => A i k + t * A j k)

theorem rowAddVec_cancel (i j : Fin n) (ne : i ≠ j) (t : ℤ) (x : IntVector n) :
    rowAddVec i j (-t) (rowAddVec i j t x) = x := by
  funext k
  by_cases eq : k = i
  · subst k
    simp [rowAddVec, Ne.symm ne]
  · simp [rowAddVec, eq]

def rowAddEquiv (i j : Fin n) (ne : i ≠ j) (t : ℤ) : IntVector n ≃ IntVector n where
  toFun := rowAddVec i j t
  invFun := rowAddVec i j (-t)
  left_inv := rowAddVec_cancel i j ne t
  right_inv x := by simpa using rowAddVec_cancel i j ne (-t) x

theorem rowAdd_mulVec (A : IntMatrix n) (i j : Fin n) (t : ℤ) (c : IntVector n) :
    (rowAddMatrix A i j t).mulVec c = rowAddVec i j t (A.mulVec c) := by
  funext k
  by_cases eq : k = i
  · subst k
    simp only [rowAddMatrix, rowAddVec, Function.update_self, Matrix.mulVec, dotProduct,
      Matrix.updateRow_self, add_mul, Finset.sum_add_distrib, ← mul_assoc, ← Finset.mul_sum]
  · simp [rowAddMatrix, rowAddVec, Matrix.mulVec, dotProduct, eq]

theorem rowAdd_det (A : IntMatrix n) (i j : Fin n) (ne : i ≠ j) (t : ℤ) :
    (rowAddMatrix A i j t).det = A.det := by
  let D := A.updateRow i (A j)
  have singular : D.det = 0 := by
    have equal : D i = D j := by
      funext k
      simp [D, Matrix.updateRow, Ne.symm ne]
    first | exact Matrix.det_zero_of_row_eq ne equal |
      exact Matrix.det_eq_zero_of_row_eq ne equal | exact?
  change (A.updateRow i (A i + t • A j)).det = _
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  have same : A.updateRow i (A i) = A := by
    ext k l
    by_cases eq : k = i <;> simp [Matrix.updateRow, eq]
  rw [same, show (A.updateRow i (A j)).det = 0 from singular, smul_zero, add_zero]

/-- A row addition preserves both cosets and determinant. -/
def rowAddEquivalent (A : IntMatrix n) (i j : Fin n) (ne : i ≠ j) (t : ℤ) :
    RowEquivalent A (rowAddMatrix A i j t) := by
  let e := rowAddEquiv i j ne t
  have additive (x y : IntVector n) : e (x + y) = e x + e y := by
    funext k
    by_cases eq : k = i
    · subst k
      change rowAddVec i j t (x + y) i = (rowAddVec i j t x + rowAddVec i j t y) i
      simp only [rowAddVec, Function.update_self, Pi.add_apply]
      ring
    · simp [e, rowAddEquiv, rowAddVec, eq]
  refine ⟨e, fun x y => ?_, (rowAdd_det A i j ne t).symm⟩
  have map (c : IntVector n) : e (A.mulVec c) = (rowAddMatrix A i j t).mulVec c :=
    (rowAdd_mulVec A i j t c).symm
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [additive, map]⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, e.injective (by rw [additive, map, hc])⟩

private theorem emod_size_lt (x a : ℤ) (ha : a ≠ 0) :
    (x % a).natAbs < a.natAbs := by
  have nonneg := Int.emod_nonneg x ha
  have h : x % a < (a.natAbs : ℤ) := by
    first | simpa [Int.natCast_natAbs] using Int.emod_lt_abs x ha | exact?
  have eq : ((x % a).natAbs : ℤ) = x % a := by
    first | exact Int.natCast_natAbs_of_nonneg nonneg | simp [Int.natCast_natAbs, abs_of_nonneg nonneg]
  exact_mod_cast (show ((x % a).natAbs : ℤ) < (a.natAbs : ℤ) by rwa [eq])

private theorem rowAdd_remainder (A : IntMatrix n) (i j k : Fin n) :
    rowAddMatrix A i j (-(A i k / A j k)) i k = A i k % A j k := by
  have h := Int.emod_add_ediv (A i k) (A j k)
  simp only [rowAddMatrix, Matrix.updateRow_self]
  linear_combination -h

/-- Euclidean elimination of one entry, using row additions only.
The measure is the sum of the two absolute entries in the pivot column. -/
theorem clear_row_pair (A : IntMatrix n) (i j k : Fin n) (ne : i ≠ j)
    (nonzero : A i k ≠ 0 ∨ A j k ≠ 0) :
    ∃ B, Nonempty (RowEquivalent A B) ∧ B i k ≠ 0 ∧ B j k = 0 ∧
      ∀ r, r ≠ i → r ≠ j → B r = A r := by
  classical
  by_cases hi : A i k = 0
  · have hj := nonzero.resolve_left hi
    let C := rowAddMatrix A i j 1
    let B := rowAddMatrix C j i (-1)
    have ci : C i k = A j k := by simp [C, rowAddMatrix, hi]
    have cj : C j k = A j k := by simp [C, rowAddMatrix, Matrix.updateRow, Ne.symm ne]
    refine ⟨B, ⟨(rowAddEquivalent A i j ne 1).trans
      (rowAddEquivalent C j i (Ne.symm ne) (-1))⟩, ?_, ?_, ?_⟩
    · simpa [B, rowAddMatrix, Matrix.updateRow, ne, ci] using hj
    · simp [B, rowAddMatrix, Matrix.updateRow, ci, cj]
    · intro r ri rj
      funext l
      simp [B, C, rowAddMatrix, Matrix.updateRow, ri, rj]
  · by_cases hj : A j k = 0
    · exact ⟨A, ⟨RowEquivalent.refl A⟩, hi, hj, fun _ _ _ => rfl⟩
    · by_cases size : (A i k).natAbs ≤ (A j k).natAbs
      · let t := -(A j k / A i k)
        let C := rowAddMatrix A j i t
        have ci : C i k = A i k := by simp [C, rowAddMatrix, Matrix.updateRow, ne]
        have cj : C j k = A j k % A i k := rowAdd_remainder A j i k
        have smaller : (C i k).natAbs + (C j k).natAbs < (A i k).natAbs + (A j k).natAbs := by
          rw [ci, cj]
          have lt := emod_size_lt (A j k) (A i k) hi
          omega
        obtain ⟨B, ⟨g⟩, bi, bj, unchanged⟩ := clear_row_pair C i j k ne
          (Or.inl (by rwa [ci]))
        refine ⟨B, ⟨(rowAddEquivalent A j i (Ne.symm ne) t).trans g⟩, bi, bj, ?_⟩
        intro r ri rj
        rw [unchanged r ri rj]
        funext l
        simp [C, rowAddMatrix, Matrix.updateRow, rj]
      · let t := -(A i k / A j k)
        let C := rowAddMatrix A i j t
        have ci : C i k = A i k % A j k := rowAdd_remainder A i j k
        have cj : C j k = A j k := by simp [C, rowAddMatrix, Matrix.updateRow, Ne.symm ne]
        have smaller : (C i k).natAbs + (C j k).natAbs < (A i k).natAbs + (A j k).natAbs := by
          rw [ci, cj]
          have lt := emod_size_lt (A i k) (A j k) hj
          omega
        obtain ⟨B, ⟨g⟩, bi, bj, unchanged⟩ := clear_row_pair C i j k ne
          (Or.inr (by rwa [cj]))
        refine ⟨B, ⟨(rowAddEquivalent A i j ne t).trans g⟩, bi, bj, ?_⟩
        intro r ri rj
        rw [unchanged r ri rj]
        funext l
        simp [C, rowAddMatrix, Matrix.updateRow, ri]
termination_by (A i k).natAbs + (A j k).natAbs

theorem clear_first_column (A : IntMatrix (n + 1)) (nonzero : A.det ≠ 0) :
    ∃ B, Nonempty (RowEquivalent A B) ∧ B 0 0 ≠ 0 ∧
      ∀ j : Fin n, B j.succ 0 = 0 := by
  classical
  have seed : ∃ i, A i 0 ≠ 0 := by
    by_contra! all
    apply nonzero
    rw [Matrix.det_succ_column_zero]
    simp [all]
  have aux (xs : List (Fin n)) (C : IntMatrix (n + 1)) (nz : C 0 0 ≠ 0) :
      ∃ B, Nonempty (RowEquivalent C B) ∧ B 0 0 ≠ 0 ∧
        (∀ j ∈ xs, B j.succ 0 = 0) ∧ (∀ j ∉ xs, B j.succ = C j.succ) := by
    induction xs generalizing C with
    | nil => exact ⟨C, ⟨RowEquivalent.refl C⟩, nz, by simp, fun _ _ => rfl⟩
    | cons j xs ih =>
      have ne : (0 : Fin (n + 1)) ≠ j.succ := Fin.zero_ne_succ _
      obtain ⟨D, ⟨cd⟩, dp, dj, unchanged⟩ := clear_row_pair C 0 j.succ 0 ne (Or.inl nz)
      obtain ⟨B, ⟨db⟩, bp, cleared, outside⟩ := ih D dp
      refine ⟨B, ⟨cd.trans db⟩, bp, ?_, ?_⟩
      · intro i mem
        rcases List.mem_cons.mp mem with rfl | tail
        · by_cases jmem : j ∈ xs
          · exact cleared j jmem
          · rw [outside j jmem]
            exact dj
        · exact cleared i tail
      · intro i out
        have ni : i ≠ j := fun h => out (List.mem_cons.mpr (Or.inl h))
        exact (outside i (fun h => out (List.mem_cons_of_mem _ h))).trans
          (unchanged i.succ (Ne.symm (Fin.zero_ne_succ _)) (fun eq => ni (Fin.succ_injective _ eq)))
  by_cases first : A 0 0 ≠ 0
  · obtain ⟨B, eq, nz, zeros, _⟩ := aux (List.finRange n) A first
    exact ⟨B, eq, nz, fun j => zeros j (by simp)⟩
  · obtain ⟨i, ni⟩ := seed
    have ne : (0 : Fin (n + 1)) ≠ i := by intro eq; exact first (eq.symm ▸ ni)
    let C := rowAddMatrix A 0 i 1
    have nz : C 0 0 ≠ 0 := by simpa [C, rowAddMatrix, not_not.mp first] using ni
    obtain ⟨B, ⟨cb⟩, bp, zeros, _⟩ := aux (List.finRange n) C nz
    exact ⟨B, ⟨(rowAddEquivalent A 0 i ne 1).trans cb⟩, bp, fun j => zeros j (by simp)⟩

end BasisExchange.P2
