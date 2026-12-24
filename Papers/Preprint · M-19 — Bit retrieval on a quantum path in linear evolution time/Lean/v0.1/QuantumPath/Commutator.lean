import QuantumPath.Propagation

namespace QuantumPath

open scoped BigOperators

def commutator {V : Type} [Fintype V] (A B : Matrix V V ℂ) : Matrix V V ℂ :=
  A * B - B * A

theorem commutator_diag_entry {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (f : V → ℂ) (i j : V) :
    commutator A (Matrix.diagonal f) i j = A i j * (f j - f i) := by
  simp [commutator, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

/-- Entry formula for the negative double commutator used for both the
virial identities and the short-wait Taylor expansion. -/
theorem double_commutator_diag_entry {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (f : V → ℂ) (i j : V) :
    (-commutator A (commutator A (Matrix.diagonal f))) i j =
      ∑ k, A i k * A k j * (2 * f k - f i - f j) := by
  let D := commutator A (Matrix.diagonal f)
  change (-(A * D - D * A)) i j = _
  simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.mul_apply, D,
    commutator_diag_entry, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem separation_eq_one {N : ℕ} (i k : Site N) :
    separation i k = 1 ↔ k.val + 1 = i.val ∨ i.val + 1 = k.val := by
  unfold separation
  rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
  omega

theorem adjacent_sum {N : ℕ} {R : Type} [AddCommMonoid R] (f : ℕ → R) (i : Site N) :
    (∑ k : Site N, if separation i k = 1 then f k.val else 0) =
      (if 0 < i.val then f (i.val - 1) else 0) +
      (if i.val < N then f (i.val + 1) else 0) := by
  classical
  have split (k : Site N) :
      (if separation i k = 1 then f k.val else 0) =
        (if k.val + 1 = i.val then f k.val else 0) +
        (if i.val + 1 = k.val then f k.val else 0) := by
    rw [separation_eq_one]
    by_cases left : k.val + 1 = i.val
    · have right : i.val + 1 ≠ k.val := by omega
      simp [left, right]
    · simp [left]
  simp only [split, Finset.sum_add_distrib]
  congr 1
  · by_cases left : 0 < i.val
    · let j : Site N := ⟨i.val - 1, by have h := i.isLt; omega⟩
      rw [if_pos left, Finset.sum_eq_single j]
      · have h : j.val + 1 = i.val := by dsimp [j]; omega
        simp [j, show i.val - 1 + 1 = i.val from h]
      · intro k _ ne
        have h : k.val + 1 ≠ i.val := by
          intro h
          apply ne
          apply Fin.ext
          dsimp [j]
          omega
        simp [h]
      · simp
    · rw [if_neg left]
      exact Finset.sum_eq_zero fun k _ => if_neg (by omega)
  · by_cases right : i.val < N
    · let j : Site N := ⟨i.val + 1, by omega⟩
      rw [if_pos right, Finset.sum_eq_single j]
      · simp [j]
      · intro k _ ne
        have h : i.val + 1 ≠ k.val := by
          intro h
          apply ne
          exact Fin.ext h.symm
        simp [h]
      · simp
    · rw [if_neg right]
      exact Finset.sum_eq_zero fun k _ => if_neg (by have h := k.isLt; omega)

theorem separation_comm {N : ℕ} (i k : Site N) :
    separation i k = separation k i := by
  unfold separation
  exact abs_sub_comm _ _

/-- The diagonal double commutator is half the graph Laplacian. -/
theorem double_commutator_diagonal (N : ℕ) (f : ℕ → ℂ) (i : Site N) :
    (-commutator (generator N) (commutator (generator N) (Matrix.diagonal fun j => f j.val))) i i =
      ((if 0 < i.val then f (i.val - 1) - f i.val else 0) +
        (if i.val < N then f (i.val + 1) - f i.val else 0)) / 2 := by
  rw [double_commutator_diag_entry, ← adjacent_sum (fun k => f k - f i.val) i,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp only [generator, separation_comm k i]
  by_cases h : separation i k = 1
  · simp only [if_pos h]
    ring
  · simp [h]

private theorem common_neighbor_midpoint {N : ℕ} {i j k : Site N}
    (different : i ≠ j) (left : separation i k = 1) (right : separation k j = 1) :
    2 * k.val = i.val + j.val := by
  have hv : i.val ≠ j.val := fun h => different (Fin.ext h)
  rcases separation_eq_one.mp left with h₁ | h₁ <;>
    rcases separation_eq_one.mp right with h₂ | h₂ <;> omega

/-- First finite virial identity, including the correction at the
right endpoint. -/
theorem first_finite_virial {N : ℕ} (hN : 1 ≤ N) :
    -commutator (generator N)
      (commutator (generator N) (Matrix.diagonal fun j => (j.val : ℂ))) =
      Matrix.diagonal (fun j : Site N =>
        ((if j.val = 0 then (1 : ℂ) else 0) - (if j.val = N then 1 else 0)) / 2) := by
  classical
  ext i j
  by_cases eq : i = j
  · subst j
    rw [double_commutator_diagonal]
    simp only [Matrix.diagonal_apply_eq]
    have hi : i.val ≤ N := by have h := i.isLt; omega
    by_cases zero : i.val = 0
    · have ltN : i.val < N := by omega
      have neN : i.val ≠ N := by omega
      simp [zero, ltN, neN]
    · have pos : 0 < i.val := Nat.pos_of_ne_zero zero
      have pred : ((i.val - 1 : ℕ) : ℂ) = (i.val : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ i.val), Nat.cast_one]
      by_cases last : i.val = N
      · have notLt : ¬ i.val < N := by omega
        simp [pos, last, zero, notLt, pred]
      · have ltN : i.val < N := by omega
        simp only [if_pos pos, if_pos ltN, if_neg zero, if_neg last, pred,
          Nat.cast_add, Nat.cast_one]
        ring
  · rw [Matrix.diagonal_apply_ne _ eq, double_commutator_diag_entry]
    apply Finset.sum_eq_zero
    intro k _
    by_cases left : separation i k = 1
    · by_cases right : separation k j = 1
      · have mid : 2 * (k.val : ℂ) = (i.val : ℂ) + (j.val : ℂ) := by
          exact_mod_cast common_neighbor_midpoint eq left right
        rw [show 2 * (k.val : ℂ) - i.val - j.val = 0 by linear_combination mid, mul_zero]
      · simp [generator, right]
    · simp [generator, left]

noncomputable def squareCoordinate (N : ℕ) : Matrix (Site N) (Site N) ℂ :=
  Matrix.diagonal fun j => ((j.val : ℂ) + 1) ^ 2

noncomputable def endpointProjection (N : ℕ) : Matrix (Site N) (Site N) ℂ :=
  Matrix.diagonal fun j => if j.val = N then 1 else 0

private theorem adjusted_square_entry (N : ℕ) (i j : Site N) :
    (-commutator (generator N) (commutator (generator N) (squareCoordinate N)) +
      (2 : ℂ) • generator N ^ 2) i j =
      ∑ k, generator N i k * generator N k j *
        (2 * ((k.val : ℂ) + 1) ^ 2 - ((i.val : ℂ) + 1) ^ 2 -
          ((j.val : ℂ) + 1) ^ 2 + 2) := by
  simp only [squareCoordinate, Matrix.add_apply, double_commutator_diag_entry,
    Matrix.smul_apply, smul_eq_mul, pow_two (generator N), Matrix.mul_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem adjusted_square_diagonal (N : ℕ) (i : Site N) :
    (-commutator (generator N) (commutator (generator N) (squareCoordinate N)) +
      (2 : ℂ) • generator N ^ 2) i i =
        (if 0 < i.val then -(i.val : ℂ) else 0) +
        (if i.val < N then (i.val : ℂ) + 2 else 0) := by
  rw [adjusted_square_entry]
  let f (k : ℕ) : ℂ := (((k : ℂ) + 1) ^ 2 - ((i.val : ℂ) + 1) ^ 2 + 1) / 2
  have sums :
      (∑ k : Site N, generator N i k * generator N k i *
        (2 * ((k.val : ℂ) + 1) ^ 2 - ((i.val : ℂ) + 1) ^ 2 -
          ((i.val : ℂ) + 1) ^ 2 + 2)) =
        ∑ k : Site N, if separation i k = 1 then f k.val else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    simp only [generator, separation_comm k i]
    by_cases h : separation i k = 1
    · simp only [if_pos h, f]
      ring
    · simp [h]
  rw [sums, adjacent_sum]
  congr 1
  · by_cases pos : 0 < i.val
    · simp only [if_pos pos, f, Nat.cast_sub (by omega : 1 ≤ i.val), Nat.cast_one]
      ring
    · simp [pos]
  · by_cases lt : i.val < N
    · simp only [if_pos lt, f, Nat.cast_add, Nat.cast_one]
      ring
    · simp [lt]

/-- Second finite virial identity in (5.6). The open right boundary
contributes exactly (N+2) times its site projection. -/
theorem second_finite_virial {N : ℕ} (hN : 1 ≤ N) :
    -commutator (generator N) (commutator (generator N) (squareCoordinate N)) =
      (2 : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) -
        (2 : ℂ) • generator N ^ 2 - ((N : ℂ) + 2) • endpointProjection N := by
  classical
  ext i j
  have adjusted :
      (-commutator (generator N) (commutator (generator N) (squareCoordinate N)) +
        (2 : ℂ) • generator N ^ 2) i j =
        ((2 : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) -
          ((N : ℂ) + 2) • endpointProjection N) i j := by
    by_cases eq : i = j
    · subst j
      rw [adjusted_square_diagonal]
      simp only [endpointProjection, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul, mul_one]
      have hi : i.val ≤ N := by have h := i.isLt; omega
      by_cases last : i.val = N
      · have pos : 0 < i.val := by omega
        have nlt : ¬ i.val < N := by omega
        simp only [last, if_pos pos, if_neg nlt, if_pos rfl, add_zero, mul_one]
        ring
      · have lt : i.val < N := by omega
        by_cases zero : i.val = 0
        · have npos : ¬ 0 < i.val := by omega
          simp [last, lt, zero, npos]
        · have pos : 0 < i.val := by omega
          simp only [if_pos pos, if_pos lt, if_neg last, mul_zero, sub_zero]
          ring
    · rw [adjusted_square_entry]
      simp only [Matrix.sub_apply, Matrix.smul_apply, endpointProjection,
        Matrix.one_apply_ne eq, Matrix.diagonal_apply_ne _ eq, smul_eq_mul, mul_zero,
        sub_zero]
      apply Finset.sum_eq_zero
      intro k _
      by_cases left : separation i k = 1
      · by_cases right : separation k j = 1
        · have mid : 2 * (k.val : ℂ) = (i.val : ℂ) + (j.val : ℂ) := by
            exact_mod_cast common_neighbor_midpoint eq left right
          have hj : (j.val : ℂ) = 2 * (k.val : ℂ) - (i.val : ℂ) := by
            linear_combination -mid
          have hleft : (k.val : ℂ) + 1 = (i.val : ℂ) ∨
              (i.val : ℂ) + 1 = (k.val : ℂ) := by
            rcases separation_eq_one.mp left with h | h
            · exact Or.inl (by exact_mod_cast h)
            · exact Or.inr (by exact_mod_cast h)
          have bracket : 2 * ((k.val : ℂ) + 1) ^ 2 - ((i.val : ℂ) + 1) ^ 2 -
              ((j.val : ℂ) + 1) ^ 2 + 2 = 0 := by
            rw [hj]
            rcases hleft with h | h
            · rw [← h]; ring
            · have hi : (i.val : ℂ) = (k.val : ℂ) - 1 := by linear_combination h
              rw [hi]
              ring
          rw [bracket, mul_zero]
        · simp [generator, right]
      · simp [generator, left]
  simp only [Matrix.add_apply, Matrix.sub_apply] at adjusted ⊢
  linear_combination adjusted

end QuantumPath
