import P2_GroupLabelProximity.Proofs.Hadamard

namespace BasisExchange.P2

open Finset

variable {m : ℕ}

def dotCol (x y : Fin m → ℝ) : ℝ := ∑ i, x i * y i

theorem dotCol_comm (x y : Fin m → ℝ) : dotCol x y = dotCol y x := by simp [dotCol, mul_comm]

theorem dotCol_sub_smul (a b c : Fin m → ℝ) (t : ℝ) :
    dotCol a (b - t • c) = dotCol a b - t * dotCol a c := by
  simp only [dotCol, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib,
    mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem dotCol_self (x : Fin m → ℝ) : dotCol x x = ∑ i, (x i) ^ 2 := by
  simp [dotCol, pow_two]

private theorem dot_zero_vector {x : Fin m → ℝ} (zero : dotCol x x = 0) : x = 0 := by
  funext i
  have h : (x i) ^ 2 ≤ ∑ j, (x j) ^ 2 := single_le_sum (fun j _ => sq_nonneg _) (mem_univ i)
  rw [← dotCol_self, zero] at h
  have hz : (x i) ^ 2 = 0 := le_antisymm h (sq_nonneg _)
  exact pow_eq_zero hz

private theorem subtract_projection (a x : Fin m → ℝ) :
    let t := dotCol a x / dotCol a a
    let y := x - t • a
    dotCol a y = 0 ∧ dotCol y y ≤ dotCol x x := by
  classical
  let t := dotCol a x / dotCol a a
  let y := x - t • a
  change dotCol a y = 0 ∧ dotCol y y ≤ dotCol x x
  by_cases eq : dotCol a a = 0
  · have ha := dot_zero_vector eq
    simp [y, ha, dotCol]
  · have pos : 0 < dotCol a a := by
      rw [dotCol_self] at eq ⊢
      exact lt_of_le_of_ne (sum_nonneg fun j _ => sq_nonneg _) (Ne.symm eq)
    have product : t * dotCol a a = dotCol a x := div_mul_cancel₀ _ eq
    have orth : dotCol a y = 0 := by rw [y, dotCol_sub_smul, product, sub_self]
    refine ⟨orth, ?_⟩
    have same : dotCol y y = dotCol x x - t * dotCol a x := by
      rw [show dotCol y y = dotCol y x - t * dotCol y a from dotCol_sub_smul y x a t,
        dotCol_comm y a, orth, mul_zero, sub_zero, dotCol_comm y x,
        show dotCol x y = dotCol x x - t * dotCol x a from dotCol_sub_smul x x a t,
        dotCol_comm x a]
    rw [same, ← product]
    exact sub_le_self _ (by rw [← mul_assoc, ← pow_two]; positivity)

/-- Recursive Gram–Schmidt on columns, with unit diagonal and no
division by a zero pivot. The annihilator invariant is used when the
orthogonalization recurses on the residual columns. -/
theorem orthogonalize_columns (n : ℕ) (a : Fin n → Fin m → ℝ) :
    ∃ (q : Fin n → Fin m → ℝ) (R : Matrix (Fin n) (Fin n) ℝ),
      (∀ k j, a j k = ∑ i, q i k * R i j) ∧ R.BlockTriangular id ∧
      (∀ j, R j j = 1) ∧ (∀ i j, i ≠ j → dotCol (q i) (q j) = 0) ∧
      (∀ i, dotCol (q i) (q i) ≤ dotCol (a i) (a i)) ∧
      (∀ w : Fin m → ℝ, (∀ j, dotCol w (a j) = 0) → ∀ j, dotCol w (q j) = 0) := by
  classical
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun _ j => Fin.elim0 j
    · exact fun i => Fin.elim0 i
    · exact Fin.elim0
    · exact Fin.elim0
    · exact Fin.elim0
    · exact fun _ _ j => Fin.elim0 j
  | succ n ih =>
    let t (j : Fin n) := dotCol (a 0) (a j.succ) / dotCol (a 0) (a 0)
    let b (j : Fin n) := a j.succ - t j • a 0
    obtain ⟨u, S, mul, upper, diag, orth, norms, annihilator⟩ := ih b
    let q := Fin.cons (a 0) u
    let R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Fin.cons (Fin.cons 1 t) (fun i => Fin.cons 0 (S i))
    refine ⟨q, R, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k j
      cases j using Fin.cases
      · simp [Fin.sum_univ_succ, q, R]
      · rw [Fin.sum_univ_succ]
        change a j.succ k = a 0 k * t j + ∑ i, u i k * S i j
        rw [← mul]
        simp only [b, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
    · intro i j lower
      cases i using Fin.cases <;> cases j using Fin.cases
      · omega
      · omega
      · rfl
      · exact upper (by simpa using lower)
    · intro j
      cases j using Fin.cases
      · rfl
      · exact diag _
    · have perp (j : Fin n) : dotCol (a 0) (u j) = 0 :=
        annihilator (a 0) (fun j => (subtract_projection (a 0) (a j.succ)).1) j
      intro i j ne
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (ne rfl).elim
      · exact perp _
      · rw [dotCol_comm]
        exact perp _
      · exact orth _ _ (fun eq => ne (congrArg Fin.succ eq))
    · intro i
      cases i using Fin.cases
      · exact le_rfl
      · exact (norms _).trans (subtract_projection (a 0) (a i.succ)).2
    · intro w all j
      cases j using Fin.cases
      · exact all 0
      · exact annihilator w (fun i => by rw [b, dotCol_sub_smul, all, all, mul_zero, sub_zero]) _

theorem hadamard_columns {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ i, Real.sqrt (∑ k, (A k i) ^ 2) := by
  obtain ⟨q, R, eq, upper, diag, orth, norm, _⟩ :=
    orthogonalize_columns n (fun j k => A k j)
  let Q : Matrix (Fin n) (Fin n) ℝ := fun i j => q j i
  exact hadamard_of_orthogonalization A Q R
    (by ext i j; exact eq i j) upper diag orth
    (fun i => by simpa only [Q, dotCol_self] using norm i)

end BasisExchange.P2
