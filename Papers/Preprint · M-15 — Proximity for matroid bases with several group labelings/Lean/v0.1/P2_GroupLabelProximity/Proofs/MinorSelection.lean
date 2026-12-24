import P2_GroupLabelProximity.Proofs.RationalSpan

namespace BasisExchange.P2

open Finset

variable {K : Type} [Field K] {E : Type}

/-- Independence expressed as a zero test on the column combination. -/
def ColumnIndependent {n : ℕ} (a : Fin n → E → K) : Prop :=
  ∀ c : Fin n → K, (∀ x, (∑ j, c j * a j x) = 0) → c = 0

/-- Select independent rows by pivoting on the first column. The next
pivot is selected on the complement of the current row, after
subtracting off the first-column contribution. -/
theorem select_rows (n : ℕ) {E : Type} (a : Fin n → E → K)
    (independent : ColumnIndependent a) :
    ∃ rows : Fin n ↪ E, ColumnIndependent (fun j i => a j (rows i)) := by
  classical
  induction n generalizing E with
  | zero =>
    let no : Fin 0 ↪ E := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    exact ⟨no, fun c _ => funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    have pivot : ∃ e, a 0 e ≠ 0 := by
      by_contra! none
      let c : Fin (n + 1) → K := Fin.cons 1 0
      have h := independent c (fun x => by rw [Fin.sum_univ_succ]; simp [c, none])
      have impossible := congrFun h (0 : Fin (n + 1))
      simpa [c] using impossible
    obtain ⟨e, ep⟩ := pivot
    let b (j : Fin n) (x : E) := a j.succ x - (a j.succ e / a 0 e) * a 0 x
    let μ (c : Fin n → K) : K := ∑ j, c j * (a j.succ e / a 0 e)
    have zero_at_pivot (j : Fin n) : b j e = 0 := by
      dsimp [b]
      rw [div_mul_cancel₀ _ ep, sub_self]
    have eliminate (c : Fin n → K) (x : E) :
        (∑ j, c j * b j x) =
          (∑ j, c j * a j.succ x) - μ c * a 0 x := by
      simp only [b, mul_sub, Finset.sum_sub_distrib, μ, Finset.sum_mul, mul_assoc]
    have smaller : ColumnIndependent (fun j (x : {x : E // x ≠ e}) => b j x.val) := by
      intro c zero
      let ext : Fin (n + 1) → K := Fin.cons (-(μ c)) c
      have all (x : E) : (∑ j, ext j * a j x) = 0 := by
        rw [Fin.sum_univ_succ]
        change -(μ c) * a 0 x + (∑ j, c j * a j.succ x) = 0
        have reduced : (∑ j, c j * b j x) = 0 := by
          by_cases eq : x = e
          · subst x; simp [zero_at_pivot]
          · exact zero ⟨x, eq⟩
        rw [eliminate] at reduced
        linear_combination reduced
      have h := independent ext all
      funext j
      exact congrFun h j.succ
    obtain ⟨tail, test⟩ := ih (fun j (x : {x : E // x ≠ e}) => b j x.val) smaller
    let rows : Fin (n + 1) → E := Fin.cons e (fun j => (tail j).val)
    have rowInj : Function.Injective rows := by
      intro i j eq
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · exact False.elim ((tail _).property eq.symm)
      · exact False.elim ((tail _).property eq)
      · exact congrArg Fin.succ (tail.injective (Subtype.ext eq))
    refine ⟨⟨rows, rowInj⟩, ?_⟩
    intro c all
    let d : Fin n → K := fun j => c j.succ
    have atFirst : c 0 * a 0 e + (∑ j, d j * a j.succ e) = 0 := by
      simpa only [Fin.sum_univ_succ] using all 0
    have factor : μ d * a 0 e = ∑ j, d j * a j.succ e := by
      rw [show μ d = (∑ j, d j * (a j.succ e / a 0 e)) from rfl, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc, div_mul_cancel₀ _ ep]
    have c0 : c 0 = -(μ d) := by
      have eq : (c 0 + μ d) * a 0 e = 0 := by
        rw [add_mul, factor, atFirst]
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp eq).resolve_right ep)
    have hd : d = 0 := test d (fun i => by
      have hi : c 0 * a 0 (tail i).val +
          (∑ j, d j * a j.succ (tail i).val) = 0 := by
        simpa only [Fin.sum_univ_succ] using all i.succ
      rw [eliminate, c0] at *
      linear_combination hi)
    funext j
    cases j using Fin.cases
    · simpa [μ, hd] using c0
    · exact congrFun hd _

/-- A square minor selected by the zero test has nonzero determinant.
Finite-dimensional surjectivity supplies a right inverse one column at
a time. -/
theorem minor_det_nonzero {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (independent : ColumnIndependent (fun j i => M i j)) : M.det ≠ 0 := by
  classical
  let f : (Fin n → K) →ₗ[K] (Fin n → K) :=
    { toFun := M.mulVec
      map_add' := by simp
      map_smul' := by simp }
  have injective : Function.Injective f := by
    intro x y eq
    have zero : f (x - y) = 0 := by rw [map_sub, eq, sub_self]
    have kernel := independent (x - y) (fun i => by
      simpa [f, Matrix.mulVec, dotProduct, mul_comm] using congrFun zero i)
    exact sub_eq_zero.mp kernel
  have surjective : Function.Surjective f := by
    first
    | exact (FiniteDimensional.injective_iff_surjective f).mp injective
    | exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mp injective
    | exact?
  choose col hc using fun j : Fin n => surjective (fun i => (1 : Matrix (Fin n) (Fin n) K) i j)
  let R : Matrix (Fin n) (Fin n) K := fun i j => col j i
  have mul : M * R = 1 := by
    ext i j
    simpa [f, R, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hc j) i
  intro zero
  have det := congrArg Matrix.det mul
  rw [Matrix.det_mul, zero, zero_mul, Matrix.det_one] at det
  exact zero_ne_one det

theorem select_nonzero_minor (n : ℕ) (a : Fin n → E → K)
    (independent : ColumnIndependent a) :
    ∃ rows : Fin n ↪ E, (fun i j => a j (rows i) : Matrix (Fin n) (Fin n) K).det ≠ 0 := by
  obtain ⟨rows, preserves⟩ := select_rows n a independent
  exact ⟨rows, minor_det_nonzero _ preserves⟩

end BasisExchange.P2
