import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Random bases, §5.2. A finite recurrence in place of infinite series.
The hypotheses are upper bounds for the three possible next steps. -/
namespace BasisExchange.RB

private noncomputable def C : ℕ → ℝ
  | 0 => 1
  | n+1 => C n / (1 - (3/4:ℝ)^(n+1))

private theorem denom (n : ℕ) : 0 < 1 - (3/4:ℝ)^(n+1) :=
  sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _))

private theorem lo (s : ℕ) : 1 ≤ C s := by
  induction s with
  | zero => simp [C]
  | succ n ih =>
    rw [C,le_div_iff₀ (denom n),one_mul]
    exact (sub_le_self _ (pow_nonneg (by norm_num) _)).trans ih

private theorem hi (s : ℕ) : C s ≤ 1000 := by
  by_cases h : 4 ≤ s
  · have aux : C s ≤ 1000 * (1 - 4 * (3/4:ℝ)^(s+1)) := by
      induction s, h using Nat.le_induction with
      | base => norm_num [C]
      | succ n _ ih =>
        rw [C,div_le_iff₀ (denom n),pow_succ (3/4:ℝ) (n+1)]
        exact ih.trans (by nlinarith [sq_nonneg ((3/4:ℝ)^(n+1))])
    have hn : 0 ≤ (3/4:ℝ)^(s+1) := pow_nonneg (by norm_num) _
    linarith
  · have cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;> norm_num [C]

/-- At s+1 ordinary labels, the ordinary step costs at most p s r.
A spare is used with probability at most ρ^(s+1). Immediate failure
has probability at most ρ^(s+1+r), where r is the number of spares. -/
structure Recurrence (ρ : ℝ) (p : ℕ → ℕ → ℝ) : Prop where
  done : ∀ r, p 0 r = 0
  empty : ∀ s, p (s+1) 0 ≤ p s 0 + ρ^(s+1)
  spare : ∀ s r, p (s+1) (r+1) ≤ p s (r+1) +
    ρ^(s+1) * p (s+1) r + ρ^((s+1)+(r+1))

variable {ρ : ℝ} {p : ℕ → ℕ → ℝ}

private theorem accumulate (hρ : 0 ≤ ρ) (hr : ρ ≤ 3/4) (r : ℕ)
    (start : p 0 r = 0)
    (step : ∀ s, p (s+1) r ≤ p s r + ρ^s * (C s * (r+1) * ρ^(r+1))) :
    ∀ s, p (s+1) r ≤ C s * (r+1) * ρ^(r+1) := by
  intro s
  induction s with
  | zero => simpa [start] using step 0
  | succ s ih =>
    apply (step (s+1)).trans
    have nonneg : 0 ≤ C (s+1) * (r+1) * ρ^(r+1) :=
      mul_nonneg (mul_nonneg (le_trans zero_le_one (lo _))
        (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (pow_nonneg hρ _)
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ hr (s+1)) nonneg
    have eq : (1 - (3/4:ℝ)^(s+1)) * C (s+1) = C s := by
      rw [C,mul_div_cancel₀ _ (denom s).ne']
    have bound := congrArg (fun x : ℝ => x * (r+1) * ρ^(r+1)) eq
    dsimp at bound
    linarith only [ih,h,bound]

/-- A uniform explicit bound, conditional on the recurrence. No assumptions
about independence of successive misses enter the algebraic proof. -/
theorem stopping (hρ : 0 ≤ ρ) (hr : ρ ≤ 3/4) (hp : Recurrence ρ p) (s d : ℕ) :
    p s d ≤ 1000 * (d+1) * ρ^(d+1) := by
  have b (r : ℕ) : ∀ j, p (j+1) r ≤ C j * (r+1) * ρ^(r+1) := by
    induction r with
    | zero =>
      apply accumulate hρ hr 0 (hp.done _)
      intro j
      apply (hp.empty j).trans
      simp only [Nat.cast_zero,zero_add,mul_one,pow_one,pow_succ,pow_zero,one_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hρ (lo j)) (pow_nonneg hρ j)) _
    | succ r ih =>
      apply accumulate hρ hr (r+1) (hp.done _)
      intro j
      have h := mul_le_mul_of_nonneg_left (ih j) (pow_nonneg hρ (j+1))
      have c := mul_le_mul_of_nonneg_right (lo j) (pow_nonneg hρ ((j+1)+(r+1)))
      apply (hp.spare j r).trans
      rw [Nat.cast_succ]
      rw [pow_add ρ (j+1) (r+1)] at c ⊢
      rw [pow_succ ρ j] at h c ⊢
      rw [pow_succ ρ (r+1)]
      linarith only [h,c]
  cases s with
  | zero =>
    rw [hp.done]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (pow_nonneg hρ _)
  | succ j =>
    exact (b d j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hi j) (add_nonneg (Nat.cast_nonneg _) zero_le_one))
      (pow_nonneg hρ _))

end BasisExchange.RB
