import RB_RandomBases.Proofs.Exponent

/-! Derive the scalar stopping bound from history-dependent branching.
The next history may record every earlier revealed row and choice. -/
namespace BasisExchange.RB

open scoped BigOperators

structure Branches (H : Type) where
  count : ℕ
  history : Fin count → H
  weight : Fin count → ℝ
  nonnegative : ∀ i, 0 ≤ weight i

noncomputable def Branches.mass {H : Type} (b : Branches H) : ℝ :=
  ∑ i, b.weight i

noncomputable def Branches.expect {H : Type} (b : Branches H) (p : H → ℝ) : ℝ :=
  ∑ i, b.weight i * p (b.history i)

theorem Branches.mass_nonneg {H : Type} (b : Branches H) : 0 ≤ b.mass :=
  Finset.sum_nonneg fun i _ => b.nonnegative i

theorem Branches.expect_le {H : Type} (b : Branches H) (p : H → ℝ) (a : ℝ)
    (h : ∀ i, p (b.history i) ≤ a) : b.expect p ≤ b.mass * a := by
  rw [Branches.expect, Branches.mass, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (b.nonnegative i)

structure WithoutSpare (H : Type) (limit : ℝ) where
  ordinary : Branches H
  abort : ℝ
  abort_nonnegative : 0 ≤ abort
  total : ordinary.mass + abort = 1
  abort_le : abort ≤ limit

structure WithSpare (HOrdinary HSpare : Type) (ordinaryMiss fullMiss : ℝ) where
  ordinary : Branches HOrdinary
  spare : Branches HSpare
  abort : ℝ
  abort_nonnegative : 0 ≤ abort
  total : ordinary.mass + spare.mass + abort = 1
  ordinary_miss : spare.mass + abort ≤ ordinaryMiss
  full_miss : abort ≤ fullMiss

/-- Transition laws conditioned on the entire current history. -/
structure HistoryProcess (ρ : ℝ) (H : ℕ → ℕ → Type) where
  noSpare : ∀ s, H (s+1) 0 → WithoutSpare (H s 0) (ρ ^ (s+1))
  withSpare : ∀ s r, H (s+1) (r+1) →
    WithSpare (H s (r+1)) (H (s+1) r) (ρ^(s+1)) (ρ^((s+1)+(r+1)))

variable {ρ : ℝ} {H : ℕ → ℕ → Type}

noncomputable def HistoryProcess.failure (T : HistoryProcess ρ H) :
    (s r : ℕ) → H s r → ℝ
  | 0, _, _ => 0
  | s+1, 0, h =>
      let n := T.noSpare s h
      n.ordinary.expect (T.failure s 0) + n.abort
  | s+1, r+1, h =>
      let n := T.withSpare s r h
      n.ordinary.expect (T.failure s (r+1)) +
        n.spare.expect (T.failure (s+1) r) + n.abort
termination_by s r _ => s + r
decreasing_by all_goals omega

private noncomputable def comparison (ρ : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | s+1, 0 => comparison ρ s 0 + ρ^(s+1)
  | s+1, r+1 => comparison ρ s (r+1) + ρ^(s+1) * comparison ρ (s+1) r + ρ^((s+1)+(r+1))
termination_by s r => s+r
decreasing_by all_goals omega

private theorem comparison_rec (ρ : ℝ) : Recurrence ρ (comparison ρ) where
  done r := by rw [comparison]
  empty s := by rw [comparison]
  spare s r := by rw [comparison]

private theorem comparison_nonnegative (hρ : 0 ≤ ρ) (s r : ℕ) :
    0 ≤ comparison ρ s r := by
  induction h : s+r using Nat.strong_induction_on generalizing s r with
  | h n ih =>
    cases s with
    | zero => rw [comparison]
    | succ s =>
      cases r with
      | zero =>
        rw [comparison]
        exact add_nonneg (ih (s+0) (by omega) s 0 rfl) (pow_nonneg hρ _)
      | succ r =>
        rw [comparison]
        exact add_nonneg (add_nonneg (ih (s+(r+1)) (by omega) s (r+1) rfl)
          (mul_nonneg (pow_nonneg hρ _) (ih ((s+1)+r) (by omega) (s+1) r rfl)))
          (pow_nonneg hρ _)

private theorem failure_le_comparison (T : HistoryProcess ρ H) (hρ : 0 ≤ ρ)
    (s r : ℕ) (history : H s r) : T.failure s r history ≤ comparison ρ s r := by
  induction h : s+r using Nat.strong_induction_on generalizing s r with
  | h n ih =>
    cases s with
    | zero => rw [HistoryProcess.failure, comparison]
    | succ s =>
      cases r with
      | zero =>
        let law := T.noSpare s history
        have hmass : law.ordinary.mass ≤ 1 := by
          linarith [law.total, law.abort_nonnegative]
        have hb := law.ordinary.expect_le (T.failure s 0) (comparison ρ s 0) (fun i =>
          ih (s+0) (by omega) s 0 (law.ordinary.history i) rfl)
        have h' := mul_le_mul_of_nonneg_right hmass (comparison_nonnegative hρ s 0)
        rw [HistoryProcess.failure, comparison]
        change law.ordinary.expect (T.failure s 0) + law.abort ≤ _
        linarith [law.abort_le]
      | succ r =>
        let law := T.withSpare s r history
        have hmass : law.ordinary.mass ≤ 1 := by
          linarith [law.total, law.abort_nonnegative, law.spare.mass_nonneg]
        have hspare : law.spare.mass ≤ ρ^(s+1) := by
          linarith [law.ordinary_miss, law.abort_nonnegative]
        have ho := law.ordinary.expect_le (T.failure s (r+1)) (comparison ρ s (r+1))
          (fun i => ih (s+(r+1)) (by omega) s (r+1) (law.ordinary.history i) rfl)
        have hs := law.spare.expect_le (T.failure (s+1) r) (comparison ρ (s+1) r)
          (fun i => ih ((s+1)+r) (by omega) (s+1) r (law.spare.history i) rfl)
        have ho' := mul_le_mul_of_nonneg_right hmass (comparison_nonnegative hρ s (r+1))
        have hs' := mul_le_mul_of_nonneg_right hspare (comparison_nonnegative hρ (s+1) r)
        rw [HistoryProcess.failure, comparison]
        change law.ordinary.expect (T.failure s (r+1)) +
          law.spare.expect (T.failure (s+1) r) + law.abort ≤ _
        linarith [law.full_miss]

/-- The analytic bound holds at every starting history, independently
of the dependence between successive reveals. -/
theorem HistoryProcess.failure_bound (T : HistoryProcess ρ H)
    (hρ : 0 ≤ ρ) (h₃ : ρ ≤ 3/4) (s d : ℕ) (history : H s d) :
    T.failure s d history ≤ 1000 * (d+1) * ρ^(d+1) :=
  (failure_le_comparison T hρ s d history).trans (stopping hρ h₃ (comparison_rec ρ) s d)

end BasisExchange.RB
