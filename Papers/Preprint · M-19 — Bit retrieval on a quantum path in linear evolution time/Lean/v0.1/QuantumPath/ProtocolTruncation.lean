import QuantumPath.ProtocolTimeLower

namespace QuantumPath

open Filter MeasureTheory
open scoped BigOperators Topology

variable {C H : Type} [Fintype H] [DecidableEq H]

/-- An unbounded controller is given by the next instruction on its
classical history. Finite trees are obtained by unrolling this one
strategy, so different cutoffs agree on every earlier branch. -/
inductive QueryInstruction (C H : Type) [Fintype H] [DecidableEq H] (N : ℕ)
  | answer (b : Bool)
  | read (next : Bool → C)
  | wait (z : ℝ) (nonnegative : 0 ≤ z) (next : Site N → C)
  | operation (n : ℕ) (K : Fin n → Matrix H H ℂ)
      (normalized : ∑ j, (K j).conjTranspose*K j=1) (next : Fin n → C)

namespace QueryInstruction

variable {N : ℕ} (instruction : C → QueryInstruction C H N)

noncomputable def truncate (fallback : Bool) : ℕ → C → PathQuery N H
  | 0, _ => .answer fallback
  | n+1, c =>
    match instruction c with
    | .answer b => .answer b
    | .read next => .read fun b => truncate fallback n (next b)
    | .wait z nonneg next => .wait z nonneg fun x => truncate fallback n (next x)
    | .operation k K normal next => .operation k K normal fun i => truncate fallback n (next i)

/-- Success mass for observations that have already returned by the
cutoff. An unfinished branch contributes zero here, so increasing
the cutoff gives a monotone sequence. -/
noncomputable def returnedSuccess (bits : ℕ → Bool) (answer : Bool) :
    ℕ → C → Site N → Matrix H H ℂ → ℝ
  | 0, _, _, _ => 0
  | n+1, c, x, ρ =>
    match instruction c with
    | .answer b => if b=answer then ρ.trace.re else 0
    | .read next => returnedSuccess bits answer n (next (bits x.val)) x ρ
    | .wait z _ next => ∑ y, returnedSuccess bits answer n (next y) y
        (PathQuery.positionOperation x y z*ρ*(PathQuery.positionOperation x y z).conjTranspose)
    | .operation k K _ next => ∑ j, returnedSuccess bits answer n (next j) x (K j*ρ*(K j).conjTranspose)

theorem returned_nonneg (bits : ℕ → Bool) (answer : Bool) (n : ℕ) (c : C) (x : Site N)
    (ρ : Matrix H H ℂ) (positive : QueryTree.Positive ρ) :
    0 ≤ returnedSuccess instruction bits answer n c x ρ := by
  induction n generalizing c x ρ with
  | zero => exact le_rfl
  | succ n ih =>
    unfold returnedSuccess
    cases e : instruction c with
    | answer b => by_cases same : b=answer <;> simp [same,QueryTree.trace_nonnegative positive]
    | read next => exact ih _ _ _ positive
    | wait z h next => exact Finset.sum_nonneg fun j _ => ih _ _ _ (QueryTree.positive_branch positive _)
    | operation k K normal next => exact Finset.sum_nonneg fun j _ =>
        ih _ _ _ (QueryTree.positive_branch positive _)

theorem returned_mono (bits : ℕ → Bool) (answer : Bool) (c : C) (x : Site N)
    (ρ : Matrix H H ℂ) (positive : QueryTree.Positive ρ) :
    Monotone (fun n => returnedSuccess instruction bits answer n c x ρ) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing c x ρ with
  | zero => exact returned_nonneg instruction bits answer 1 c x ρ positive
  | succ n ih =>
    simp only [returnedSuccess]
    cases h : instruction c with
    | answer b => exact le_rfl
    | read next => exact ih _ _ _ positive
    | wait z hz next =>
      exact Finset.sum_le_sum fun j _ => ih _ _ _ (QueryTree.positive_branch positive _)
    | operation k K normal next =>
      exact Finset.sum_le_sum fun j _ => ih _ _ _ (QueryTree.positive_branch positive _)

/-- Returning a fixed bit on an unfinished branch cannot lose any
of the success mass that was witnessed by the cutoff. -/
theorem truncated_success_ge (fallback : Bool) (bits : ℕ → Bool) (answer : Bool)
    (n : ℕ) (c : C) (x : Site N) (ρ : Matrix H H ℂ) (positive : QueryTree.Positive ρ) :
    returnedSuccess instruction bits answer n c x ρ ≤
      ((((truncate instruction fallback n c).toQueryTree x).execute bits).probability answer ρ).re := by
  induction n generalizing c x ρ with
  | zero =>
    exact QueryTree.execute_probability_nonneg bits answer ((truncate instruction fallback 0 c).toQueryTree x) ρ positive
  | succ n ih =>
    simp only [returnedSuccess, truncate]
    cases e : instruction c with
    | answer b => by_cases matchBit : b=answer <;> simp [PathQuery.toQueryTree, QueryTree.execute,
        Decoder.probability, matchBit]
    | read next => exact ih _ _ _ positive
    | wait z hz next =>
      simp only [PathQuery.toQueryTree, QueryTree.execute, Decoder.probability, Complex.re_sum]
      exact Finset.sum_le_sum fun j _ => ih _ _ _ (QueryTree.positive_branch positive _)
    | operation k K normal next =>
      simp only [PathQuery.toQueryTree, QueryTree.execute, Decoder.probability, Complex.re_sum]
      exact Finset.sum_le_sum fun j _ => ih _ _ _ (QueryTree.positive_branch positive _)

theorem returned_le_trace (bits : ℕ → Bool) (answer : Bool) (n : ℕ) (c : C) (x : Site N)
    (ρ : Matrix H H ℂ) (positive : QueryTree.Positive ρ) :
    returnedSuccess instruction bits answer n c x ρ ≤ ρ.trace.re := by
  have bound := truncated_success_ge instruction false bits answer n c x ρ positive
  let D := ((truncate instruction false n c).toQueryTree x).execute bits
  have opp := QueryTree.execute_probability_nonneg bits (!answer) ((truncate instruction false n c).toQueryTree x) ρ positive
  have total := decoder_probability_total D ρ
  rw [Fintype.sum_bool] at total
  cases answer <;> simp only [Bool.not_false, Bool.not_true] at opp <;> linarith

noncomputable def eventualSuccess (bits : ℕ → Bool) (answer : Bool) (c : C) (x : Site N)
    (ρ : Matrix H H ℂ) : ℝ :=
  ⨆ n, returnedSuccess instruction bits answer n c x ρ

theorem returned_tendsto (bits : ℕ → Bool) (answer : Bool) (c : C) (x : Site N)
    (ρ : Matrix H H ℂ) (positive : QueryTree.Positive ρ) :
    Tendsto (fun n => returnedSuccess instruction bits answer n c x ρ)
      atTop (𝓝 (eventualSuccess instruction bits answer c x ρ)) := by
  have upper : BddAbove (Set.range fun n => returnedSuccess instruction bits answer n c x ρ) :=
    ⟨ρ.trace.re, by rintro _ ⟨n,rfl⟩; exact returned_le_trace instruction bits answer n c x ρ positive⟩
  exact tendsto_atTop_ciSup (returned_mono instruction bits answer c x ρ positive) upper

theorem truncate_time_mono (fallback : Bool) (a : ℝ) (a0 : 0 < a) (bits : ℕ → Bool)
    (c : C) (x : Site N) (ρ : Matrix H H ℂ) (positive : QueryTree.Positive ρ) :
    Monotone (fun n => (truncate instruction fallback n c).expectedTime a bits x ρ) := by
  have nonnegative (n : ℕ) (c : C) (x : Site N) (ρ : Matrix H H ℂ)
      (positive : QueryTree.Positive ρ) :
      0 ≤ (truncate instruction fallback n c).expectedTime a bits x ρ := by
    induction n generalizing c x ρ with
    | zero => exact le_rfl
    | succ n ih =>
      simp only [truncate]
      cases e : instruction c with
      | answer => exact le_rfl
      | read next => exact ih _ _ _ positive
      | wait z hz next => exact add_nonneg
          (mul_nonneg (div_nonneg hz a0.le) (QueryTree.trace_nonnegative positive))
          (Finset.sum_nonneg fun j _ => ih _ _ _ (QueryTree.positive_branch positive _))
      | operation k K h next => exact Finset.sum_nonneg fun j _ =>
          ih _ _ _ (QueryTree.positive_branch positive _)
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing c x ρ with
  | zero => exact nonnegative 1 _ _ _ positive
  | succ n ih =>
    simp only [truncate]
    cases e : instruction c with
    | answer => exact le_rfl
    | read next => exact ih _ _ _ positive
    | wait z hz next =>
      simp only [PathQuery.expectedTime]
      exact add_le_add_left (Finset.sum_le_sum fun j _ => ih _ _ _ (QueryTree.positive_branch positive _)) _
    | operation k K normal next =>
      simp only [PathQuery.expectedTime]
      exact Finset.sum_le_sum fun j _ => ih _ _ _ (QueryTree.positive_branch positive _)

end QueryInstruction
end QuantumPath
