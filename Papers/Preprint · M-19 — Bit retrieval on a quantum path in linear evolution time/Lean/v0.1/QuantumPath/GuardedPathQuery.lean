import QuantumPath.ExactRetrievalCosts

namespace QuantumPath

open scoped BigOperators

variable {H : Type} [Fintype H] [DecidableEq H] {N : ℕ}

/-- The budgeted feedback policy is itself a finite adaptive query
tree. It uses the given workspace unchanged between position
measurements, and the only read is at the observed target. -/
noncomputable def guardedPath (target : Site N) (fallback : Bool) :
    ℕ → ℕ → Site N → PathQuery N H
  | 0,_,x => if x=target then .read (fun b => .answer b) else .answer fallback
  | m+1,b,x => if x=target then .read (fun b => .answer b)
    else if b<tickCharge target x then .answer fallback
    else .wait (tickCharge target x/64) (by positivity)
      (fun y => guardedPath target fallback m (b-tickCharge target x) y)

private theorem wait_matches_charge (target x : Site N) (ne : x≠target) :
    (tickCharge target x : ℝ)/64=feedbackWait ((x.val : ℤ)-target.val).natAbs := by
  unfold tickCharge feedbackWait
  rw [if_neg ne]
  split <;> push_cast <;> ring

theorem guardedPath_error_mass (target : Site N) (fallback : Bool) (bits : ℕ → Bool)
    (m b : ℕ) (x : Site N) (ρ : Matrix H H ℂ) (pos : QueryTree.Positive ρ) :
    ρ.trace.re-((((guardedPath target fallback m b x).toQueryTree x).execute bits).probability
      (bits target.val) ρ).re≤guardedFailure target m b x*ρ.trace.re := by
  induction m generalizing b x ρ with
  | zero =>
    by_cases done : x=target
    · subst x
      simp [guardedPath,guardedFailure,PathQuery.toQueryTree,QueryTree.execute,Decoder.probability]
    · simp only [guardedPath,guardedFailure,if_neg done,PathQuery.toQueryTree,
        QueryTree.execute,Decoder.probability,one_mul]
      split
      · simp [QueryTree.trace_nonnegative pos]
      · simp
  | succ m ih =>
    by_cases done : x=target
    · subst x
      simp [guardedPath,guardedFailure,PathQuery.toQueryTree,QueryTree.execute,Decoder.probability]
    · by_cases stop : b<tickCharge target x
      · simp only [guardedPath,guardedFailure,if_neg done,if_pos stop,PathQuery.toQueryTree,
          QueryTree.execute,Decoder.probability,one_mul]
        split
        · simp [QueryTree.trace_nonnegative pos]
        · simp
      · let z : ℝ := tickCharge target x/64
        let K (y : Site N) := PathQuery.positionOperation (H := H) x y z
        let branch (y : Site N) := K y*ρ*(K y).conjTranspose
        let response (y : Site N) :=
          ((((guardedPath target fallback m (b-tickCharge target x) y).toQueryTree y).execute bits).
            probability (bits target.val) (branch y)).re
        have total : (∑ y, (branch y).trace.re)=ρ.trace.re :=
          PathQuery.trace_operation_total K (PathQuery.positionOperation_closed x z) ρ
        have trace (y : Site N) : (branch y).trace.re=feedbackStep N target x y*ρ.trace.re := by
          change (K y*ρ*(K y).conjTranspose).trace.re=_
          rw [show K y=PathQuery.positionOperation x y z from rfl,PathQuery.position_probability]
          simp [Complex.mul_re,feedbackStep,done,bornPosition,z,wait_matches_charge target x done]
        simp only [guardedPath,guardedFailure,if_neg done,if_neg stop,PathQuery.toQueryTree,
          QueryTree.execute,Decoder.probability,Complex.re_sum]
        change ρ.trace.re-(∑ y, response y)≤_
        have err :
            (∑ y, (branch y).trace.re-response y) ≤
              (∑ y, feedbackStep N target x y * guardedFailure target m (b-tickCharge target x) y)*ρ.trace.re := by
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro y _
          have h := ih (b-tickCharge target x) y (branch y) (QueryTree.positive_branch pos _)
          simpa [response,trace,mul_left_comm,mul_assoc,mul_comm] using h
        rw [Finset.sum_sub_distrib,total] at err
        exact err


theorem guardedPath_expected_time (target : Site N) (fallback : Bool) (bits : ℕ → Bool)
    (a : ℝ) (a0 : 0<a) (m b : ℕ) (x : Site N) (ρ : Matrix H H ℂ)
    (pos : QueryTree.Positive ρ) :
    (guardedPath (H := H) target fallback m b x).expectedTime a bits x ρ≤
      (b : ℝ)/(64*a)*ρ.trace.re := by
  have q0 (b : ℕ) : 0≤(b : ℝ)/(64*a) := div_nonneg (by positivity) (by positivity)
  induction m generalizing b x ρ with
  | zero =>
    by_cases done : x=target <;>
      simpa [guardedPath,done,PathQuery.expectedTime] using
        mul_nonneg (q0 b) (QueryTree.trace_nonnegative pos)
  | succ m ih =>
    by_cases done : x=target
    · simpa [guardedPath,done,PathQuery.expectedTime] using
        mul_nonneg (q0 b) (QueryTree.trace_nonnegative pos)
    · by_cases stop : b<tickCharge target x
      · simpa [guardedPath,done,stop,PathQuery.expectedTime] using
          mul_nonneg (q0 b) (QueryTree.trace_nonnegative pos)
      · let q := tickCharge target x
        let K (y : Site N) := PathQuery.positionOperation (H := H) x y (q/64)
        let branch (y : Site N) := K y*ρ*(K y).conjTranspose
        have total : (∑ y, (branch y).trace.re)=ρ.trace.re :=
          PathQuery.trace_operation_total K (PathQuery.positionOperation_closed x (q/64)) ρ
        have cap (y : Site N) :
            (guardedPath target fallback m (b-q) y).expectedTime a bits y (branch y) ≤
              ((b-q : ℕ) : ℝ)/(64*a)*(branch y).trace.re :=
          ih _ _ _ (QueryTree.positive_branch pos _)
        rw [guardedPath,if_neg done,if_neg stop,PathQuery.expectedTime]
        change ((q : ℝ)/64/a)*ρ.trace.re + (∑ y,
          (guardedPath target fallback m (b-q) y).expectedTime a bits y (branch y))≤_
        refine (add_le_add_left (Finset.sum_le_sum fun y _ => cap y) _).trans_eq ?_
        rw [← Finset.mul_sum,total,Nat.cast_sub (Nat.le_of_not_gt stop)]
        field_simp [ne_of_gt a0]
        ring

/-- Exact physical realization of a bounded retrieval strategy with
room for no input-dependent summary. -/
theorem certified_guarded_query (N : ℕ) (target start : Site N) (Np : 0<N)
    (a : ℝ) (a0 : 0<a) (δ : ℝ) (δ0 : 0<δ) (δ1 : δ<1/2)
    (L : ℕ) (address : N≤2^L) (fallback : Bool)
    (ρ : Matrix H H ℂ) (pos : QueryTree.Positive ρ) (norm : ρ.trace=1) :
    ∃ T : PathQuery N H, ∀ bits : ℕ → Bool,
      1-(((T.toQueryTree start).execute bits).probability (bits target.val) ρ).re≤δ ∧
      T.expectedTime a bits start ρ≤
        (((failureBits δ+1)*(2^31+16)*N : ℕ) : ℝ)/(64*a) := by
  let h := failureBits δ
  let b := (h+1)*(2^31+16)*N
  let m := 2^26*(h+1+(L+1)/2)
  refine ⟨guardedPath target fallback m b start,fun bits => ⟨?_,?_⟩⟩
  · have h := guardedPath_error_mass target fallback bits m b start ρ pos
    rw [norm,Complex.one_re,mul_one] at h
    exact h.trans (guarded_error_at_most N Np δ a δ0 δ1 target start L address).1
  · have h := guardedPath_expected_time target fallback bits a a0 m b start ρ pos
    rwa [norm,Complex.one_re,mul_one] at h

end QuantumPath
