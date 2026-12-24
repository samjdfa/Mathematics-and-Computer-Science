import QuantumPath.BinaryController

namespace QuantumPath

structure GuardTrace where
  result : GuardResult
  charged : ℕ
  measurements : ℕ

/-- Executable budgets on a supplied outcome stream. The completed
prefix, including a prefix that stops at a guard, reports actual
tick and observation charges. -/
def runGuardTrace {N : ℕ} (target : Site N) :
    Site N → List (Site N) → ℕ → ℕ → GuardTrace
  | x,ys,b,m =>
    if x=target then ⟨.hit,0,0⟩
    else if m=0 ∨ b<tickCharge target x then ⟨.failure,0,0⟩
    else match ys with
    | [] => ⟨.unfinished,0,0⟩
    | y::ys =>
      let rest := runGuardTrace target y ys (b-tickCharge target x) (m-1)
      ⟨rest.result,tickCharge target x+rest.charged,rest.measurements+1⟩

theorem runGuardTrace_cost {N : ℕ} (target start : Site N) (ys : List (Site N))
    (b m : ℕ) :
    let trace := runGuardTrace target start ys b m
    trace.result=applyGuards target start ys b m ∧
      trace.charged≤b ∧ trace.measurements≤m ∧ trace.measurements≤ys.length := by
  induction ys generalizing start b m with
  | nil =>
    by_cases hit : start=target
    · simp [runGuardTrace,applyGuards,hit]
    · by_cases stop : m=0 ∨ b<tickCharge target start <;>
        simp [runGuardTrace,applyGuards,hit,stop]
  | cons y ys ih =>
    by_cases hit : start=target
    · simp [runGuardTrace,applyGuards,hit]
    · by_cases stop : m=0 ∨ b<tickCharge target start
      · simp [runGuardTrace,applyGuards,hit,stop]
      · obtain ⟨res,ticks,count,prefix⟩ := ih y (b-tickCharge target start) (m-1)
        simp only [runGuardTrace,applyGuards,hit,stop,if_false,List.length_cons]
        exact ⟨res,by omega,by omega,by omega⟩

theorem runGuardTrace_accepts_exactly {N : ℕ} (target start : Site N) (ys : List (Site N))
    (b m : ℕ) :
    (runGuardTrace target start ys b m).result=.hit ↔
      ∃ q r, exactTraceCosts target start ys=some (q,r) ∧ q≤b ∧ r≤m := by
  rw [(runGuardTrace_cost target start ys b m).1]
  exact budget_guards_iff target start ys b m

theorem runGuardTrace_elapsed {N : ℕ} (target start : Site N) (ys : List (Site N))
    (a : ℝ) (a0 : 0<a) (b m : ℕ) :
    ((runGuardTrace target start ys b m).charged : ℝ)/(64*a)≤(b : ℝ)/(64*a) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (runGuardTrace_cost target start ys b m).2.1

theorem runGuardTrace_already_at_target {N : ℕ} (target : Site N) (ys : List (Site N))
    (b m : ℕ) :
    runGuardTrace target target ys b m=⟨.hit,0,0⟩ := by
  cases ys <;> simp [runGuardTrace]

/-- For an exact binary output, a guarded computation reads only
at its target on success. Only the probability of guard failure
can contribute to its error. -/
def guardedAnswer {N : ℕ} (target : Site N) (bits : Site N → Bool) (fallback : Bool) :
    GuardTrace → Bool :=
  fun result => if result.result=.hit then bits target else fallback

theorem guardedAnswer_correct {N : ℕ} (target start : Site N) (bits : Site N → Bool)
    (fallback : Bool) (ys : List (Site N)) (b m : ℕ)
    (hit : (runGuardTrace target start ys b m).result=.hit) :
    guardedAnswer target bits fallback (runGuardTrace target start ys b m)=bits target := by
  simp [guardedAnswer,hit]

end QuantumPath
