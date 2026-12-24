import QuantumPath.BudgetBlocks

namespace QuantumPath

open scoped BigOperators

inductive GuardResult
  | hit
  | failure
  | unfinished
  deriving DecidableEq

def applyGuards {N : ℕ} (target : Site N) :
    Site N → List (Site N) → ℕ → ℕ → GuardResult
  | x, xs, ticks, count =>
    if x = target then .hit
    else if count = 0 ∨ ticks < tickCharge target x then .failure
    else match xs with
      | [] => .unfinished
      | y :: rest => applyGuards target y rest (ticks-tickCharge target x) (count-1)

def exactTraceCosts {N : ℕ} (target : Site N) : Site N → List (Site N) → Option (ℕ × ℕ)
  | x, path =>
    if x = target then some (0,0)
    else match path with
      | [] => none
      | y :: rest => (exactTraceCosts target y rest).map (fun (t,m) => (tickCharge target x+t, m+1))

/-- Target testing precedes both guards. On the same outcome list,
the capped protocol hits exactly when the unrestricted first hit
costs at most both budgets, even on their last allowed interval. -/
theorem budget_guards_iff {N : ℕ} (target x : Site N) (path : List (Site N))
    (ticks count : ℕ) :
    applyGuards target x path ticks count = .hit ↔
      ∃ t m, exactTraceCosts target x path = some (t,m) ∧ t ≤ ticks ∧ m ≤ count := by
  induction path generalizing x ticks count with
  | nil =>
    by_cases hit : x = target
    · simp [applyGuards, exactTraceCosts, hit]
    · by_cases stop : count=0 ∨ ticks<tickCharge target x <;>
        simp [applyGuards, exactTraceCosts, hit, stop]
  | cons y path ih =>
    by_cases hit : x = target
    · simp [applyGuards, exactTraceCosts, hit]
    · rw [applyGuards, exactTraceCosts, if_neg hit, if_neg hit]
      by_cases stop : count=0 ∨ ticks<tickCharge target x
      · rw [if_pos stop]
        refine ⟨fun eq => by cases eq, ?_⟩
        rintro ⟨t,m,eq,ticksOk,countOk⟩
        cases tail : exactTraceCosts target y path with
        | none => simp [tail] at eq
        | some p =>
          rcases p with ⟨left,right⟩
          simp only [tail, Option.map_some, Option.some.injEq, Prod.mk.injEq] at eq
          obtain ⟨rfl,rfl⟩ := eq
          rcases stop with empty | short <;> omega
      · rw [if_neg stop, ih]
        have p : 0 < count := by omega
        have q : tickCharge target x ≤ ticks := by omega
        constructor
        · rintro ⟨t,m,eq,tickOk,countOk⟩
          exact ⟨tickCharge target x+t, m+1, by simp [eq], by omega, by omega⟩
        · rintro ⟨t,m,eq,tickOk,countOk⟩
          cases tail : exactTraceCosts target y path with
          | none => simp [tail] at eq
          | some pair =>
            rcases pair with ⟨left,right⟩
            simp only [tail, Option.map_some, Option.some.injEq, Prod.mk.injEq] at eq
            exact ⟨left,right,tail,by omega,by omega⟩

/-- The first completed block of an interval charge list takes at
least its threshold, and its last charge overshoots by at most the
largest individual interval charge. -/
def firstChargeBlock : ℕ → List ℕ → Option (List ℕ × List ℕ)
  | _, [] => none
  | b, x :: xs =>
    if b ≤ x then some ([x], xs)
    else (firstChargeBlock (b-x) xs).map fun pair => (x :: pair.1, pair.2)

theorem firstChargeBlock_spec (A cap : ℕ) (xs : List ℕ)
    (each : ∀ x ∈ xs, x ≤ cap) (covers : A ≤ xs.sum) (pos : 0 < A) :
    ∃ first rest, firstChargeBlock A xs = some (first,rest) ∧
      xs = first++rest ∧ A ≤ first.sum ∧ first.sum < A+cap := by
  induction xs generalizing A with
  | nil => simp at covers; omega
  | cons a xs ih =>
    by_cases finishes : A ≤ a
    · have up := each a List.mem_cons_self
      exact ⟨[a],xs,by simp [firstChargeBlock, finishes],rfl,by simpa,by simpa using
        (show a < A+cap by omega)⟩
    · have small : a < A := by omega
      have there : A-a ≤ xs.sum := by simp only [List.sum_cons] at covers; omega
      obtain ⟨p,q,eq,split,lo,hi⟩ := ih (A-a) (fun x hx => each x (List.mem_cons_of_mem _ hx))
        there (by omega)
      exact ⟨a::p,q,by simp [firstChargeBlock, finishes, eq],by simp [split],
        by simp only [List.sum_cons]; omega, by simp only [List.sum_cons]; omega⟩

inductive CompletedBlocks (A cap : ℕ) : ℕ → List ℕ → Prop
  | zero (xs) : CompletedBlocks A cap 0 xs
  | succ {k xs first rest} : firstChargeBlock A xs = some (first,rest) →
      CompletedBlocks A cap k rest → CompletedBlocks A cap (k+1) xs

theorem exceeds_budget_survives_blocks (A cap k : ℕ) (xs : List ℕ)
    (capEvery : ∀ x ∈ xs, x ≤ cap) (pos : 0 < A)
    (expensive : k*(A+cap) < xs.sum) : CompletedBlocks A cap k xs := by
  induction k generalizing xs with
  | zero => exact .zero xs
  | succ k ih =>
    have covers : A ≤ xs.sum := by
      rw [Nat.succ_mul] at expensive
      omega
    obtain ⟨first,rest, block,eq,lo,hi⟩ := firstChargeBlock_spec A cap xs capEvery covers pos
    have remainder : k*(A+cap) < rest.sum := by
      rw [eq, List.sum_append, Nat.succ_mul] at expensive
      omega
    exact .succ block (ih rest (fun x hx => capEvery x (by rw [eq]; exact List.mem_append.mpr (Or.inr hx)))
      remainder)

theorem rho_block : feedbackRho^(2^26 : ℕ) ≤ (1/2 : ℝ) := by
  have a : feedbackAlpha*(2^26 : ℕ) = 1 := by unfold feedbackAlpha; norm_num
  have step : feedbackRho ≤ Real.exp (-feedbackAlpha) := by
    unfold feedbackRho
    linarith only [Real.add_one_le_exp (-feedbackAlpha)]
  have n : 0 ≤ feedbackRho := by unfold feedbackRho feedbackAlpha; norm_num
  calc
    _ ≤ (Real.exp (-feedbackAlpha))^(2^26 : ℕ) := pow_le_pow_left₀ n step _
    _ = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]
      congr 1
      nlinarith only [a]
    _ ≤ 1/2 := by
      rw [Real.exp_neg]
      have exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<2) exp

theorem measurement_budget_tail (N : ℕ) (target start : Site N) (h L : ℕ)
    (address : N ≤ 2^L) :
    remainingProbability N target start (2^26*(h+1+(L+1)/2)) ≤ (1/2 : ℝ)^(h+1) := by
  have dN : displacement start.val target.val ≤ N := by
    rw [distance_as_natAbs]
    exact_mod_cast (show ((start.val : ℤ)-target.val).natAbs ≤ N by
      have a := start.isLt; have b := target.isLt; omega)
  let s := (L+1)/2
  have Ls : L ≤ 2*s := by dsimp [s]; omega
  have root : Real.sqrt (displacement start.val target.val) ≤ (2 : ℝ)^s := by
    have le : (N : ℝ) ≤ (2 : ℝ)^(2*s) := by
      have addr : (N : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast address
      exact addr.trans (pow_le_pow_right₀ (by norm_num) Ls)
    rw [mul_comm, pow_mul] at le
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ (2 : ℝ)^s)] using
      Real.sqrt_le_sqrt (dN.trans le)
  have rr : 0 ≤ feedbackRho := by unfold feedbackRho feedbackAlpha; norm_num
  apply (feedback_measurement_tail N target start _).trans
  change feedbackRho^(2^26*(h+1+s)) * Real.sqrt (displacement start.val target.val) ≤ _
  rw [pow_mul]
  refine (mul_le_mul (pow_le_pow_left₀ (pow_nonneg rr _) rho_block _) root
    (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_add]
  have eq : (1/2 : ℝ)^s * (2 : ℝ)^s = 1 := by rw [← mul_pow]; norm_num
  rw [mul_assoc, eq, mul_one]

theorem guard_failure_union (tickFailure measurementFailure failure : ℝ) (h : ℕ)
    (tickTail : tickFailure ≤ (1/2 : ℝ)^(h+1))
    (measurementTail : measurementFailure ≤ (1/2 : ℝ)^(h+1))
    (contained : failure ≤ tickFailure+measurementFailure) :
    failure ≤ (1/2 : ℝ)^h := by
  rw [pow_succ] at tickTail measurementTail
  linarith

end QuantumPath
