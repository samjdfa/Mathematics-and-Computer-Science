import QuantumPath.BudgetGuards

namespace QuantumPath

open Filter
open scoped BigOperators Topology

/-- Probability that the transition law spends more than budget ticks
during its first n measurements. The target is absorbing and has
zero charge, so every exceedance is already witnessed finitely. -/
noncomputable def chargeTail {N : ℕ} (target : Site N) : ℕ → ℕ → Site N → ℝ
  | 0, _, _ => 0
  | n+1, budget, x => if budget < tickCharge target x then 1
    else ∑ y, feedbackStep N target x y * chargeTail target n (budget-tickCharge target x) y

theorem chargeTail_bounds {N : ℕ} (target : Site N) (n b : ℕ) (x : Site N) :
    0 ≤ chargeTail target n b x ∧ chargeTail target n b x ≤ 1 := by
  induction n generalizing b x with
  | zero => simp [chargeTail]
  | succ n ih =>
    rw [chargeTail]
    split
    · norm_num
    · refine ⟨Finset.sum_nonneg fun y _ => mul_nonneg (feedbackStep_nonneg _ _ _ _)
        (ih _ y).1, ?_⟩
      calc
        _ ≤ ∑ y, feedbackStep N target x y * 1 := Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (ih _ y).2 (feedbackStep_nonneg _ _ _ _)
        _ = _ := by simp [feedbackStep_total]

theorem chargeTail_target {N : ℕ} (target : Site N) (n b : ℕ) :
    chargeTail target n b target = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chargeTail, tickCharge, feedbackStep, ih]

theorem chargeTail_budget_mono {N : ℕ} (target : Site N) (n : ℕ) (x : Site N) :
    Antitone (fun b => chargeTail target n b x) := by
  intro p q le
  induction n generalizing p q x with
  | zero => exact le_rfl
  | succ n ih =>
    by_cases small : p < tickCharge target x
    · rw [chargeTail, if_pos small]
      exact (chargeTail_bounds target _ _ _).2
    have large : ¬ q < tickCharge target x := by omega
    rw [chargeTail, chargeTail, if_neg large, if_neg small]
    exact Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (ih y (Nat.sub_le_sub_right le _)) (feedbackStep_nonneg _ _ _ _)

theorem exit_zero_mul {N : ℕ} (target x : Site N) (g : Site N → ℝ) :
    (∑ y, chargeExit target 0 x y*g y) = if x=target then 0 else g x := by
  by_cases done : x=target
  · rw [if_pos done]
    simp [chargeExit, done]
  · rw [if_neg done]
    simp [chargeExit, done, ite_mul]

/-- One stopped block accounts for the continuation after its first
threshold crossing. A single overshooting interval costs at most
the largest possible charge, independently of the incoming site. -/
theorem carry_charge_past_block {N : ℕ} (target : Site N)
    (A B n : ℕ) (g : Site N → ℝ) (nonnegative : ∀ y, 0 ≤ g y)
    (after : ∀ k ≤ n, ∀ y, chargeTail target k B y ≤ g y) (x : Site N) :
    chargeTail target n (A+16*N+B) x ≤ ∑ y, chargeExit target A x y*g y := by
  induction n generalizing A x with
  | zero =>
    simp only [chargeTail]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (chargeExit_nonneg _ _ _ _) (nonnegative y)
  | succ n ih =>
    by_cases done : x = target
    · simp [done, chargeTail_target, chargeExit]
    by_cases zero : A = 0
    · subst A
      rw [exit_zero_mul, if_neg done]
      exact (chargeTail_budget_mono target (n+1) x (by omega)).trans (after _ le_rfl x)
    let q := tickCharge target x
    have qcap : q ≤ 16*N := tickCharge_upper target x
    have fits : ¬ A+16*N+B < q := by omega
    have left : B+(A-q) ≤ A+16*N+B-q := by omega
    rw [chargeTail, if_neg fits, chargeExit target A x, dif_neg done, dif_neg zero]
    simp only [q, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    apply mul_le_mul_of_nonneg_left _ (feedbackStep_nonneg _ _ _ _)
    by_cases low : q ≤ A
    · have eq : A+16*N+B-q = (A-q)+16*N+B := by omega
      rw [eq]
      exact ih (A-q) (fun k hk => after k (hk.trans (Nat.le_succ _))) y
    · have eq : A-q=0 := by omega
      rw [eq, exit_zero_mul]
      by_cases atTarget : y=target
      · rw [atTarget, chargeTail_target, if_pos rfl]
      · rw [if_neg atTarget]
        exact (chargeTail_budget_mono target n y (by omega)).trans (after n (Nat.le_succ _) y)

theorem tick_tail_by_blocks {N : ℕ} (target : Site N) {A : ℕ} (k n : ℕ) (x : Site N) :
    chargeTail target n (k*(A+16*N)) x ≤ survivingBlocks target A k x := by
  induction k generalizing n x with
  | zero => exact (chargeTail_bounds target n _ x).2
  | succ k ih =>
    have non (z : Site N) : 0 ≤ survivingBlocks target A k z := by
      induction k generalizing z with
      | zero => simp [survivingBlocks]
      | succ k step =>
        exact Finset.sum_nonneg fun y _ => mul_nonneg (chargeExit_nonneg _ _ _ _) (step y)
    rw [Nat.succ_mul, add_comm]
    exact carry_charge_past_block target A (k*(A+16*N)) n (survivingBlocks target A k) non
      (fun m hm y => ih m y) x

theorem capped_tick_tail {N : ℕ} (N0 : 0 < N) (target x : Site N) (h n : ℕ) :
    chargeTail target n ((h+1)*(2^31+16)*N) x ≤ (1/2 : ℝ)^(h+1) := by
  rw [Nat.mul_assoc, Nat.add_mul]
  exact (tick_tail_by_blocks (A := 2^31*N) target (h+1) n x).trans
    (survivingBlocks_pow N0 target (h+1) x)

theorem feedback_expected_measurements {N : ℕ} (target start : Site N) (L : ℕ)
    (address : N ≤ 2^L) :
    Summable (remainingProbability N target start) ∧
      (∑' n, remainingProbability N target start n) ≤ (2 : ℝ)^26*((L+1)/2+1 : ℕ) := by
  let k := (2^26 : ℕ)*((L+1)/2)
  let P := remainingProbability N target start
  have nn (n : ℕ) : 0 ≤ P n := by
    unfold P remainingProbability
    exact Finset.sum_nonneg fun j _ => by split
          · exact le_rfl
          · exact positionLaw_nonneg _ _ _ _ _
  have one (n : ℕ) : P n ≤ 1 := by
    rw [← positionLaw_total N target start n]
    unfold P remainingProbability
    exact Finset.sum_le_sum fun j _ => by split
          · exact positionLaw_nonneg _ _ _ _ _
          · exact le_rfl
  have spatial : Real.sqrt (displacement start.val target.val) ≤ (2 : ℝ)^((L+1)/2) := by
    have dN : displacement start.val target.val ≤ N := by
      rw [distance_as_natAbs]
      exact_mod_cast (show ((start.val : ℤ)-target.val).natAbs ≤ N by
        have a := start.isLt; have b := target.isLt; omega)
    have le : (N : ℝ) ≤ (2 : ℝ)^(2*((L+1)/2)) :=
      (by exact_mod_cast address : (N : ℝ) ≤ (2 : ℝ)^L).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [mul_comm, pow_mul] at le
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ (2 : ℝ)^((L+1)/2))] using
      Real.sqrt_le_sqrt (dN.trans le)
  have lk : feedbackRho^k * Real.sqrt (displacement start.val target.val) ≤ 1 := by
    have p : 0 ≤ feedbackRho := by unfold feedbackRho feedbackAlpha; norm_num
    unfold k
    rw [pow_mul]
    refine (mul_le_mul (pow_le_pow_left₀ (pow_nonneg p _) rho_block _) spatial
      (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    rw [← pow_mul]
    norm_num
  have tail (n : ℕ) : P (n+k) ≤ feedbackRho^n := by
    apply (feedback_measurement_tail N target start (n+k)).trans
    rw [pow_add, mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left lk
      (pow_nonneg (by unfold feedbackRho feedbackAlpha; norm_num) n)
  have geo : Summable (fun n : ℕ => feedbackRho^n) :=
    summable_geometric_of_lt_one (by unfold feedbackRho feedbackAlpha; norm_num)
      (by unfold feedbackRho feedbackAlpha; norm_num)
  have after := Summable.of_nonneg_of_le (fun n => nn (n+k)) tail geo
  have sum : Summable P := (summable_nat_add_iff k).mp after
  refine ⟨sum, ?_⟩
  have eq : (∑ n ∈ Finset.range k, P n) + ∑' n, P (n+k) = ∑' n, P n := by
    first | exact sum.sum_add_tsum_nat_add k | exact?
  rw [← eq]
  have head : (∑ n ∈ Finset.range k, P n) ≤ k := by
    simpa using Finset.sum_le_sum (fun n (_ : n ∈ Finset.range k) => one n)
  have rest : (∑' n, P (n+k)) ≤ (2 : ℝ)^26 := by
    refine (after.tsum_le_tsum tail geo).trans_eq ?_
    rw [tsum_geometric_of_lt_one (by unfold feedbackRho feedbackAlpha; norm_num)
      (by unfold feedbackRho feedbackAlpha; norm_num)]
    unfold feedbackRho feedbackAlpha
    norm_num
  exact (add_le_add head rest).trans_eq (by unfold k; push_cast; norm_num; ring)

end QuantumPath
