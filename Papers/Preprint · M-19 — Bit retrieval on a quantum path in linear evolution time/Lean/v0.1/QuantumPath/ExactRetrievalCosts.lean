import QuantumPath.ControllerTrace
import QuantumPath.PhysicalTradeoff

namespace QuantumPath

open scoped BigOperators

theorem feedback_expected_time_distance (N : ℕ) (target start : Site N) {a : ℝ} (a0 : 0<a) :
    (∑' n, meanWait N target start a n) ≤
      (2 : ℝ)^24*Real.sqrt N*Real.sqrt (displacement start.val target.val)/a := by
  have summable := (feedback_expected_time N target start a0).1
  have h (n : ℕ) : (∑ j ∈ Finset.range n, meanWait N target start a j) ≤
      (2 : ℝ)^24*Real.sqrt N*Real.sqrt (displacement start.val target.val)/a := by
    refine (feedback_truncated_time N target start a0 n).trans_eq ?_
    unfold feedbackAlpha
    field_simp [ne_of_gt a0]
    norm_num
  exact le_of_tendsto (summable.hasSum.tendsto_sum_nat) (Filter.Eventually.of_forall h)

/-- The expected measurement count depends on the starting
distance, even when the rest of the path is arbitrarily long. -/
theorem feedback_measurements_distance (N : ℕ) (target start : Site N) (L : ℕ)
    (address : displacement start.val target.val≤(2 : ℝ)^L) :
    (∑' n, remainingProbability N target start n)≤(2 : ℝ)^26*((L+1)/2+1 : ℕ) := by
  let S := remainingProbability N target start
  let j := (L+1)/2
  let k := (2^26 : ℕ)*j
  have s0 (n : ℕ) : 0≤S n := by
    rw [show S n=remainingProbability N target start n from rfl,← noHit_eq_remaining]
    exact noHit_nonnegative _ _ _
  have s1 (n : ℕ) : S n≤1 := by
    rw [show S n=remainingProbability N target start n from rfl,← positionLaw_total N target start n]
    exact Finset.sum_le_sum fun y _ => by
      split
      · exact positionLaw_nonneg _ _ _ _ _
      · exact le_rfl
  have ρ0 : 0≤feedbackRho := by norm_num [feedbackRho,feedbackAlpha]
  have ρ1 : feedbackRho<1 := by norm_num [feedbackRho,feedbackAlpha]
  have root : Real.sqrt (displacement start.val target.val)≤(2 : ℝ)^j := by
    have b : displacement start.val target.val≤(2 : ℝ)^(2*j) := address.trans
      (pow_le_pow_right₀ (by norm_num) (by unfold j; omega))
    rw [Nat.mul_comm 2,pow_mul] at b
    simpa only [Real.sqrt_sq (by positivity : 0≤(2 : ℝ)^j)] using Real.sqrt_le_sqrt b
  have after (n : ℕ) : S (k+n)≤feedbackRho^n := by
    have first : feedbackRho^k * Real.sqrt (displacement start.val target.val)≤1 := by
      rw [k,pow_mul]
      refine (mul_le_mul (pow_le_pow_left₀ (pow_nonneg ρ0 _) rho_block j) root
        (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
      rw [← mul_pow]
      norm_num
    refine (feedback_measurement_tail N target start (k+n)).trans ?_
    rw [pow_add,mul_comm (feedbackRho^k),mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left first (pow_nonneg ρ0 n)
  have geom := summable_geometric_of_lt_one ρ0 ρ1
  have tl : Summable (fun n => S (n+k)) := Summable.of_nonneg_of_le (fun n => s0 _)
    (fun n => by simpa only [Nat.add_comm] using after n) geom
  have all : Summable S := (summable_nat_add_iff k).mp tl
  rw [← all.sum_add_tsum_nat_add k]
  have front : (∑ n ∈ Finset.range k, S n)≤k :=
    (Finset.sum_le_sum (fun n _ => s1 n)).trans_eq (by simp)
  have last := tl.tsum_le_tsum (fun n => by simpa only [Nat.add_comm] using after n) geom
  rw [tsum_geometric_of_lt_one ρ0 ρ1] at last
  refine (add_le_add front last).trans_eq ?_
  simp only [k,j,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  norm_num [feedbackRho,feedbackAlpha]
  ring

noncomputable def failureBits (δ : ℝ) : ℕ := ⌈Real.log (1/δ)/Real.log 2⌉₊

theorem failureBits_correct (δ : ℝ) (positive : 0<δ) (small : δ<1/2) :
    (1/2 : ℝ)^failureBits δ≤δ ∧
      (failureBits δ : ℝ)≤Real.log (1/δ)/Real.log 2+1 := by
  let x := Real.log (1/δ)/Real.log 2
  have log2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have xpos : 0≤x := by
    unfold x
    exact div_nonneg (Real.log_nonneg ((le_div_iff₀ positive).mpr (by linarith))) log2.le
  have ceiling : x≤(failureBits δ : ℝ) := Nat.le_ceil _
  have key := (div_le_iff₀ log2).mp ceiling
  have logEq : Real.exp (-Real.log (1/δ))=δ := by
    rw [Real.exp_neg,Real.exp_log (by positivity)]
    field_simp [ne_of_gt positive]
  have exp : Real.exp (-(failureBits δ : ℝ)*Real.log 2)≤δ := by
    rw [← logEq]
    apply Real.exp_le_exp.mpr
    linarith
  constructor
  · have eq : (1/2 : ℝ)^failureBits δ=Real.exp (-(failureBits δ : ℝ)*Real.log 2) := by
      rw [show -(failureBits δ : ℝ)*Real.log 2=(failureBits δ : ℝ)*(-Real.log 2) by ring,
        Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ)<2)]
      norm_num [one_div]
    rwa [eq]
  · unfold failureBits
    first
    | exact (Nat.ceil_lt_add_one xpos).le
    | exact Nat.ceil_le_add_one xpos
    | exact?

theorem guarded_error_at_most (N : ℕ) (Np : 0<N) (δ a : ℝ)
    (δ0 : 0<δ) (δ1 : δ<1/2) (target start : Site N) (L : ℕ) (address : N≤2^L) :
    let h := failureBits δ
    let ticks := (h+1)*(2^31+16)*N
    let observations := 2^26*(h+1+(L+1)/2)
    guardedFailure target observations ticks start≤δ ∧
    ∀ ys : List (Site N),
      (runGuardTrace target start ys ticks observations).charged≤ticks ∧
      (runGuardTrace target start ys ticks observations).measurements≤observations := by
  intro h ticks observations
  refine ⟨(guarded_retrieval_failure Np target start h L address).trans (failureBits_correct δ δ0 δ1).1,?_⟩
  intro ys
  have costs := runGuardTrace_cost target start ys ticks observations
  exact ⟨costs.2.1,costs.2.2.1⟩

end QuantumPath
