import QuantumPath.AdaptiveGuard

namespace QuantumPath.PerturbedTiming

open Filter
open scoped BigOperators Topology

variable {N : ℕ} {t : Site N} (W : PerturbedTiming t)

theorem perturbed_rho_block :
    (1-feedbackAlpha/2)^(2^27 : ℕ) ≤ (1/2 : ℝ) := by
  let α := feedbackAlpha/2
  have a : α*(2^27 : ℕ)=1 := by norm_num [α,feedbackAlpha]
  have step : 1-α ≤ Real.exp (-α) := by linarith [Real.add_one_le_exp (-α)]
  have n : 0 ≤ 1-α := by norm_num [α,feedbackAlpha]
  calc
    _ ≤ (Real.exp (-α))^(2^27 : ℕ) := pow_le_pow_left₀ n step _
    _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; congr 1; nlinarith only [a]
    _ ≤ 1/2 := by
      rw [Real.exp_neg]
      have exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<2) exp

theorem perturbed_charge_limit (Np : 0 < N) (x : List (Site N) × Site N) :
    W.clock.charge x ≤ 64*N := by
  by_cases done : x.2=t
  · simp [clock,done]
  · have h := tickCharge_upper t x.2
    simp only [clock,if_neg done]
    omega

theorem perturbed_block_half (Np : 0 < N) (x : List (Site N) × Site N) :
    W.clock.block (2^33*N) (fun _ => 1) x ≤ 1/2 := by
  have h := (W.clock.block_markov (2^33*N) x).trans (W.perturbed_tick_mean (2^33*N) x)
  have pr : (0 : ℝ)<N := by exact_mod_cast Np
  push_cast at h
  have pos : 0 < (2 : ℝ)^33*N := by positivity
  apply (le_of_mul_le_mul_left ?_ pos)
  linarith

private theorem perturbed_address (x : List (Site N) × Site N) (L : ℕ) (addr : N≤2^L) :
    W.pot x ≤ (2 : ℝ)^((L+1)/2) := by
  have dN : displacement x.2.val t.val≤N := by
    rw [distance_as_natAbs]
    exact_mod_cast (show ((x.2.val : ℤ)-t.val).natAbs≤N by have := x.2.isLt; have := t.isLt; omega)
  have h : (N : ℝ)≤(2 : ℝ)^(2*((L+1)/2)) :=
    (show (N : ℝ)≤(2 : ℝ)^L by exact_mod_cast addr).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [Nat.mul_comm 2,pow_mul] at h
  simpa only [pot,Real.sqrt_sq (by positivity : 0 ≤ (2 : ℝ)^((L+1)/2))] using
    Real.sqrt_le_sqrt (dN.trans h)

theorem perturbed_measurement_budget (x : List (Site N) × Site N)
    (h L : ℕ) (addr : N≤2^L) :
    W.clock.noHit (2^27*(h+1+(L+1)/2)) x ≤ (1/2 : ℝ)^(h+1) := by
  let s := (L+1)/2
  have ρ0 : 0 ≤ 1-feedbackAlpha/2 := by norm_num [feedbackAlpha]
  refine (W.perturbed_tail _ x).trans ?_
  change (1-feedbackAlpha/2)^(2^27*(h+1+s))*W.pot x ≤ _
  rw [pow_mul]
  refine (mul_le_mul (pow_le_pow_left₀ (pow_nonneg ρ0 _) perturbed_rho_block _)
    (W.perturbed_address x L addr) (W.pot_nonneg x) (by positivity)).trans_eq ?_
  have eq : (1/2 : ℝ)^s*(2 : ℝ)^s=1 := by rw [← mul_pow]; norm_num
  rw [pow_add,mul_assoc,eq,mul_one]

/-- The two inflated budgets in Appendix A give the exact stated
failure probability for history-dependent duration errors. -/
theorem perturbed_guard_failure (Np : 0 < N) (x : List (Site N) × Site N)
    (h L : ℕ) (addr : N≤2^L) :
    W.clock.guard (2*(2^26*(h+1+(L+1)/2))) (4*((h+1)*(2^31+16)*N)) x ≤
      (1/2 : ℝ)^h := by
  let m := 2^27*(h+1+(L+1)/2)
  let b := (h+1)*(2^33*N+64*N)
  have meq : 2*(2^26*(h+1+(L+1)/2))=m := by unfold m; rw [← Nat.mul_assoc]; rfl
  have beq : 4*((h+1)*(2^31+16)*N)=b := by
    unfold b
    rw [← Nat.mul_assoc, Nat.mul_comm 4 (h+1), Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc 4]
    rw [← Nat.add_mul]
    rfl
  rw [meq,beq]
  have bound := W.clock.block_cap (2^33*N) (64*N) (W.perturbed_charge_limit Np)
    (W.perturbed_block_half Np) (h+1) m x
  exact guard_failure_union _ _ _ _ bound (W.perturbed_measurement_budget x h L addr)
    (W.clock.guard_union m b x)

theorem dimensionless_wait_positive_and_bounded (hist : List (Site N)) (x : Site N) (ne : x≠t) :
    0 < W.wait hist x ∧ W.wait hist x ≤ ((W.clock.charge (hist,x) : ℕ) : ℝ)/64 := by
  let d := ((x.val : ℤ)-t.val).natAbs
  have dp : 0 < d := Int.natAbs_pos.mpr (fun h => ne (Fin.ext (by omega)))
  have charge : (tickCharge t x : ℝ)/64=feedbackWait d := by
    simp only [tickCharge,ne,if_false,feedbackWait,d]
    split <;> push_cast <;> ring
  have q1 : (1 : ℝ)≤tickCharge t x := by exact_mod_cast tickCharge_pos ne
  have err := abs_le.mp (W.tolerance hist x ne)
  change -(feedbackAlpha/2) ≤ W.wait hist x-feedbackWait d ∧
    W.wait hist x-feedbackWait d≤feedbackAlpha/2 at err
  rw [← charge] at err
  have a : feedbackAlpha/2 < 1/64 := by norm_num [feedbackAlpha]
  constructor
  · linarith [err.1]
  · simp only [clock,ne,if_false,Nat.cast_add,Nat.cast_one]
    linarith [err.2]

noncomputable def evolutionMean (a : ℝ) : ℕ → (List (Site N) × Site N) → ℝ
  | 0, _ => 0
  | n+1, x => if x.2=t then 0 else W.wait x.1 x.2/a + W.clock.avg (evolutionMean a n) x

theorem perturbed_evolution_mean (a : ℝ) (a0 : 0 < a) (n : ℕ) (x : List (Site N) × Site N) :
    W.evolutionMean a n x ≤ (2 : ℝ)^26*N/a := by
  let c := (64*a)⁻¹
  have c0 : 0 ≤ c := by positivity
  have dom (n : ℕ) (x : List (Site N) × Site N) :
      W.evolutionMean a n x≤c*W.clock.chargedMean n x := by
    induction n generalizing x with
    | zero => simp [evolutionMean,AdaptiveClock.chargedMean]
    | succ n ih =>
      by_cases done : x.2=t
      · simp [evolutionMean,AdaptiveClock.chargedMean,clock,done]
      · simp only [evolutionMean,if_neg done,AdaptiveClock.chargedMean,clock,decide_eq_true_eq,mul_add]
        have dh := div_le_div_of_nonneg_right
          (W.dimensionless_wait_positive_and_bounded x.1 x.2 done).2 a0.le
        have step : W.wait x.1 x.2/a ≤ c*(W.clock.charge x : ℝ) := by
          refine dh.trans_eq ?_
          unfold c
          field_simp [ne_of_gt a0]
        exact add_le_add step ((W.clock.avg_mono fun _ => ih _).trans_eq (W.clock.avg_scale _ _ _))
  refine ((dom n x).trans (mul_le_mul_of_nonneg_left (W.perturbed_tick_mean n x) c0)).trans_eq ?_
  unfold c
  field_simp [ne_of_gt a0]
  norm_num

theorem perturbed_almost_sure (x : List (Site N) × Site N) :
    Tendsto (fun n => W.clock.noHit n x) atTop (𝓝 0) := by
  have q0 : 0 ≤ 1-feedbackAlpha/2 := by norm_num [feedbackAlpha]
  have q1 : 1-feedbackAlpha/2 < 1 := by norm_num [feedbackAlpha]
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).mul_const (W.pot x)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa only [zero_mul] using lim)
    (fun n => (W.clock.noHit_unit n x).1) (fun n => W.perturbed_tail n x)

theorem perturbed_expected_measurements (x : List (Site N) × Site N) (L : ℕ) (addr : N≤2^L) :
    Summable (fun n => W.clock.noHit n x) ∧
      (∑' n, W.clock.noHit n x) ≤ (2 : ℝ)^27*((L+1)/2+1 : ℕ) := by
  let s := (L+1)/2
  let k : ℕ := 2^27*s
  let q := 1-feedbackAlpha/2
  have q0 : 0 ≤ q := by norm_num [q,feedbackAlpha]
  have q1 : q<1 := by norm_num [q,feedbackAlpha]
  have lk : q^k*W.pot x ≤ 1 := by
    rw [k,pow_mul]
    have b := pow_le_pow_left₀ (pow_nonneg q0 _) perturbed_rho_block s
    have rr := mul_le_mul b (W.perturbed_address x L addr) (W.pot_nonneg x) (by positivity)
    have one : (1/2 : ℝ)^s*(2 : ℝ)^s=1 := by rw [← mul_pow]; norm_num
    exact rr.trans_eq one
  have non (n : ℕ) := (W.clock.noHit_unit n x).1
  have after (j : ℕ) : W.clock.noHit (j+k) x ≤ q^j := by
    refine (W.perturbed_tail (j+k) x).trans ?_
    rw [show 1-feedbackAlpha/2=q from rfl,pow_add,mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left lk (pow_nonneg q0 _)
  have geom : Summable (fun j : ℕ => q^j) := summable_geometric_of_lt_one q0 q1
  have ss : Summable (fun j => W.clock.noHit (j+k) x) :=
    Summable.of_nonneg_of_le (fun j => non _) after geom
  have all : Summable (fun j => W.clock.noHit j x) :=
    (summable_nat_add_iff k).mp ss
  refine ⟨all, ?_⟩
  rw [← all.sum_add_tsum_nat_add k]
  have front : (∑ j ∈ Finset.range k, W.clock.noHit j x) ≤ (k : ℝ) :=
    (Finset.sum_le_sum (fun j _ => (W.clock.noHit_unit j x).2)).trans_eq (by simp)
  have last := ss.tsum_le_tsum after geom
  rw [tsum_geometric_of_lt_one q0 q1] at last
  refine (add_le_add front last).trans_eq ?_
  simp only [k,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,s]
  norm_num [q,feedbackAlpha]
  ring

end QuantumPath.PerturbedTiming
