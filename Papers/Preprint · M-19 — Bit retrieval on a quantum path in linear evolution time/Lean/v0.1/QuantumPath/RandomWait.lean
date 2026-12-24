import QuantumPath.PerturbedCosts

namespace QuantumPath

open MeasureTheory
open scoped BigOperators

variable {N : ℕ}

theorem bornPosition_bounded (x y : Site N) (z : ℝ) :
    bornPosition N x y z≤1 := by
  rw [← bornPosition_total N x z]
  exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ y)

theorem bornPosition_continuous (x y : Site N) :
    Continuous (fun z : ℝ => bornPosition N x y z) := by
  unfold bornPosition spectralFlow
  fun_prop

/-- The actual wait may be sampled from a law depending on the
entire observed history, before sampling the Born outcome. -/
structure RandomTiming (target : Site N) where
  law : List (Site N) → Site N → Measure ℝ
  probability : ∀ h x, IsProbabilityMeasure (law h x)
  tolerance : ∀ h x, x≠target →
    ∀ᵐ z ∂law h x, |z-feedbackWait ((x.val : ℤ)-target.val).natAbs|≤feedbackAlpha/2

namespace RandomTiming

variable {target : Site N} (R : RandomTiming target)

noncomputable def row (h : List (Site N)) (x y : Site N) : ℝ :=
  ∫ z, bornPosition N x y z ∂R.law h x

private theorem position_integrable (h : List (Site N)) (x y : Site N) :
    Integrable (fun z => bornPosition N x y z) (R.law h x) := by
  letI := R.probability h x
  apply (integrable_const (1 : ℝ)).mono' (bornPosition_continuous x y).aestronglyMeasurable
  exact ae_of_all _ fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact bornPosition_bounded x y z

theorem row_nonnegative (h : List (Site N)) (x y : Site N) : 0 ≤ R.row h x y :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem row_total (h : List (Site N)) (x : Site N) : ∑ y, R.row h x y=1 := by
  letI := R.probability h x
  unfold row
  rw [← integral_finset_sum _ (fun y _ => R.position_integrable h x y)]
  simp [bornPosition_total]

theorem randomized_contraction (h : List (Site N)) (x : Site N) (ne : x≠target) :
    ∑ y, R.row h x y*Real.sqrt (displacement y.val target.val) ≤
      (1-feedbackAlpha/2)*Real.sqrt (displacement x.val target.val) := by
  letI := R.probability h x
  let f (z : ℝ) := ∑ y, bornPosition N x y z*Real.sqrt (displacement y.val target.val)
  have each : ∀ᵐ z ∂R.law h x, f z≤(1-feedbackAlpha/2)*Real.sqrt (displacement x.val target.val) :=
    (R.tolerance h x ne).mono fun z tol => by
      simpa only [f,bornPosition,pathPotential,mul_comm] using
        perturbed_feedback_contraction N x target ne z tol
  have fInt : Integrable f (R.law h x) := integrable_finset_sum _
    (fun y _ => (R.position_integrable h x y).mul_const _)
  have integral := integral_mono_ae fInt (integrable_const _) each
  have proof : (∫ z, f z ∂R.law h x) = ∑ y, R.row h x y*Real.sqrt (displacement y.val target.val) := by
    unfold f
    rw [integral_finset_sum _ (fun y _ => (R.position_integrable h x y).mul_const _)]
    simp [row,integral_mul_const]
  rw [proof] at integral
  simpa using integral

noncomputable def clock : AdaptiveClock (List (Site N) × Site N) (Site N) where
  finished := fun x => decide (x.2=target)
  charge := fun x => if x.2=target then 0 else tickCharge target x.2+1
  row := fun x y => R.row x.1 x.2 y
  next := fun x y => (x.2::x.1,y)
  nonnegative := fun x y => R.row_nonnegative x.1 x.2 y
  total := fun x => R.row_total x.1 x.2
  charge_pos := by
    intro x h
    have ne : x.2≠target := by simpa using h
    simp [ne]

/-- All finite-horizon measurement tails survive history-dependent
random duration errors. -/
theorem randomized_noHit (n : ℕ) (x : List (Site N) × Site N) :
    R.clock.noHit n x≤(1-feedbackAlpha/2)^n*Real.sqrt (displacement x.2.val target.val) := by
  have q0 : 0≤1-feedbackAlpha/2 := by norm_num [feedbackAlpha]
  induction n generalizing x with
  | zero =>
    by_cases done : x.2=target
    · simp [AdaptiveClock.noHit,clock,done,displacement]
    · simp only [AdaptiveClock.noHit,clock,decide_eq_true_eq,if_neg done,pow_zero,one_mul]
      rw [distance_as_natAbs,← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      exact_mod_cast Int.natAbs_pos.mpr (fun h => done (Fin.ext (by omega)))
  | succ n ih =>
    by_cases done : x.2=target
    · simp [AdaptiveClock.noHit,clock,done,displacement]
    · let g (x : List (Site N) × Site N) := Real.sqrt (displacement x.2.val target.val)
      have step : R.clock.avg g x≤(1-feedbackAlpha/2)*g x :=
        R.randomized_contraction x.1 x.2 done
      change (if decide (x.2=target) then 0 else R.clock.avg (R.clock.noHit n) x)≤_
      simp only [decide_eq_true_eq,if_neg done]
      refine ((R.clock.avg_mono (fun y => ih _)).trans_eq (R.clock.avg_scale _ g x)).trans ?_
      rw [pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left step (pow_nonneg q0 n)

theorem randomized_charged_mean (n : ℕ) (x : List (Site N) × Site N) :
    R.clock.chargedMean n x≤(2 : ℝ)^32*N := by
  let P (x : List (Site N) × Site N) := Real.sqrt (displacement x.2.val target.val)
  let C := 32*Real.sqrt N/(feedbackAlpha/2)
  let g (x : List (Site N) × Site N) := C*P x
  have a : 0<feedbackAlpha/2 := by norm_num [feedbackAlpha]
  have c0 : 0≤C := by unfold C; positivity
  have point (x : List (Site N) × Site N) : P x≤Real.sqrt N := by
    unfold P
    apply Real.sqrt_le_sqrt
    rw [distance_as_natAbs]
    exact_mod_cast (show ((x.2.val : ℤ)-target.val).natAbs≤N by
      have := x.2.isLt
      have := target.isLt
      omega)
  have supply (x : List (Site N) × Site N) (ne : x.2≠target) :
      (R.clock.charge x : ℝ)≤32*Real.sqrt N*P x := by
    have q := perturbed_tick_charge_bound target x.2 ne
    have qr : (R.clock.charge x : ℝ)≤32*displacement x.2.val target.val := by
      rw [distance_as_natAbs]
      exact_mod_cast (show R.clock.charge x≤32*((x.2.val : ℤ)-target.val).natAbs by
        simpa [clock,ne] using q)
    apply qr.trans
    have pr := mul_le_mul_of_nonneg_right (point x) (Real.sqrt_nonneg _)
    change P x*P x≤Real.sqrt N*P x at pr
    rw [show P x*P x=displacement x.2.val target.val from
      Real.mul_self_sqrt (abs_nonneg _)] at pr
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left pr (by norm_num : (0 : ℝ)≤32)
  have decrease (x : List (Site N) × Site N) (ne : x.2≠target) :
      (R.clock.charge x : ℝ)+R.clock.avg g x≤g x := by
    rw [show R.clock.avg g x=C*R.clock.avg P x from R.clock.avg_scale C P x]
    have next : R.clock.avg P x≤(1-feedbackAlpha/2)*P x :=
      R.randomized_contraction x.1 x.2 ne
    refine (add_le_add (supply x ne) (mul_le_mul_of_nonneg_left next c0)).trans_eq ?_
    unfold g C
    field_simp [ne_of_gt a] <;> ring
  have bound (n : ℕ) (x : List (Site N) × Site N) : R.clock.chargedMean n x≤g x := by
    induction n generalizing x with
    | zero => exact mul_nonneg c0 (Real.sqrt_nonneg _)
    | succ n ih =>
      by_cases done : x.2=target
      · simpa [AdaptiveClock.chargedMean,clock,done] using
          (mul_nonneg c0 (Real.sqrt_nonneg (displacement x.2.val target.val)))
      · change (if decide (x.2=target) then 0 else
          (R.clock.charge x : ℝ)+R.clock.avg (R.clock.chargedMean n) x)≤_
        simp only [decide_eq_true_eq,if_neg done]
        exact (add_le_add_left (R.clock.avg_mono (fun _ => ih _)) _).trans (decrease x done)
  refine ((bound n x).trans (mul_le_mul_of_nonneg_left (point x) c0)).trans_eq ?_
  unfold C
  rw [div_mul_eq_mul_div,mul_assoc,Real.mul_self_sqrt (by positivity)]
  norm_num [feedbackAlpha]

/-- The Appendix A guard bound for random premeasurement duration
errors. The same two counters work for every history. -/
theorem randomized_guard (Np : 0<N) (x : List (Site N) × Site N) (h L : ℕ) (addr : N≤2^L) :
    R.clock.guard (2*(2^26*(h+1+(L+1)/2))) (4*((h+1)*(2^31+16)*N)) x≤
      (1/2 : ℝ)^h := by
  let b := (h+1)*(2^33*N+64*N)
  let m := 2^27*(h+1+(L+1)/2)
  have meq : 2*(2^26*(h+1+(L+1)/2))=m := by unfold m; rw [← Nat.mul_assoc]; rfl
  have beq : 4*((h+1)*(2^31+16)*N)=b := by
    unfold b
    rw [← Nat.mul_assoc,Nat.mul_comm 4 (h+1),Nat.mul_assoc,Nat.mul_assoc,← Nat.mul_assoc 4,
      ← Nat.add_mul]
    rfl
  have charge (y : List (Site N) × Site N) : R.clock.charge y≤64*N := by
    by_cases done : y.2=target
    · simp [clock,done]
    · have up := tickCharge_upper target y.2
      simp only [clock,if_neg done]
      omega
  have half (y : List (Site N) × Site N) : R.clock.block (2^33*N) (fun _ => 1) y≤1/2 := by
    have h := (R.clock.block_markov (2^33*N) y).trans (R.randomized_charged_mean (2^33*N) y)
    have pr : (0 : ℝ)<N := by exact_mod_cast Np
    push_cast at h
    apply le_of_mul_le_mul_left _ (show (0 : ℝ)<2^33*N by positivity)
    linarith
  have ticks := R.clock.block_cap (2^33*N) (64*N) charge half (h+1) m x
  let s := (L+1)/2
  have ρ0 : 0≤1-feedbackAlpha/2 := by norm_num [feedbackAlpha]
  have root : Real.sqrt (displacement x.2.val target.val)≤(2 : ℝ)^s := by
    have dN : displacement x.2.val target.val≤N := by
      rw [distance_as_natAbs]
      exact_mod_cast (show ((x.2.val : ℤ)-target.val).natAbs≤N by
        have := x.2.isLt; have := target.isLt; omega)
    have up : (N : ℝ)≤(2 : ℝ)^(2*s) :=
      (show (N : ℝ)≤(2 : ℝ)^L by exact_mod_cast addr).trans
        (pow_le_pow_right₀ (by norm_num) (by unfold s; omega))
    rw [Nat.mul_comm 2,pow_mul] at up
    simpa only [Real.sqrt_sq (by positivity : 0≤(2 : ℝ)^s)] using Real.sqrt_le_sqrt (dN.trans up)
  have count : R.clock.noHit m x≤(1/2 : ℝ)^(h+1) := by
    refine (R.randomized_noHit m x).trans ?_
    rw [show m=2^27*(h+1+s) from rfl,pow_mul]
    refine (mul_le_mul (pow_le_pow_left₀ (pow_nonneg ρ0 _) PerturbedTiming.perturbed_rho_block _) root
      (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_add,mul_assoc,← mul_pow]
    norm_num
  rw [beq,meq]
  exact guard_failure_union _ _ _ _ ticks count (R.clock.guard_union m b x)

end RandomTiming
end QuantumPath
