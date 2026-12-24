import QuantumPath.FeedbackChain

namespace QuantumPath

open scoped BigOperators

def tickCharge {N : ℕ} (target from : Site N) : ℕ :=
  if from = target then 0
  else if ((from.val : ℤ)-target.val).natAbs ≤ 15 then 1
  else 16*((from.val : ℤ)-target.val).natAbs

theorem tickCharge_pos {N : ℕ} {target from : Site N} (ne : from ≠ target) :
    0 < tickCharge target from := by
  unfold tickCharge
  rw [if_neg ne]
  split
  · omega
  · have h : 0 < ((from.val : ℤ)-target.val).natAbs := by omega
    omega

theorem tickCharge_upper {N : ℕ} (target from : Site N) : tickCharge target from ≤ 16*N := by
  unfold tickCharge
  split
  · omega
  · next ne =>
    have zero : 0 < N := by
      by_contra! h
      have a := from.isLt
      have b := target.isLt
      exact ne (Fin.ext (by omega))
    have d : ((from.val : ℤ)-target.val).natAbs ≤ N := by
      have a := from.isLt
      have b := target.isLt
      omega
    split <;> omega

theorem charge_to_time {N : ℕ} (target from : Site N) {a : ℝ} (ha : 0 < a) :
    (tickCharge target from : ℝ) = (64*a)*nominalWait a ((from.val : ℤ)-target.val).natAbs := by
  have eq : ((from.val : ℤ)-target.val).natAbs = 0 ↔ from = target := by
    constructor
    · intro h; exact Fin.ext (by omega)
    · rintro rfl; simp
  unfold tickCharge nominalWait
  by_cases same : from = target
  · simp [same, eq.mpr same]
  · have nz := fun h => same (eq.mp h)
    simp only [if_neg same, if_neg nz]
    split
    · simp only [Nat.cast_one]
      field_simp [ha.ne']
    · push_cast
      field_simp [ha.ne'] <;> ring

noncomputable def tickMean {N : ℕ} (target : Site N) : ℕ → Site N → ℝ
  | 0, _ => 0
  | n+1, x => (tickCharge target x : ℝ) + ∑ y, feedbackStep N target x y * tickMean target n y

theorem positionLaw_first {N : ℕ} (target x : Site N) (n : ℕ) (z : Site N) :
    positionLaw N target x (n+1) z = ∑ y, feedbackStep N target x y * positionLaw N target y n z := by
  induction n generalizing z with
  | zero =>
    simp only [positionLaw, ite_mul, mul_ite, one_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  | succ n ih =>
    simp only [positionLaw]
    simp_rw [ih]
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    simp only [positionLaw]

theorem tickMean_forward {N : ℕ} (target x : Site N) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    tickMean target n x = (64*a)*∑ j ∈ Finset.range n, meanWait N target x a j := by
  induction n generalizing x with
  | zero => simp [tickMean]
  | succ n ih =>
    have time0 : meanWait N target x a 0 = nominalWait a ((x.val : ℤ)-target.val).natAbs := by
      simp only [meanWait, positionLaw, ite_mul, one_mul, zero_mul]
      simp
    have first (j : ℕ) :
        meanWait N target x a (j+1) =
          ∑ y, feedbackStep N target x y * meanWait N target y a j := by
      unfold meanWait
      simp only [positionLaw_first, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    rw [tickMean, Finset.sum_range_succ', time0, mul_add, charge_to_time _ _ ha]
    simp only [ih _ ha, first]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm (feedbackStep N target x _), mul_assoc]

theorem tickMean_bound {N : ℕ} (target x : Site N) (n : ℕ) :
    tickMean target n x ≤ (2 : ℝ)^30*N := by
  have h := (feedback_expected_time N target x (a := 1) one_pos).2
  have summable := (feedback_expected_time N target x (a := 1) one_pos).1
  have non (n : ℕ) : 0 ≤ meanWait N target x 1 n := by
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg (positionLaw_nonneg _ _ _ _ _)
    unfold nominalWait
    split <;> try split <;> positivity
  have fin := summable.sum_le_tsum (Finset.range n) (fun j _ => non j)
  rw [tickMean_forward target x n one_pos]
  linarith only [mul_le_mul_of_nonneg_left (fin.trans h) (by norm_num :
    0 ≤ 64*(1 : ℝ))]

theorem tickMean_mono {N : ℕ} (target : Site N) (x : Site N) :
    Monotone (fun n => tickMean target n x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero => simp [tickMean]
  | succ n ih =>
    simp only [tickMean]
    exact add_le_add_left (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (ih j) (feedbackStep_nonneg N target x j)) _

/-- Distribution of the surviving position at the first measurement
that reaches the remaining block charge. A target hit contributes
zero, including a hit on the last interval. -/
noncomputable def chargeExit {N : ℕ} (target : Site N) (budget : ℕ) (x y : Site N) : ℝ :=
  if h : x = target then 0
  else if e : budget = 0 then
    if x=y then 1 else 0
  else
    ∑ v, feedbackStep N target x v * chargeExit target (budget-tickCharge target x) v y
termination_by budget
decreasing_by
  have p := tickCharge_pos h
  omega

noncomputable def blockSurvival {N : ℕ} (target : Site N) (budget : ℕ) (x : Site N) : ℝ :=
  ∑ y, chargeExit target budget x y

theorem chargeExit_nonneg {N : ℕ} (target : Site N) (budget : ℕ) (x y : Site N) :
    0 ≤ chargeExit target budget x y := by
  induction budget using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rw [chargeExit]
    split
    · exact le_rfl
    · next outside =>
      split
      · split <;> norm_num
      · next nonzero =>
        exact Finset.sum_nonneg fun v _ => mul_nonneg (feedbackStep_nonneg _ _ _ _)
          (ih _ (by have p := tickCharge_pos outside; omega) v)

theorem blockSurvival_step {N : ℕ} (target : Site N) {budget : ℕ} (b : 0 < budget)
    {x : Site N} (outside : x ≠ target) :
    blockSurvival target budget x =
      ∑ v, feedbackStep N target x v * blockSurvival target (budget-tickCharge target x) v := by
  unfold blockSurvival
  simp only [chargeExit target budget x, dif_neg outside, dif_neg (Nat.ne_of_gt b)]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem blockSurvival_le_one {N : ℕ} (target : Site N) (budget : ℕ) (x : Site N) :
    blockSurvival target budget x ≤ 1 := by
  induction budget using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases arrived : x = target
    · simp [blockSurvival, chargeExit, arrived]
    by_cases zero : n = 0
    · subst n
      simp [blockSurvival, chargeExit, arrived]
    rw [blockSurvival_step target (Nat.pos_of_ne_zero zero) arrived]
    have shorter : n-tickCharge target x < n := by have p := tickCharge_pos arrived; omega
    calc
      _ ≤ ∑ j, feedbackStep N target x j * 1 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih _ shorter j)
          (feedbackStep_nonneg _ _ _ _)
      _ = _ := by simpa only [mul_one] using feedbackStep_total N target x

/-- A surviving block must have spent its entire threshold.
This weighted survival inequality is the block Markov bound, with
dependent interval lengths and no conditioning on future outcomes. -/
theorem block_charge_lower {N : ℕ} (target : Site N) (budget : ℕ) (x : Site N) :
    (budget : ℝ)*blockSurvival target budget x ≤ tickMean target budget x := by
  induction budget using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases zero : n = 0
    · subst n; simp [tickMean]
    have step : (tickCharge target x : ℝ) ≤ tickMean target n x := by
      cases n with
      | zero => contradiction
      | succ k =>
        simp only [tickMean]
        have nn : 0 ≤ tickMean target k.succ x := (tickMean_mono target x (Nat.zero_le _)).trans'
          (show 0 ≤ tickMean target 0 x by simp [tickMean])
        have sum : 0 ≤ ∑ y, feedbackStep N target x y*tickMean target k y :=
          Finset.sum_nonneg fun y _ => mul_nonneg (feedbackStep_nonneg _ _ _ _)
            (by simpa [tickMean] using tickMean_mono target y (Nat.zero_le k))
        linarith
    by_cases arrived : x = target
    · have non := step.trans' (show 0 ≤ (tickCharge target x : ℝ) by positivity)
      simpa [blockSurvival, chargeExit, arrived] using non
    by_cases small : n ≤ tickCharge target x
    · have h := mul_le_mul_of_nonneg_left (blockSurvival_le_one target n x) (by positivity : 0 ≤ (n : ℝ))
      simp only [mul_one] at h
      exact h.trans ((by exact_mod_cast small : (n : ℝ) ≤ tickCharge target x).trans step)
    have qpos := tickCharge_pos arrived
    let rem := n-tickCharge target x
    have less : rem < n := by dsimp [rem]; omega
    have sum :
        (rem : ℝ)*blockSurvival target n x ≤
          ∑ y, feedbackStep N target x y*tickMean target rem y := by
      rw [blockSurvival_step target (Nat.pos_of_ne_zero zero) arrived, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro y _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ih rem less y) (feedbackStep_nonneg _ _ _ _)
    have nsplit : (n : ℝ) = (tickCharge target x : ℝ)+rem := by
      dsimp [rem]
      rw [Nat.cast_sub (by omega)]
      ring
    rw [nsplit, add_mul]
    cases n with
    | zero => contradiction
    | succ k =>
      simp only [tickMean]
      have half := mul_le_mul_of_nonneg_left (blockSurvival_le_one target (k+1) x)
        (by positivity : 0 ≤ (tickCharge target x : ℝ))
      refine add_le_add (by simpa only [mul_one] using half) (sum.trans ?_)
      exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (tickMean_mono target y (by omega : rem ≤ k)) (feedbackStep_nonneg _ _ _ _)

theorem block_survival_half {N : ℕ} (h : 0 < N) (target x : Site N) :
    blockSurvival target (2^31*N) x ≤ 1/2 := by
  have cost := (block_charge_lower target (2^31*N) x).trans (tickMean_bound target x (2^31*N))
  have cast : (0 : ℝ) < N := by exact_mod_cast h
  push_cast at cost
  nlinarith [mul_nonneg cast.le (show (0 : ℝ) ≤ 2^30 by positivity)]

noncomputable def survivingBlocks {N : ℕ} (target : Site N) (budget : ℕ) :
    ℕ → Site N → ℝ
  | 0, _ => 1
  | n+1, x => ∑ y, chargeExit target budget x y * survivingBlocks target budget n y

theorem survivingBlocks_pow {N : ℕ} (hp : 0 < N) (target : Site N) (n : ℕ) (x : Site N) :
    survivingBlocks target (2^31*N) n x ≤ (1/2 : ℝ)^n := by
  induction n generalizing x with
  | zero => simp [survivingBlocks]
  | succ n ih =>
    simp only [survivingBlocks, pow_succ]
    calc
      _ ≤ ∑ y, chargeExit target (2^31*N) x y * (1/2 : ℝ)^n :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (chargeExit_nonneg _ _ _ _)
      _ ≤ _ := by rw [← Finset.sum_mul, mul_comm]; exact
        mul_le_mul_of_nonneg_left (block_survival_half hp target x) (by positivity)

end QuantumPath
