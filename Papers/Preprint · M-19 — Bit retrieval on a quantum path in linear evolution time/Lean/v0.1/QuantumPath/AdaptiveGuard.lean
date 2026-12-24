import QuantumPath.TimingTolerance
import QuantumPath.AdaptiveExposure

namespace QuantumPath

open Filter
open scoped BigOperators Topology

/-- The state includes the entire available history. Rows are
indexed by the next measured site, so no finiteness of the history
space is needed. -/
structure AdaptiveClock (X Y : Type) [Fintype Y] where
  finished : X → Bool
  charge : X → ℕ
  row : X → Y → ℝ
  next : X → Y → X
  nonnegative : ∀ x y, 0 ≤ row x y
  total : ∀ x, ∑ y, row x y=1
  charge_pos : ∀ x, finished x=false → 0 < charge x

namespace AdaptiveClock

variable {X Y : Type} [Fintype Y] (K : AdaptiveClock X Y)

noncomputable def avg (f : X → ℝ) (x : X) : ℝ := ∑ y, K.row x y*f (K.next x y)

theorem avg_mono {f g : X → ℝ} {x : X} (h : ∀ y, f (K.next x y) ≤ g (K.next x y)) :
    K.avg f x ≤ K.avg g x :=
  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (K.nonnegative _ _)

theorem avg_const (c : ℝ) (x : X) : K.avg (fun _ => c) x=c := by
  rw [avg,← Finset.sum_mul,K.total,one_mul]

theorem avg_scale (c : ℝ) (f : X → ℝ) (x : X) :
    K.avg (fun s => c*f s) x = c*K.avg f x := by
  simp only [avg,Finset.mul_sum,mul_left_comm (K.row x _)]

noncomputable def noHit : ℕ → X → ℝ
  | 0, x => if K.finished x then 0 else 1
  | n+1, x => if K.finished x then 0 else K.avg (noHit n) x

noncomputable def chargedMean : ℕ → X → ℝ
  | 0, _ => 0
  | n+1, x => if K.finished x then 0 else (K.charge x : ℝ)+K.avg (chargedMean n) x

noncomputable def exceeds : ℕ → ℕ → X → ℝ
  | 0, _, _ => 0
  | n+1, b, x => if K.finished x then 0 else if b<K.charge x then 1
    else K.avg (exceeds n (b-K.charge x)) x

noncomputable def guard : ℕ → ℕ → X → ℝ
  | 0, _, x => if K.finished x then 0 else 1
  | n+1, b, x => if K.finished x then 0 else if b<K.charge x then 1
    else K.avg (guard n (b-K.charge x)) x

theorem noHit_unit (n : ℕ) (x : X) : 0 ≤ K.noHit n x ∧ K.noHit n x ≤ 1 := by
  induction n generalizing x with
  | zero => unfold noHit; split <;> norm_num
  | succ n ih =>
    unfold noHit
    split
    · norm_num
    · refine ⟨Finset.sum_nonneg (fun y _ => mul_nonneg (K.nonnegative _ _) (ih _).1),?_⟩
      exact (K.avg_mono fun y => (ih _).2).trans_eq (K.avg_const 1 x)

theorem chargedMean_mono (x : X) : Monotone (fun n => K.chargedMean n x) := by
  have h (n : ℕ) (x : X) : K.chargedMean n x ≤ K.chargedMean (n+1) x := by
    induction n generalizing x with
    | zero =>
      unfold chargedMean
      split
      · exact le_rfl
      · simp [K.avg_const]
    | succ n ih =>
      simp only [chargedMean]
      split
      · exact le_rfl
      · exact add_le_add_left (K.avg_mono fun y => ih _) _
  exact monotone_nat_of_le_succ fun n => h n x

theorem exceeds_unit (n b : ℕ) (x : X) : 0 ≤ K.exceeds n b x ∧ K.exceeds n b x ≤ 1 := by
  induction n generalizing b x with
  | zero => norm_num [exceeds]
  | succ n ih =>
    unfold exceeds
    split
    · norm_num
    · split
      · norm_num
      · exact ⟨Finset.sum_nonneg (fun y _ => mul_nonneg (K.nonnegative _ _) (ih _ _).1),
          (K.avg_mono fun y => (ih _ _).2).trans_eq (K.avg_const 1 x)⟩

theorem guard_union (m b : ℕ) (x : X) : K.guard m b x ≤ K.exceeds m b x+K.noHit m x := by
  induction m generalizing b x with
  | zero => simp [guard,exceeds,noHit]
  | succ m ih =>
    simp only [guard,exceeds,noHit]
    split
    · norm_num
    · split
      · exact le_add_of_nonneg_right (Finset.sum_nonneg fun y _ =>
          mul_nonneg (K.nonnegative _ _) (K.noHit_unit m _).1)
      · rw [← Finset.sum_add_distrib (s := Finset.univ)]
        exact Finset.sum_le_sum fun y _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left
          (ih _ _) (K.nonnegative _ _)

noncomputable def block (n : ℕ) (f : X → ℝ) (x : X) : ℝ :=
  if fin : K.finished x then 0
  else if h : n=0 then f x
  else K.avg (fun y => block (n-K.charge x) f y) x
termination_by n
decreasing_by
  have hp := K.charge_pos x (Bool.eq_false_of_not_eq_true fin)
  omega

theorem block_mono (n : ℕ) (x : X) {f g : X → ℝ} (h : ∀ y, f y ≤ g y) :
    K.block n f x ≤ K.block n g x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rw [block,block]
    split
    · exact le_rfl
    · rename_i fin
      split
      · exact h _
      · rename_i nz
        have len : n-K.charge x<n := by
          have h := K.charge_pos x (Bool.eq_false_of_not_eq_true fin)
          omega
        exact K.avg_mono fun _ => ih _ len _

theorem block_zero (n : ℕ) (x : X) : K.block n (fun _ => 0) x=0 := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rw [block]
    split
    · rfl
    · rename_i fin
      split
      · rfl
      · rename_i nz
        have len : n-K.charge x<n := by
          have h := K.charge_pos x (Bool.eq_false_of_not_eq_true fin)
          omega
        simpa only [ih _ len] using K.avg_const 0 x

theorem block_const (n : ℕ) (c : ℝ) (x : X) :
    K.block n (fun _ => c) x=c*K.block n (fun _ => 1) x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rw [block,block]
    split
    · simp
    · rename_i fin
      split
      · simp
      · rename_i nz
        have len : n-K.charge x<n := by
          have h := K.charge_pos x (Bool.eq_false_of_not_eq_true fin)
          omega
        simp only [ih _ len,K.avg_scale]

theorem block_unit (n : ℕ) (x : X) :
    0 ≤ K.block n (fun _ => 1) x ∧ K.block n (fun _ => 1) x ≤ 1 := by
  constructor
  · rw [← K.block_zero n x]
    exact K.block_mono n x (fun _ => zero_le_one)
  · induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      rw [block]
      split
      · exact zero_le_one
      · rename_i fin
        split
        · exact le_rfl
        · rename_i nz
          have len : n-K.charge x<n := by
            have h := K.charge_pos x (Bool.eq_false_of_not_eq_true fin)
            omega
          exact (K.avg_mono fun _ => ih _ len _).trans_eq (K.avg_const 1 x)

theorem block_markov (n : ℕ) (x : X) :
    (n : ℝ)*K.block n (fun _ => 1) x ≤ K.chargedMean n x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases n with
    | zero => simp [chargedMean]
    | succ k =>
      rw [block,chargedMean]
      split
      · simp
      · rename_i fin
        rw [dif_neg (Nat.succ_ne_zero k)]
        let q := K.charge x
        by_cases cap : k+1≤q
        · have non (x : X) : 0 ≤ K.chargedMean k x := K.chargedMean_mono x (Nat.zero_le k)
          have avg_non : 0 ≤ K.avg (K.chargedMean k) x := by
            rw [← K.avg_const 0 x]
            exact K.avg_mono (fun _ => non _)
          have h' := mul_le_mul_of_nonneg_left (K.block_unit (k+1) x).2
            (by positivity : 0 ≤ ((k+1 : ℕ) : ℝ))
          rw [mul_one] at h'
          have front : ((k+1 : ℕ) : ℝ) ≤ q := by exact_mod_cast cap
          change ((k+1 : ℕ) : ℝ)*K.block (k+1) (fun _ => 1) x ≤ _ at h'
          rw [block, dif_neg fin,dif_neg (Nat.succ_ne_zero k)] at h'
          linarith
        · let rem := k+1-q
          have con : 0 < q := K.charge_pos x (Bool.eq_false_of_not_eq_true fin)
          have remk : rem≤k := by dsimp [rem]; omega
          have splitSum : ((k+1 : ℕ) : ℝ) = (q : ℝ)+rem := by
            change ((k+1 : ℕ) : ℝ) = (q : ℝ)+((k+1-q : ℕ) : ℝ)
            rw [Nat.cast_sub (by omega)]
            ring
          rw [splitSum,add_mul]
          apply add_le_add
          · have h := K.block_unit (k+1) x
            rw [block,dif_neg fin,dif_neg (Nat.succ_ne_zero k)] at h
            simpa only [mul_one] using mul_le_mul_of_nonneg_left h.2 (by positivity : 0 ≤ (q : ℝ))
          · rw [← K.avg_scale]
            exact K.avg_mono fun _ => (ih rem (Nat.lt_succ_of_le remk) _).trans
              (K.chargedMean_mono _ remk)

theorem exceeds_budget (m : ℕ) (x : X) : Antitone (fun n => K.exceeds m n x) := by
  intro a b ab
  induction m generalizing a b x with
  | zero => exact le_rfl
  | succ m ih =>
    simp only [exceeds]
    split
    · rfl
    · by_cases h : a<K.charge x
      · rw [if_pos h]
        split
        · exact le_rfl
        · exact (K.avg_mono fun y => (K.exceeds_unit m _ _).2).trans_eq (K.avg_const 1 x)
      · rw [if_neg h, if_neg (by omega : ¬ b<K.charge x)]
        exact K.avg_mono fun _ => ih _ _ _ (Nat.sub_le_sub_right ab _)

theorem carry_block (U : ℕ) (cap : ∀ x, K.charge x ≤ U) (A B n : ℕ) (c : ℝ) (c0 : 0 ≤ c)
    (after : ∀ k ≤ n, ∀ x, K.exceeds k B x ≤ c) (x : X) :
    K.exceeds n (A+U+B) x ≤ K.block A (fun _ => c) x := by
  induction n generalizing A x with
  | zero =>
    rw [exceeds, ← K.block_zero A x]
    exact K.block_mono _ _ (fun _ => c0)
  | succ n ih =>
    by_cases done : K.finished x=true
    · rw [exceeds,if_pos done,block,dif_pos done]
    · by_cases zero : A=0
      · subst A
        rw [block,dif_neg done,dif_pos rfl]
        exact (K.exceeds_budget (n+1) x (by omega : B≤0+U+B)).trans (after _ le_rfl _)
      · rw [exceeds,if_neg done,if_neg (by have := cap x; omega : ¬ A+U+B<K.charge x),
          block,dif_neg done,dif_neg zero]
        apply K.avg_mono
        intro y
        by_cases h : K.charge x≤A
        · have eq : A+U+B-K.charge x=(A-K.charge x)+U+B := by omega
          rw [eq]
          exact ih _ (fun k hk => after k (hk.trans (Nat.le_succ _))) _
        · rw [show A-K.charge x=0 by omega,block]
          split
          · rename_i done'
            cases n <;> simp [exceeds,done']
          · rw [dif_pos rfl]
            exact (K.exceeds_budget n _ (by have := cap x; omega : B≤A+U+B-K.charge x)).trans
              (after n (Nat.le_succ _) _)

theorem block_cap (A U : ℕ) (cap : ∀ x, K.charge x≤U)
    (prob : ∀ x, K.block A (fun _ => 1) x ≤ 1/2) (k n : ℕ) (x : X) :
    K.exceeds n (k*(A+U)) x ≤ (1/2 : ℝ)^k := by
  induction k generalizing n x with
  | zero => simpa using (K.exceeds_unit n 0 x).2
  | succ k ih =>
    rw [Nat.succ_mul, add_comm]
    refine (K.carry_block U cap A (k*(A+U)) n ((1/2 : ℝ)^k) (by positivity)
      (fun j _ x => ih j x) x).trans ?_
    rw [K.block_const,pow_succ]
    exact mul_le_mul_of_nonneg_left (prob x) (by positivity)

end AdaptiveClock

variable {N : ℕ}

/-- A timing policy evaluates the actual dimensionless wait from
the measured history and the current measured site. -/
structure PerturbedTiming (t : Site N) where
  wait : List (Site N) → Site N → ℝ
  tolerance : ∀ hist x, x≠t →
    |wait hist x-feedbackWait ((x.val : ℤ)-t.val).natAbs| ≤ feedbackAlpha/2

namespace PerturbedTiming

variable {t : Site N} (W : PerturbedTiming t)

noncomputable def clock : AdaptiveClock (List (Site N) × Site N) (Site N) where
  finished := fun x => decide (x.2=t)
  charge := fun x => if x.2=t then 0 else tickCharge t x.2+1
  row := fun x y => bornPosition N x.2 y (W.wait x.1 x.2)
  next := fun x y => (x.2::x.1,y)
  nonnegative := fun _ _ => sq_nonneg _
  total := fun _ => bornPosition_total _ _ _
  charge_pos := by
    intro x h
    have ne : x.2≠t := by simpa using h
    simp [ne]

noncomputable def pot (x : List (Site N) × Site N) : ℝ :=
  Real.sqrt (displacement x.2.val t.val)

theorem pot_nonneg (x : List (Site N) × Site N) : 0 ≤ W.pot x := Real.sqrt_nonneg _

theorem pot_target (x : List (Site N) × Site N) (h : x.2=t) : W.pot x=0 := by
  simp [pot,h,displacement]

theorem pot_one (x : List (Site N) × Site N) (ne : x.2≠t) : 1 ≤ W.pot x := by
  rw [pot,distance_as_natAbs,← Real.sqrt_one]
  apply Real.sqrt_le_sqrt
  exact_mod_cast Int.natAbs_pos.mpr (fun h => ne (Fin.ext (by omega)))

theorem perturbed_tail (n : ℕ) (x : List (Site N) × Site N) :
    W.clock.noHit n x ≤ (1-feedbackAlpha/2)^n*W.pot x := by
  let ρ := 1-feedbackAlpha/2
  have ρ0 : 0 ≤ ρ := by norm_num [ρ,feedbackAlpha]
  induction n generalizing x with
  | zero =>
    by_cases h : x.2=t
    · simp [AdaptiveClock.noHit,clock,h,W.pot_target x h]
    · simpa [AdaptiveClock.noHit,clock,h] using W.pot_one x h
  | succ n ih =>
    by_cases h : x.2=t
    · simp [AdaptiveClock.noHit,clock,h,W.pot_target x h]
    · have cont : W.clock.avg W.pot x ≤ ρ*W.pot x := by
        simpa only [AdaptiveClock.avg,clock,pot,bornPosition,pathPotential,ρ,mul_comm] using
          perturbed_feedback_contraction N x.2 t h (W.wait x.1 x.2) (W.tolerance x.1 x.2 h)
      change (if decide (x.2=t) then 0 else W.clock.avg (W.clock.noHit n) x) ≤ _
      simp only [if_neg (by simpa using h : ¬ decide (x.2=t)=true)]
      exact ((W.clock.avg_mono fun y => ih _).trans_eq (W.clock.avg_scale _ _ _)).trans
        (by rw [pow_succ,mul_assoc]; exact mul_le_mul_of_nonneg_left cont (pow_nonneg ρ0 _))

theorem perturbed_tick_mean (n : ℕ) (x : List (Site N) × Site N) :
    W.clock.chargedMean n x ≤ (2 : ℝ)^32*N := by
  let F := fun x => (32*Real.sqrt N/(feedbackAlpha/2))*W.pot x
  have nonneg : ∀ x, 0 ≤ F x := fun x => mul_nonneg (by unfold feedbackAlpha; positivity) (W.pot_nonneg x)
  have hα : 0 < feedbackAlpha/2 := by unfold feedbackAlpha; positivity
  have pay (x : List (Site N) × Site N) (ne : x.2≠t) :
      (W.clock.charge x : ℝ) + W.clock.avg F x ≤ F x := by
    let d := ((x.2.val : ℤ)-t.val).natAbs
    have dN : d≤N := by dsimp [d]; have := x.2.isLt; have := t.isLt; omega
    have b : (W.clock.charge x : ℝ) ≤ 32*Real.sqrt N*W.pot x := by
      have q := perturbed_tick_charge_bound t x.2 ne
      have hq : (W.clock.charge x : ℝ) ≤ 32*(d : ℝ) := by
        exact_mod_cast (show W.clock.charge x≤32*d by simpa [clock,ne,d] using q)
      have rad := Real.sqrt_le_sqrt (show (d : ℝ)≤N by exact_mod_cast dN)
      have square : (d : ℝ) ≤ Real.sqrt N*Real.sqrt d := by
        rw [← Real.mul_self_sqrt (by positivity : (0 : ℝ)≤d)]
        exact mul_le_mul_of_nonneg_right rad (Real.sqrt_nonneg _)
      simpa only [pot,distance_as_natAbs,d,mul_assoc] using
        hq.trans (mul_le_mul_of_nonneg_left square (by norm_num : (0 : ℝ)≤32))
    have cont : W.clock.avg W.pot x ≤ (1-feedbackAlpha/2)*W.pot x := by
      simpa only [AdaptiveClock.avg,clock,pot,bornPosition,pathPotential,mul_comm] using
        perturbed_feedback_contraction N x.2 t ne (W.wait x.1 x.2) (W.tolerance x.1 x.2 ne)
    have scale := W.clock.avg_scale (32*Real.sqrt N/(feedbackAlpha/2)) W.pot x
    rw [show W.clock.avg F x = _ from scale]
    have estimate := mul_le_mul_of_nonneg_left cont
      (by unfold feedbackAlpha; positivity : 0 ≤ 32*Real.sqrt N/(feedbackAlpha/2))
    unfold F
    calc
      _ ≤ (32*Real.sqrt N)*W.pot x +
          (32*Real.sqrt N/(feedbackAlpha/2))*((1-feedbackAlpha/2)*W.pot x) := add_le_add b estimate
      _ = _ := by field_simp [ne_of_gt hα]; ring
  have h (n : ℕ) (x : List (Site N) × Site N) : W.clock.chargedMean n x ≤ F x := by
    induction n generalizing x with
    | zero => exact nonneg x
    | succ n ih =>
      by_cases done : x.2=t
      · simpa [AdaptiveClock.chargedMean,clock,done] using nonneg x
      · change (if decide (x.2=t) then 0 else (W.clock.charge x : ℝ) +
          W.clock.avg (W.clock.chargedMean n) x) ≤ _
        simp only [if_neg (by simpa using done : ¬ decide (x.2=t)=true)]
        exact (add_le_add_left (W.clock.avg_mono fun _ => ih _) _).trans (pay x done)
  refine (h n x).trans ?_
  have dN : displacement x.2.val t.val≤N := by
    rw [distance_as_natAbs]
    exact_mod_cast (show ((x.2.val : ℤ)-t.val).natAbs≤N by have := x.2.isLt; have := t.isLt; omega)
  have sqrt_le := Real.sqrt_le_sqrt dN
  refine (mul_le_mul_of_nonneg_left sqrt_le (by unfold feedbackAlpha; positivity :
    0 ≤ 32*Real.sqrt N/(feedbackAlpha/2))).trans_eq ?_
  rw [div_mul_eq_mul_div, mul_assoc, Real.mul_self_sqrt (by positivity)]
  norm_num [feedbackAlpha]

end PerturbedTiming
end QuantumPath
