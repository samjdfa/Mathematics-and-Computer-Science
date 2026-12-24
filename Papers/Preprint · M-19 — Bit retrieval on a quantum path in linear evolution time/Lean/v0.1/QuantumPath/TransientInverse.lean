import QuantumPath.StableSystem

namespace QuantumPath

open scoped BigOperators

namespace FirstStepSystem

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def transientInverse (P : Matrix V V ℝ) : Matrix V V ℝ :=
  fun i j => ∑' k : ℕ, (P^k) i j

theorem continuation_delta (P : Matrix V V ℝ) (j : V) (k : ℕ) (i : V) :
    continuation P (fun v => if v=j then 1 else 0) k i=(P^k) i j := by
  induction k generalizing i with
  | zero => simp [continuation,Matrix.one_apply]
  | succ k h =>
    rw [pow_succ',Matrix.mul_apply]
    simp only [continuation,applyKernel,h]

/-- The entrywise convergent Neumann series is a two-sided inverse.
Columnwise uniqueness of the first-step equations proves the second
identity after the first has been obtained from the series. -/
theorem transient_inverse_exact (P : Matrix V V ℝ) (nonneg : ∀ i j, 0≤P i j)
    (tail : ∀ i, Summable (fun n => continuation P (fun _ => 1) n i)) :
    (∀ i j, Summable (fun n : ℕ => (P^n) i j)) ∧
    (1-P)*transientInverse P=1 ∧ transientInverse P*(1-P)=1 := by
  let A := 1-P
  let R := transientInverse P
  have column (j : V) :
      A.mulVec (fun i => R i j)=fun i => if i=j then 1 else 0 := by
    let c : V → ℝ := fun i => if i=j then 1 else 0
    have sumable := (transient_first_step P nonneg tail c).1
    have rec (i : V) : R i j=c i+applyKernel P (fun k => R k j) i := by
      have eq := (sumable i).sum_add_tsum_nat_add 1
      have endpoints : (∑ k ∈ Finset.range 1, continuation P c k i) = c i := by simp [continuation]
      rw [endpoints] at eq
      have series (v : V) : (∑' n : ℕ, continuation P c n v)=R v j := by
        simp only [c,continuation_delta,R,transientInverse]
      have next : (∑' n : ℕ, continuation P c (n+1) i)=applyKernel P (fun v => R v j) i := by
        simp only [continuation,applyKernel]
        rw [tsum_finset_sum]
        · simp only [tsum_mul_left,series]
        · exact fun v _ => (sumable v).mul_left _
      rw [next,series] at eq
      exact eq.symm
    rw [show A=1-P from rfl,Matrix.sub_mulVec,Matrix.one_mulVec]
    funext i
    change R i j-applyKernel P (fun k => R k j) i=c i
    linarith [rec i]
  have right : A*R=1 := by
    ext i j
    simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.one_apply] using congrFun (column j) i
  have unique_zero (u : V → ℝ) (hu : A.mulVec u=0) : u=0 := by
    obtain ⟨w,hw,uniq⟩ := (transient_first_step P nonneg tail (fun _ => 0)).2
    have first : u=w := uniq u hu
    have second : (0 : V → ℝ)=w := uniq 0 (by simp)
    exact first.trans second.symm
  have cancel (W : Matrix V V ℝ) (h : A*W=0) : W=0 := by
    have vector (j : V) : A.mulVec (fun i => W i j)=0 := by
      funext i
      simpa only [Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.zero_apply,Pi.zero_apply] using
        congrArg (fun X : Matrix V V ℝ => X i j) h
    ext i j
    exact congrFun (unique_zero _ (vector j)) i
  have left : R*A=1 := by
    have kill : A*(R*A-1)=0 := by
      rw [mul_sub,← mul_assoc,right,one_mul,mul_one,sub_self]
    exact sub_eq_zero.mp (cancel _ kill)
  refine ⟨?_ ,right,left⟩
  intro i j
  simpa only [continuation_delta] using
    (transient_first_step P nonneg tail (fun v => if v=j then 1 else 0)).1 i

theorem transient_inverse_action (P : Matrix V V ℝ) (nonneg : ∀ i j, 0≤P i j)
    (tail : ∀ i, Summable (fun n => continuation P (fun _ => 1) n i))
    (c u : V → ℝ) :
    (1-P).mulVec u=c ↔ u=(transientInverse P).mulVec c := by
  obtain ⟨_,right,left⟩ := transient_inverse_exact P nonneg tail
  constructor
  · intro h
    rw [← h,Matrix.mulVec_mulVec,left,Matrix.one_mulVec]
  · rintro rfl
    rw [Matrix.mulVec_mulVec,right,Matrix.one_mulVec]

end FirstStepSystem

open FirstStepSystem

theorem feedback_inverse_exact {N : ℕ} (t : Site N) :
    (∀ i j, Summable (fun n : ℕ => (feedbackTransient t^n) i j)) ∧
    (1-feedbackTransient t)*transientInverse (feedbackTransient t)=1 ∧
    transientInverse (feedbackTransient t)*(1-feedbackTransient t)=1 :=
  transient_inverse_exact _ (fun i j => feedbackStep_nonneg N t i.val j.val)
    (feedback_survival_summable t)

theorem fixed_period_inverse_exact {N : ℕ} (t : Site N) :
    (∀ i j, Summable (fun n : ℕ => (fixedPeriodTransient t^n) i j)) ∧
    (1-fixedPeriodTransient t)*transientInverse (fixedPeriodTransient t)=1 ∧
    transientInverse (fixedPeriodTransient t)*(1-fixedPeriodTransient t)=1 :=
  transient_inverse_exact _ (fun _ _ => sq_nonneg _) (fixed_period_survival_summable t)

/-- In the sixteen-edge example with target one the whole transient block
uses the short wait. Its two exact cost vectors differ by the factor 64. -/
theorem feedback_sixteen_cost_ratio (t : Site 16) (ht : t.val=1)
    (τ μ : TransientSite t → ℝ)
    (time : (1-feedbackTransient t).mulVec τ =
      fun i => feedbackWait ((i.val.val : ℤ)-t.val).natAbs)
    (count : (1-feedbackTransient t).mulVec μ = fun _ => 1) :
    τ=fun i => μ i/64 := by
  have constant (i : TransientSite t) : feedbackWait ((i.val.val : ℤ)-t.val).natAbs=1/64 := by
    have bound := i.val.isLt
    have short : ¬16≤((i.val.val : ℤ)-t.val).natAbs := by rw [ht]; omega
    simp [feedbackWait,short]
  obtain ⟨u,_,unique⟩ := (feedback_first_step_systems t).1
  have equation : (1-feedbackTransient t).mulVec (fun i => μ i/64)=
      fun i => feedbackWait ((i.val.val : ℤ)-t.val).natAbs := by
    funext i
    have count_i := congrFun count i
    change (∑ j, (1-feedbackTransient t) i j*μ j)=1 at count_i
    rw [constant]
    change (∑ j, (1-feedbackTransient t) i j*(μ j/64))=1/64
    simp only [← mul_div_assoc,← Finset.sum_div,count_i]
  exact (unique τ time).trans (unique _ equation).symm

end QuantumPath
