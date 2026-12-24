import QuantumPath.FixedPeriod

namespace QuantumPath

open Filter
open scoped BigOperators Topology

namespace FirstStepSystem

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def applyKernel (P : Matrix V V ℝ) (f : V → ℝ) (i : V) : ℝ :=
  ∑ j, P i j*f j

noncomputable def continuation (P : Matrix V V ℝ) (f : V → ℝ) : ℕ → V → ℝ
  | 0 => f
  | n+1 => applyKernel P (continuation P f n)

theorem applyKernel_le (P : Matrix V V ℝ) (pos : ∀ i j, 0 ≤ P i j)
    {f g : V → ℝ} (h : ∀ j, f j ≤ g j) (i : V) :
    applyKernel P f i ≤ applyKernel P g i :=
  Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (pos _ _))

theorem continuation_le (P : Matrix V V ℝ) (pos : ∀ i j, 0 ≤ P i j)
    {f g : V → ℝ} (h : ∀ j, f j ≤ g j) (n : ℕ) (i : V) :
    continuation P f n i ≤ continuation P g n i := by
  induction n generalizing i with
  | zero => exact h i
  | succ n ih => exact applyKernel_le P pos ih i

theorem continuation_scale (P : Matrix V V ℝ) (c : ℝ) (f : V → ℝ) (n : ℕ) (i : V) :
    continuation P (fun j => c*f j) n i = c*continuation P f n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [continuation, applyKernel, ih, mul_left_comm (P i _), Finset.mul_sum]

theorem continuation_abs (P : Matrix V V ℝ) (pos : ∀ i j, 0 ≤ P i j)
    (f : V → ℝ) (n : ℕ) (i : V) :
    |continuation P f n i| ≤ continuation P (fun j => |f j|) n i := by
  induction n generalizing i with
  | zero => exact le_rfl
  | succ n ih =>
    unfold continuation applyKernel
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [abs_mul,abs_of_nonneg (pos _ _)]
      exact mul_le_mul_of_nonneg_left (ih _) (pos _ _))

/-- The Neumann series solves the conditional first-step equations
for any per-observation charge whenever survival is summable. -/
theorem transient_first_step (P : Matrix V V ℝ) (pos : ∀ i j, 0 ≤ P i j)
    (tail : ∀ i, Summable (fun n => continuation P (fun _ => 1) n i))
    (c : V → ℝ) :
    (∀ i, Summable (fun n => continuation P c n i)) ∧
      ∃! u : V → ℝ, (1-P).mulVec u=c := by
  classical
  let M := ∑ j, |c j|
  have point (j : V) : |c j| ≤ M :=
    Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_univ j)
  have absBound (n : ℕ) (i : V) : |continuation P c n i| ≤ M*continuation P (fun _ => 1) n i := by
    refine (continuation_abs P pos c n i).trans ?_
    have h := continuation_le P pos (show ∀ j, |c j| ≤ M*1 from fun j => by simpa using point j) n i
    simpa only [continuation_scale] using h
  have sum (i : V) : Summable (fun n => continuation P c n i) :=
    Summable.of_norm_bounded ((tail i).mul_left M) (fun n => by simpa [Real.norm_eq_abs] using absBound n i)
  let u (i : V) := ∑' n, continuation P c n i
  have rec (i : V) : u i = c i + applyKernel P u i := by
    have eq := (sum i).sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, continuation] at eq
    have pull : (∑' n, ∑ j, P i j*continuation P c n j) =
        ∑ j, P i j * u j := by
      rw [tsum_finset_sum]
      · simp only [u, tsum_mul_left]
      · intro j _
        exact (sum j).mul_left _
    simpa only [u,applyKernel,pull,Nat.add_comm 1] using eq.symm
  have expose (f : V → ℝ) : (1-P).mulVec f=c ↔ ∀ i, f i=c i+applyKernel P f i := by
    constructor
    · intro h i
      have eq := congrFun h i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at eq
      change f i-applyKernel P f i=c i at eq
      linarith
    · intro h
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      funext i
      change f i-applyKernel P f i=c i
      linarith [h i]
  refine ⟨sum, u, (expose _).mpr rec, ?_⟩
  intro other ho
  have ho' := (expose _).mp ho
  let l (i : V) := other i-u i
  have fix (i : V) : applyKernel P l i = l i := by
    have eq : applyKernel P l i = applyKernel P other i-applyKernel P u i := by
      simp only [applyKernel,l,mul_sub,Finset.sum_sub_distrib]
    rw [eq]
    unfold l
    linarith [rec i,ho' i]
  have iter (n : ℕ) (i : V) : continuation P l n i=l i := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      change (∑ j, P i j * continuation P l n j) = l i
      simpa only [ih] using fix i
  let B := ∑ j, |l j|
  have bound (n : ℕ) (i : V) : |l i| ≤ B*continuation P (fun _ => 1) n i := by
    have h := continuation_abs P pos l n i
    rw [iter] at h
    apply h.trans
    have cap (j : V) : |l j| ≤ B*1 := by
      rw [mul_one]
      exact Finset.single_le_sum (fun j _ => abs_nonneg (l j)) (Finset.mem_univ j)
    simpa only [continuation_scale] using continuation_le P pos cap n i
  funext i
  have lim : Tendsto (fun n => B*continuation P (fun _ => 1) n i) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tail i).tendsto_atTop_zero.const_mul B
  have h := le_of_tendsto lim (Eventually.of_forall fun n => bound n i)
  have zero : l i=0 := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  exact sub_eq_zero.mp zero

theorem potential_survival_summable (P : Matrix V V ℝ) (pos : ∀ i j, 0 ≤ P i j)
    (g : V → ℝ) (large : ∀ i, 1 ≤ g i) {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1)
    (contract : ∀ i, applyKernel P g i ≤ q*g i) (i : V) :
    Summable (fun n => continuation P (fun _ => 1) n i) := by
  have upper (n : ℕ) (j : V) : continuation P g n j ≤ q^n*g j := by
    induction n generalizing j with
    | zero => simp [continuation]
    | succ n ih =>
      change applyKernel P (continuation P g n) j ≤ _
      refine (applyKernel_le P pos ih j).trans ?_
      have eq : applyKernel P (fun i => q^n*g i) j = q^n*applyKernel P g j := by
        simp only [applyKernel, Finset.mul_sum,mul_left_comm (P j _)]
      rw [eq,pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left (contract j) (pow_nonneg q0 _)
  have nonnegative (n : ℕ) : 0 ≤ continuation P (fun _ => 1) n i := by
    have eq (n : ℕ) (j : V) : continuation P (fun _ => 0) n j=0 := by
      induction n generalizing j with
      | zero => rfl
      | succ n ih => simp [continuation,applyKernel,ih]
    rw [← eq n i]
    exact continuation_le P pos (fun _ => zero_le_one) _ _
  exact Summable.of_nonneg_of_le nonnegative
    (fun n => (continuation_le P pos large n i).trans (upper n i))
    ((summable_geometric_of_lt_one q0 q1).mul_right _)

end FirstStepSystem

open FirstStepSystem

abbrev TransientSite {N : ℕ} (target : Site N) := {i : Site N // i≠target}

noncomputable def feedbackTransient {N : ℕ} (target : Site N) :
    Matrix (TransientSite target) (TransientSite target) ℝ := fun i j =>
  feedbackStep N target i.val j.val

theorem feedback_survival_summable {N : ℕ} (target : Site N) :
    ∀ i, Summable (fun n => continuation (feedbackTransient target) (fun _ => 1) n i) := by
  let P := feedbackTransient target
  have pos (i j : TransientSite target) : 0 ≤ P i j := feedbackStep_nonneg N target i.val j.val
  let g (i : TransientSite target) := Real.sqrt (displacement i.val.val target.val)
  have large (i : TransientSite target) : 1 ≤ g i := by
    rw [show g i = Real.sqrt (displacement i.val.val target.val) from rfl,
      distance_as_natAbs, ← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    have ne : ((i.val.val : ℤ)-target.val) ≠ 0 := fun e => i.property (Fin.ext (by omega))
    exact_mod_cast (Int.natAbs_pos.mpr ne)
  have contract (i : TransientSite target) : applyKernel P g i ≤ feedbackRho*g i := by
    have eq : applyKernel P g i =
        ∑ j, feedbackStep N target i.val j * Real.sqrt (displacement j.val target.val) := by
      classical
      unfold applyKernel
      first
      | rw [← Finset.sum_subtype (Finset.univ.erase target)]
        · rw [Finset.sum_erase_add _ _ (Finset.mem_univ target)]
          simp [displacement]
        · intro x; simp
      | exact?
    rw [eq]
    exact feedback_one_step N target i.val
  exact potential_survival_summable P pos g large (q := feedbackRho)
    (by unfold feedbackRho feedbackAlpha; norm_num)
    (by unfold feedbackRho feedbackAlpha; norm_num) contract

/-- Both supplemental feedback systems have a unique solution.
Transient coordinates represent exactly the  non-target rows. -/
theorem feedback_first_step_systems {N : ℕ} (target : Site N) :
    (∃! τ : TransientSite target → ℝ, (1-feedbackTransient target).mulVec τ =
      fun i => feedbackWait ((i.val.val : ℤ)-target.val).natAbs) ∧
    (∃! M : TransientSite target → ℝ, (1-feedbackTransient target).mulVec M = fun _ => 1) := by
  have pos (i j : TransientSite target) : 0≤feedbackTransient target i j :=
    feedbackStep_nonneg N target i.val j.val
  exact ⟨(transient_first_step _ pos (feedback_survival_summable target) _).2,
    (transient_first_step _ pos (feedback_survival_summable target) _).2⟩

end QuantumPath
