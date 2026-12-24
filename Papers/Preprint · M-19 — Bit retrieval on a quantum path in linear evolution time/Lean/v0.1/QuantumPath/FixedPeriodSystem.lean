import QuantumPath.FirstStepSystem

namespace QuantumPath

open scoped BigOperators
open FirstStepSystem

namespace FirstStepSystem

/-- A uniform strict survival bound for a block yields a Lyapunov
function by adding the first L survival functions. -/
theorem block_survival_summable {V : Type} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (pos : ∀ i j, 0 ≤ P i j)
    (rows : ∀ i, applyKernel P (fun _ => 1) i ≤ 1) (L : ℕ) (Lp : 0 < L)
    (ε : ℝ) (ep : 0 < ε) (e1 : ε ≤ 1)
    (contract : ∀ i, continuation P (fun _ => 1) L i ≤ 1-ε) (i : V) :
    Summable fun n => continuation P (fun _ => 1) n i := by
  let S := continuation P (fun _ => 1)
  have nonneg (n : ℕ) (i : V) : 0 ≤ S n i := by
    induction n generalizing i with
    | zero => exact zero_le_one
    | succ n ih => exact Finset.sum_nonneg (fun j _ => mul_nonneg (pos _ _) (ih _))
  have upper (n : ℕ) (i : V) : S n i ≤ 1 := by
    induction n generalizing i with
    | zero => exact le_rfl
    | succ n ih =>
      exact (applyKernel_le P pos ih i).trans (rows i)
  let g (i : V) := ∑ j ∈ Finset.range L, S j i
  have low (i : V) : 1 ≤ g i := by
    have h := Finset.single_le_sum (f := fun j => S j i) (fun j _ => nonneg j i) (Finset.mem_range.mpr Lp)
    exact h
  have cap (i : V) : g i ≤ L :=
    (Finset.sum_le_sum (fun j _ => upper j i)).trans_eq (by simp)
  have identity (i : V) : applyKernel P g i = g i-1+S L i := by
    have rearranged : applyKernel P g i = ∑ j ∈ Finset.range L, S (j+1) i := by
      simp only [applyKernel,g,S,continuation,Finset.mul_sum]
      rw [Finset.sum_comm]
    have h₁ : (∑ j ∈ Finset.range (L+1), S j i) = g i+S L i := Finset.sum_range_succ _ _
    have h₂ : (∑ j ∈ Finset.range (L+1), S j i) = (∑ j ∈ Finset.range L, S (j+1) i)+1 := by
      rw [Finset.sum_range_succ']
      rfl
    linarith
  have Lr : (0 : ℝ) < L := by exact_mod_cast Lp
  let q := 1-ε/(L : ℝ)
  have q0 : 0 ≤ q := sub_nonneg.mpr ((div_le_one Lr).mpr
    (e1.trans (by exact_mod_cast Lp)))
  have q1 : q < 1 := sub_lt_self _ (div_pos ep Lr)
  have step (i : V) : applyKernel P g i ≤ q*g i := by
    have h := mul_le_mul_of_nonneg_left (cap i) (div_nonneg ep.le Lr.le)
    rw [div_mul_cancel₀ _ (ne_of_gt Lr)] at h
    rw [identity]
    have hL := contract i
    change S L i ≤ 1-ε at hL
    unfold q
    nlinarith
  exact potential_survival_summable P pos g low q0 q1 step i

end FirstStepSystem

private def distN {N : ℕ} (i t : Site N) : ℕ := ((i.val : ℤ)-t.val).natAbs

private theorem distN_le {N : ℕ} (i t : Site N) : distN i t ≤ N := by
  have hi := i.isLt
  have ht := t.isLt
  unfold distN
  omega

private theorem step_toward {N : ℕ} (i t : Site N) (ne : i ≠ t) :
    ∃ j : Site N, separation i j=1 ∧ distN j t+1=distN i t := by
  by_cases less : i.val < t.val
  · let j : Site N := ⟨i.val+1, by have ht := t.isLt; omega⟩
    exact ⟨j,separation_eq_one.mpr (Or.inr rfl),by unfold distN j; omega⟩
  · have greater : t.val < i.val := by
      have hne : i.val ≠ t.val := fun h => ne (Fin.ext h)
      omega
    let j : Site N := ⟨i.val-1, by have hi := i.isLt; omega⟩
    refine ⟨j,separation_eq_one.mpr (Or.inl (by unfold j; omega)),?_⟩
    unfold distN j
    omega

noncomputable def fixedPeriodTransient {N : ℕ} (target : Site N) :
    Matrix (TransientSite target) (TransientSite target) ℝ := fun i j =>
  bornPosition N i.val j.val 1

private noncomputable def fixedAlive {N : ℕ} (t : Site N) : ℕ → Site N → ℝ
  | 0, i => if i=t then 0 else 1
  | n+1, i => if i=t then 0 else ∑ j, bornPosition N i j 1 * fixedAlive t n j

private theorem fixedAlive_at_target {N : ℕ} (t : Site N) (n : ℕ) :
    fixedAlive t n t = 0 := by cases n <;> simp [fixedAlive]

private theorem fixedAlive_unit {N : ℕ} (t : Site N) (n : ℕ) (i : Site N) :
    0 ≤ fixedAlive t n i ∧ fixedAlive t n i ≤ 1 := by
  induction n generalizing i with
  | zero => simp [fixedAlive]; split <;> norm_num
  | succ n ih =>
    by_cases eq : i=t
    · simp [fixedAlive,eq]
    · rw [fixedAlive,if_neg eq]
      constructor
      · exact Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (ih j).1
      · rw [← bornPosition_total N i 1]
        exact Finset.sum_le_sum (fun j _ => (mul_le_mul_of_nonneg_left (ih j).2
          (sq_nonneg _)).trans_eq (mul_one _))

private theorem fixedAlive_anti {N : ℕ} (t i : Site N) :
    Antitone (fun n => fixedAlive t n i) := by
  have step (n : ℕ) (i : Site N) : fixedAlive t (n+1) i ≤ fixedAlive t n i := by
    induction n generalizing i with
    | zero =>
      by_cases at : i=t
      · simp [at,fixedAlive_at_target]
      · exact (fixedAlive_unit t 1 i).2.trans_eq (by simp [fixedAlive,at])
    | succ n ih =>
      by_cases at : i=t
      · simp [at,fixedAlive_at_target]
      · simp only [fixedAlive,if_neg at]
        exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (sq_nonneg _)
  exact antitone_nat_of_succ_le fun n => step n i

private theorem fixedAlive_loss {N : ℕ} (t : Site N) (n : ℕ) (i : Site N)
    (hi : i ≠ t) (j : Site N) :
    bornPosition N i j 1 * (1-fixedAlive t n j) ≤ 1-fixedAlive t (n+1) i := by
  have eq : (∑ k, bornPosition N i k 1 * (1-fixedAlive t n k)) =
      1-fixedAlive t (n+1) i := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,bornPosition_total,fixedAlive,if_neg hi]
  rw [← eq]
  exact Finset.single_le_sum (fun k _ => mul_nonneg (sq_nonneg _)
    (sub_nonneg.mpr (fixedAlive_unit t n k).2)) (Finset.mem_univ j)

theorem fixed_period_block_bound {N : ℕ} (t i : Site N) :
    fixedAlive t N i ≤ 1-((5/18 : ℝ)^2)^N := by
  let q := (5/18 : ℝ)^2
  have qpos : 0 < q := by norm_num [q]
  have q1 : q ≤ 1 := by norm_num [q]
  have loss (r : ℕ) (i : Site N) (h : distN i t=r) :
      q^r ≤ 1-fixedAlive t r i := by
    induction r generalizing i with
    | zero =>
      have eq : i=t := Fin.ext (by unfold distN at h; omega)
      simp [eq,fixedAlive_at_target]
    | succ r ih =>
      have ne : i≠t := fun e => by subst i; simp [distN] at h
      obtain ⟨j,adj,he⟩ := step_toward i t ne
      have hit := ih j (by omega)
      have lb : q ≤ bornPosition N i j 1 := by
        unfold q bornPosition
        have h := fixed_period_neighbor_amplitude N j i (by simpa [separation_comm] using adj)
        exact pow_le_pow_left₀ (by norm_num) h 2
      calc
        q^(r+1) = q*q^r := by rw [pow_succ']; rfl
        _ ≤ bornPosition N i j 1*(1-fixedAlive t r j) :=
          mul_le_mul lb hit (pow_nonneg qpos.le _) (sq_nonneg _)
        _ ≤ _ := fixedAlive_loss t r i ne j
  have bound := distN_le i t
  have monotone := fixedAlive_anti t i bound
  have hp := pow_le_pow_right_of_le_one qpos.le q1 bound
  linarith [loss (distN i t) i rfl]

private theorem fixed_continuation {N : ℕ} (t : Site N) (n : ℕ) (i : TransientSite t) :
    continuation (fixedPeriodTransient t) (fun _ => 1) n i=fixedAlive t n i.val := by
  induction n generalizing i with
  | zero => simp [continuation,fixedAlive,i.property]
  | succ n ih =>
    simp only [continuation,applyKernel,ih,fixedPeriodTransient,fixedAlive,if_neg i.property]
    have eq : (∑ j : Site N, bornPosition N i.val j 1*fixedAlive t n j) =
        ∑ j ∈ Finset.univ.erase t, bornPosition N i.val j 1*fixedAlive t n j := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t),fixedAlive_at_target,mul_zero,add_zero]
    rw [eq]
    first
    | exact Finset.sum_subtype (Finset.univ.erase t) (fun x => by simp) _
    | exact (Finset.sum_subtype (Finset.univ.erase t) (fun x => by simp) _).symm
    | exact?

theorem fixed_period_survival_summable {N : ℕ} (t : Site N) :
    ∀ i, Summable (fun n => continuation (fixedPeriodTransient t) (fun _ => 1) n i) := by
  let P := fixedPeriodTransient t
  have pos (i j : TransientSite t) : 0 ≤ P i j := sq_nonneg _
  intro i
  have Np : 0 < N := by
    by_contra! h
    have hN : N=0 := by omega
    exact i.property (Fin.ext (by have := i.val.isLt; have := t.isLt; omega))
  have row (j : TransientSite t) : applyKernel P (fun _ => 1) j ≤ 1 := by
    simpa only [continuation,fixed_continuation] using (fixedAlive_unit t 1 j.val).2
  let e := ((5/18 : ℝ)^2)^N
  refine block_survival_summable P pos row N Np e (by unfold e; positivity) ?_ ?_ i
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · intro j
    rw [fixed_continuation]
    exact fixed_period_block_bound t j.val

/-- The fixed-period supplemental systems have a unique solution and
the two cost vectors coincide, since the dimensionless wait is one. -/
theorem fixed_period_first_step_system {N : ℕ} (t : Site N) :
    ∃! u : TransientSite t → ℝ, (1-fixedPeriodTransient t).mulVec u = fun _ => 1 := by
  exact (transient_first_step _ (fun _ _ => sq_nonneg _) (fixed_period_survival_summable t) _).2

end QuantumPath
