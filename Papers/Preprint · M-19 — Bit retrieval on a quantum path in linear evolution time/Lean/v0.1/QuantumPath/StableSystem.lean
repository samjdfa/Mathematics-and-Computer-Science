import QuantumPath.FixedPeriodSystem

namespace QuantumPath

open Filter
open scoped BigOperators Topology

namespace FirstStepSystem

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Summable survival makes the first-step operator order 
reflecting. Iterate the inequality and let the contribution from
the initial vector vanish. -/
theorem resolvent_nonnegative (P : Matrix V V ℝ) (pos : ∀ i j, 0≤P i j)
    (tail : ∀ i, Summable (fun n => continuation P (fun _ => 1) n i))
    (f : V → ℝ) (h : ∀ i, 0≤((1-P).mulVec f) i) (i : V) : 0≤f i := by
  have lower (j : V) : applyKernel P f j≤f j := by
    have eq := h j
    rw [Matrix.sub_mulVec,Matrix.one_mulVec] at eq
    exact sub_nonneg.mp eq
  have iter (n : ℕ) (j : V) : continuation P f n j≤f j := by
    induction n generalizing j with
    | zero => exact le_rfl
    | succ n ih => exact (applyKernel_le P pos ih j).trans (lower j)
  let M := ∑ j, |f j|
  have bound (n : ℕ) : |continuation P f n i|≤M*continuation P (fun _ => 1) n i := by
    apply (continuation_abs P pos f n i).trans
    have point (j : V) : |f j|≤M*1 := by
      rw [mul_one]
      exact Finset.single_le_sum (fun k _ => abs_nonneg (f k)) (Finset.mem_univ j)
    simpa only [continuation_scale] using continuation_le P pos point n i
  have boundBelow (n : ℕ) : -(M*continuation P (fun _ => 1) n i)≤f i :=
    ((neg_le.mpr (bound n)).trans (neg_abs_le _)).trans (iter n i)
  have lim : Tendsto (fun n => -(M*continuation P (fun _ => 1) n i)) atTop (𝓝 0) := by
    simpa only [mul_zero,neg_zero] using ((tail i).tendsto_atTop_zero.const_mul M).neg
  exact le_of_tendsto lim (Eventually.of_forall boundBelow)

/-- A certified uniform residual gives componentwise error at most
the residual times the true mean measurement count. -/
theorem first_step_residual (P : Matrix V V ℝ) (pos : ∀ i j, 0≤P i j)
    (tail : ∀ i, Summable (fun n => continuation P (fun _ => 1) n i))
    (cost u v μ : V → ℝ) (η : ℝ)
    (exactCost : (1-P).mulVec u=cost) (unitCost : (1-P).mulVec μ=fun _ => 1)
    (residual : ∀ i, |((1-P).mulVec v) i-cost i|≤η) (i : V) :
    |v i-u i|≤η*μ i := by
  let r (j : V) := ((1-P).mulVec v) j-cost j
  have linear (a b : ℝ) (j : V) :
      ((1-P).mulVec (fun k => a*μ k+b*(v k-u k))) j=a+b*r j := by
    have eq (f : V → ℝ) :
        ((1-P).mulVec f) j=∑ k, (1-P) j k*f k := rfl
    have hμ := congrFun unitCost j
    have hu := congrFun exactCost j
    rw [eq] at hμ hu
    calc
      _ = a*(∑ k, (1-P) j k*μ k)+
          b*((∑ k, (1-P) j k*v k)-(∑ k, (1-P) j k*u k)) := by
        simp only [eq,Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [hμ,hu,eq]; simp [r]
  have low := resolvent_nonnegative P pos tail (fun j => η*μ j+1*(v j-u j))
    (fun j => by rw [linear]; linarith [(abs_le.mp (residual j)).1]) i
  have high := resolvent_nonnegative P pos tail (fun j => η*μ j+(-1)*(v j-u j))
    (fun j => by rw [linear]; linarith [(abs_le.mp (residual j)).2]) i
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end FirstStepSystem

/-- The stable assembly uses transitions to every other site,
including the deleted target, for each diagonal coefficient. -/
noncomputable def stableTransientSystem {N : ℕ} (t : Site N) (z : Site N → ℝ) :
    Matrix (TransientSite t) (TransientSite t) ℝ :=
  fun i j =>
    if i=j then ∑ k ∈ Finset.univ.erase i.val, bornPosition N i.val k (z i.val)
    else -bornPosition N i.val j.val (z i.val)

theorem stableTransientSystem_eq {N : ℕ} (t : Site N) (z : Site N → ℝ) :
    stableTransientSystem t z =
      1-(fun i j : TransientSite t => bornPosition N i.val j.val (z i.val)) := by
  classical
  ext i j
  by_cases same : i=j
  · subst j
    have sum := Finset.sum_erase_add Finset.univ
      (fun k => bornPosition N i.val k (z i.val)) (Finset.mem_univ i.val)
    rw [bornPosition_total] at sum
    simp only [stableTransientSystem,if_pos rfl,Matrix.sub_apply,Matrix.one_apply_eq]
    linarith
  · simp [stableTransientSystem,same,Matrix.one_apply_ne same]

end QuantumPath
