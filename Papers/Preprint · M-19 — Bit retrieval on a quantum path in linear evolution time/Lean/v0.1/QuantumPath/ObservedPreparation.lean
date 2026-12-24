import QuantumPath.ProtocolTruncation

namespace QuantumPath

open Filter
open scoped BigOperators Topology

variable {H : Type} [Fintype H] [DecidableEq H] {N : ℕ}

namespace PathQuery

/-- Probability mass of observing a specified set of sites, with
each branch counted once at its first observed hit. -/
noncomputable def hit (marked : Site N → Bool) (bits : ℕ → Bool) :
    PathQuery N H → Site N → Matrix H H ℂ → ℝ
  | .answer _, x, ρ => if marked x then ρ.trace.re else 0
  | .read t,x,ρ => if marked x then ρ.trace.re else hit marked bits (t (bits x.val)) x ρ
  | .wait z _ t,x,ρ => if marked x then ρ.trace.re else
      ∑ j, hit marked bits (t j) j
        (positionOperation x j z*ρ*(positionOperation x j z).conjTranspose)
  | .operation _ K _ t,x,ρ => if marked x then ρ.trace.re else
      ∑ j, hit marked bits (t j) x (K j*ρ*(K j).conjTranspose)

theorem hit_unit (marked : Site N → Bool) (bits : ℕ → Bool)
    (T : PathQuery N H) (x : Site N) (ρ : Matrix H H ℂ) (pos : QueryTree.Positive ρ) :
    0 ≤ T.hit marked bits x ρ ∧ T.hit marked bits x ρ ≤ ρ.trace.re := by
  induction T generalizing x ρ with
  | answer b =>
    unfold hit
    split
    · exact ⟨QueryTree.trace_nonnegative pos,le_rfl⟩
    · exact ⟨le_rfl,QueryTree.trace_nonnegative pos⟩
  | read next ih =>
    unfold hit
    split
    · exact ⟨QueryTree.trace_nonnegative pos,le_rfl⟩
    · exact ih _ _ _ pos
  | wait z hz next ih =>
    unfold hit
    split
    · exact ⟨QueryTree.trace_nonnegative pos,le_rfl⟩
    · refine ⟨Finset.sum_nonneg (fun j _ => (ih j j _ (QueryTree.positive_branch pos _)).1),?_⟩
      rw [← trace_operation_total _ (positionOperation_closed x z) ρ]
      exact Finset.sum_le_sum fun j _ => (ih j j _ (QueryTree.positive_branch pos _)).2
  | operation k K normal next ih =>
    unfold hit
    split
    · exact ⟨QueryTree.trace_nonnegative pos,le_rfl⟩
    · refine ⟨Finset.sum_nonneg (fun j _ => (ih j x _ (QueryTree.positive_branch pos _)).1),?_⟩
      rw [← trace_operation_total K normal ρ]
      exact Finset.sum_le_sum fun j _ => (ih j x _ (QueryTree.positive_branch pos _)).2

theorem hit_mono (marked marked' : Site N → Bool) (imp : ∀ x, marked x=true → marked' x=true)
    (bits : ℕ → Bool) (T : PathQuery N H) (x : Site N) (ρ : Matrix H H ℂ)
    (pos : QueryTree.Positive ρ) :
    T.hit marked bits x ρ ≤ T.hit marked' bits x ρ := by
  by_cases h : marked' x=true
  · have b := (hit_unit marked bits T x ρ pos).2
    cases T <;> simpa only [hit,if_pos h] using b
  · have h₀ : ¬ marked x=true := fun ht => h (imp x ht)
    induction T generalizing x ρ with
    | answer b => simp [hit,h,h₀]
    | read next ih =>
      simp only [hit,if_neg h,if_neg h₀]
      exact ih _ _ _ pos h h₀
    | wait z hz next ih =>
      simp only [hit,if_neg h,if_neg h₀]
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : marked' j=true
      · have b := (hit_unit marked bits (next j) j _ (QueryTree.positive_branch pos _)).2
        cases next j <;> simpa only [hit,if_pos hj] using b
      · exact ih j j _ (QueryTree.positive_branch pos _) hj (fun e => hj (imp _ e))
    | operation k K normal next ih =>
      simp only [hit,if_neg h,if_neg h₀]
      exact Finset.sum_le_sum fun j _ => ih j x _ (QueryTree.positive_branch pos _) h h₀

theorem hit_exposure (origin : Site N) (r : ℝ) (bits : ℕ → Bool)
    (T : PathQuery N H) (x : Site N) (ρ : Matrix H H ℂ) :
    T.hit (fun j => decide (r ≤ displacement j.val origin.val)) bits x ρ =
      T.exposure origin r bits x ρ := by
  induction T generalizing x ρ with
  | answer => simp [hit,exposure]
  | read next ih => simp [hit,exposure,ih]
  | wait z hz next ih => simp [hit,exposure,ih]
  | operation k K normal next ih => simp [hit,exposure,ih]

/-- State preparation with an observed hit has a lower bound even
when the adaptive controller uses an arbitrary quantum workspace. -/
theorem observed_preparation_lower (origin target : Site N) (ne : target≠origin)
    (T : PathQuery N H) (bits : ℕ → Bool) (a : ℝ) (a0 : 0 < a)
    (ρ : Matrix H H ℂ) (pos : QueryTree.Positive ρ) :
    T.hit (fun j => decide (j=target)) bits origin ρ *
      displacement target.val origin.val/a ≤ T.expectedTime a bits origin ρ := by
  let r := displacement target.val origin.val
  have rp : 0 < r := by
    apply abs_pos.mpr
    exact sub_ne_zero.mpr (by exact_mod_cast (fun h : target.val=origin.val => ne (Fin.ext h)))
  have h := hit_mono (fun j => decide (j=target)) (fun j => decide (r ≤ displacement j.val origin.val))
    (fun j hj => by have eq : j=target := by simpa using hj; simp [eq,r])
    bits T origin ρ pos
  rw [hit_exposure] at h
  have b := h.trans (actual_protocol_exposure origin rp a0 bits T ρ pos)
  apply (div_le_iff₀ a0).mpr
  have b' := (le_div_iff₀ rp).mp b
  linarith

end PathQuery

namespace QueryInstruction

variable {C : Type} (instr : C → QueryInstruction C H N)

noncomputable def eventualHit (marked : Site N → Bool) (bits : ℕ → Bool)
    (control : C) (origin : Site N) (ρ : Matrix H H ℂ) : ℝ :=
  ⨆ n, (instr.truncate false n control).hit marked bits origin ρ

theorem cutoff_hit_mono (marked : Site N → Bool) (bits : ℕ → Bool)
    (control : C) (origin : Site N) (ρ : Matrix H H ℂ) (pos : QueryTree.Positive ρ) :
    Monotone (fun n => (instr.truncate false n control).hit marked bits origin ρ) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing control origin ρ with
  | zero =>
    by_cases hit : marked origin=true
    · cases eq : instr control <;> simp [truncate,eq,PathQuery.hit,hit]
    · simpa only [truncate,PathQuery.hit,if_neg hit] using
        (PathQuery.hit_unit marked bits (instr.truncate false 1 control) origin ρ pos).1
  | succ n ih =>
    by_cases hit : marked origin=true
    · cases eq : instr control <;> simp [truncate,eq,PathQuery.hit,hit]
    · cases eq : instr control with
      | answer => simp [truncate,eq]
      | read next => simpa only [truncate,eq,PathQuery.hit,if_neg hit] using ih _ _ _ pos
      | wait z hz next =>
        simp only [truncate,eq,PathQuery.hit,if_neg hit]
        exact Finset.sum_le_sum fun j _ => ih _ _ _ (QueryTree.positive_branch pos _)
      | operation k K normal next =>
        simp only [truncate,eq,PathQuery.hit,if_neg hit]
        exact Finset.sum_le_sum fun j _ => ih _ _ _ (QueryTree.positive_branch pos _)

/-- The same transport bound for unbounded stopping. The hypotheses
refer to the actual hit event and to the supremum of the finite
expected evolution times. -/
theorem unbounded_observed_preparation (target origin : Site N) (ne : target≠origin)
    (bits : ℕ → Bool) (a : ℝ) (a0 : 0 < a) (control : C) (ρ : Matrix H H ℂ)
    (pos : QueryTree.Positive ρ) (p T : ℝ)
    (hit : p ≤ instr.eventualHit (fun j => decide (j=target)) bits control origin ρ)
    (time : ∀ n, (instr.truncate false n control).expectedTime a bits origin ρ≤T) :
    p*displacement target.val origin.val/a≤T := by
  let r := displacement target.val origin.val
  let h (n : ℕ) := (instr.truncate false n control).hit (fun j => decide (j=target)) bits origin ρ
  have bdd : BddAbove (Set.range h) := ⟨ρ.trace.re,by
    rintro _ ⟨n,rfl⟩
    exact (PathQuery.hit_unit _ _ _ _ _ pos).2⟩
  have lim : Tendsto h atTop (𝓝 (instr.eventualHit (fun j => decide (j=target)) bits control origin ρ)) :=
    tendsto_atTop_ciSup (cutoff_hit_mono instr _ bits control origin ρ pos) bdd
  have bound (n : ℕ) : h n*r/a≤T :=
    (PathQuery.observed_preparation_lower origin target ne (instr.truncate false n control)
      bits a a0 ρ pos).trans (time n)
  have hT := le_of_tendsto ((lim.mul_const r).div_const a) (Eventually.of_forall bound)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hit (abs_nonneg _)) a0.le).trans hT

end QueryInstruction
end QuantumPath
