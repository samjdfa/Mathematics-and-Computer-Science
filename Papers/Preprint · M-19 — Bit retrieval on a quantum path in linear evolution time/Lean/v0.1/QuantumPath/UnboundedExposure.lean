import QuantumPath.MeasuredPublicTradeoff

namespace QuantumPath

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace PathQuery

variable {N : ℕ} {H : Type} [Fintype H] [DecidableEq H]

theorem exposure_bounds (origin : Site N) (r : ℝ) (bits : ℕ → Bool) (T : PathQuery N H)
    (x : Site N) (ρ : Matrix H H ℂ) (positive : QueryTree.Positive ρ) :
    T.exposure origin r bits x ρ∈Icc (0 : ℝ) ρ.trace.re := by
  induction T generalizing x ρ with
  | answer b =>
    by_cases hit : r≤displacement x.val origin.val <;>
      simp [exposure,hit,QueryTree.trace_nonnegative positive]
  | read next ih =>
    by_cases hit : r≤displacement x.val origin.val
    · simp [exposure,hit,QueryTree.trace_nonnegative positive]
    · simpa only [exposure,if_neg hit] using ih (bits x.val) x ρ positive
  | operation n K closed next ih =>
    by_cases hit : r≤displacement x.val origin.val
    · simp [exposure,hit,QueryTree.trace_nonnegative positive]
    · simp only [exposure,if_neg hit,mem_Icc]
      refine ⟨Finset.sum_nonneg fun i _ => (ih i x _ (QueryTree.positive_branch positive _)).1,?_⟩
      exact (Finset.sum_le_sum fun i _ => (ih i x _ (QueryTree.positive_branch positive _)).2).trans_eq
        (trace_operation_total K closed ρ)
  | wait z hz next ih =>
    by_cases hit : r≤displacement x.val origin.val
    · simp [exposure,hit,QueryTree.trace_nonnegative positive]
    · simp only [exposure,if_neg hit,mem_Icc]
      refine ⟨Finset.sum_nonneg fun i _ => (ih i i _ (QueryTree.positive_branch positive _)).1,?_⟩
      exact (Finset.sum_le_sum fun i _ => (ih i i _ (QueryTree.positive_branch positive _)).2).trans_eq
        (trace_operation_total (positionOperation x · z) (positionOperation_closed x z) ρ)

end PathQuery

namespace QueryInstruction

variable {N : ℕ} {C H : Type} [Fintype H] [DecidableEq H]
  (instr : C → QueryInstruction C H N)

theorem exposure_truncate_mono (fallback : Bool) (origin : Site N) (r : ℝ) (bits : ℕ → Bool)
    (c : C) (x : Site N) (ρ : Matrix H H ℂ) (positive : QueryTree.Positive ρ) :
    Monotone (fun n => (truncate instr fallback n c).exposure origin r bits x ρ) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing c x ρ with
  | zero =>
    by_cases hit : r≤displacement x.val origin.val
    · cases q : instr c <;> simp [truncate,q,PathQuery.exposure,hit]
    · simpa [truncate,PathQuery.exposure,hit] using
        ((truncate instr fallback 1 c).exposure_bounds origin r bits x ρ positive).1
  | succ n ih =>
    by_cases hit : r≤displacement x.val origin.val
    · cases q : instr c <;> simp [truncate,q,PathQuery.exposure,hit]
    · cases q : instr c with
      | answer b => simp [truncate,q]
      | read next =>
        simpa [truncate,q,PathQuery.exposure,hit] using ih (next (bits x.val)) x ρ positive
      | wait z hz next =>
        simp only [truncate,q,PathQuery.exposure,if_neg hit]
        exact Finset.sum_le_sum fun j _ => ih (next j) j _ (QueryTree.positive_branch positive _)
      | operation k K hk next =>
        simp only [truncate,q,PathQuery.exposure,if_neg hit]
        exact Finset.sum_le_sum fun j _ => ih (next j) x _ (QueryTree.positive_branch positive _)

noncomputable def eventualExposure (origin : Site N) (r : ℝ) (bits : ℕ → Bool)
    (c : C) (ρ : Matrix H H ℂ) : ℝ :=
  ⨆ n, (truncate instr false n c).exposure origin r bits origin ρ

theorem exposure_truncate_tendsto (origin : Site N) (r : ℝ) (bits : ℕ → Bool)
    (c : C) (ρ : Matrix H H ℂ) (positive : QueryTree.Positive ρ) :
    Tendsto (fun n => (truncate instr false n c).exposure origin r bits origin ρ)
      atTop (𝓝 (eventualExposure instr origin r bits c ρ)) := by
  apply tendsto_atTop_ciSup (exposure_truncate_mono instr false origin r bits c origin ρ positive)
  refine ⟨ρ.trace.re,?_⟩
  rintro _ ⟨n,rfl⟩
  exact ((truncate instr false n c).exposure_bounds origin r bits origin ρ positive).2

end QueryInstruction

namespace UnrestrictedRetrieval

variable {N : ℕ} {Ω C Q H : Type} [MeasurableSpace Ω] [Fintype Q] [DecidableEq Q]
  [Nonempty Q] [Fintype H] [DecidableEq H] (P : UnrestrictedRetrieval N Ω C Q H)

noncomputable def prefixExposure (n : ℕ) (r : ℝ) (bits : ℕ → Bool) (i : Site N) (w : Ω) : ℝ :=
  (P.prefix n w i).exposure (Fin.last N) r bits (Fin.last N) (P.state w bits)

noncomputable def eventualExposure (r : ℝ) (bits : ℕ → Bool) (i : Site N) (w : Ω) : ℝ :=
  QueryInstruction.eventualExposure (P.instruction w i) (Fin.last N) r bits (P.initial w i) (P.state w bits)

theorem prefixExposure_unit (n : ℕ) (r : ℝ) (bits : ℕ → Bool) (i : Site N) (w : Ω) :
    P.prefixExposure n r bits i w∈Icc (0 : ℝ) 1 := by
  have h := (P.prefix n w i).exposure_bounds (Fin.last N) r bits (Fin.last N) _
    (P.state_positive w bits)
  simpa only [prefixExposure,P.state_trace,Complex.one_re] using h

theorem eventualExposure_integral (r : ℝ) (bits : ℕ → Bool) (i : Site N)
    (meas : ∀ n, AEStronglyMeasurable (P.prefixExposure n r bits i) P.law) :
    Tendsto (fun n => ∫ w, P.prefixExposure n r bits i w ∂P.law) atTop
      (𝓝 (∫ w, P.eventualExposure r bits i w ∂P.law)) := by
  letI := P.probability
  have dominated (n : ℕ) : ∀ᵐ w ∂P.law, ‖P.prefixExposure n r bits i w‖≤(1 : ℝ) :=
    ae_of_all _ fun w => by
      obtain ⟨lo,hi⟩ := P.prefixExposure_unit n r bits i w
      simpa only [Real.norm_eq_abs,abs_of_nonneg lo] using hi
  have point (w : Ω) :
      Tendsto (fun n => P.prefixExposure n r bits i w) atTop (𝓝 (P.eventualExposure r bits i w)) :=
    QueryInstruction.exposure_truncate_tendsto _ _ _ _ _ _ (P.state_positive w bits)
  exact tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ)) meas
    (integrable_const _) dominated (ae_of_all _ point)

/-- Lemma 7's adaptive exposure inequality on a fixed input and query
for an unbounded physical controller, with an arbitrary public law. -/
theorem unbounded_adaptive_exposure (r a : ℝ) (rp : 0<r) (ap : 0<a)
    (bits : ℕ → Bool) (i : Site N)
    (exposureMeas : ∀ n, AEStronglyMeasurable (P.prefixExposure n r bits i) P.law)
    (mean : Integrable (P.meanTime a bits i) P.law)
    (bounded : ∀ᵐ w ∂P.law, BddAbove (range fun n => P.prefixTime n a bits i w)) :
    (∫ w, P.eventualExposure r bits i w ∂P.law)≤
      min 1 (a*(∫ w, P.meanTime a bits i w ∂P.law)/r) := by
  letI := P.probability
  have expInt (n : ℕ) : Integrable (P.prefixExposure n r bits i) P.law := by
    apply (integrable_const (1 : ℝ)).mono' (exposureMeas n)
    exact ae_of_all _ fun w => by
      obtain ⟨lo,hi⟩ := P.prefixExposure_unit n r bits i w
      simpa only [Real.norm_eq_abs,abs_of_nonneg lo] using hi
  have point (n : ℕ) : ∀ᵐ w ∂P.law,
      P.prefixExposure n r bits i w≤(a/r)*P.meanTime a bits i w := by
    refine bounded.mono fun w hb => ?_
    have h := (P.prefix n w i).actual_protocol_exposure (Fin.last N) rp ap bits _
      (P.state_positive w bits)
    exact h.trans (mul_le_mul_of_nonneg_left (le_ciSup hb n) (div_nonneg ap.le rp.le))
  have lim := P.eventualExposure_integral r bits i exposureMeas
  apply le_min
  · exact le_of_tendsto lim (Eventually.of_forall fun n => by
      simpa using integral_mono (expInt n) (integrable_const (1 : ℝ))
        (fun w => (P.prefixExposure_unit n r bits i w).2))
  · apply le_of_tendsto lim
    refine Eventually.of_forall fun n => ?_
    have h := integral_mono_ae (expInt n) (mean.const_mul (a/r)) (point n)
    rw [integral_const_mul] at h
    exact h.trans_eq (by ring)

end UnrestrictedRetrieval
end QuantumPath
