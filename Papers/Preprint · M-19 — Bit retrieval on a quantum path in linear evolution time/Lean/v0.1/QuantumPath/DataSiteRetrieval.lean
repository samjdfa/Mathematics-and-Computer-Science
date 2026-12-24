import QuantumPath.UnboundedMemoryExposure

namespace QuantumPath

open Filter MeasureTheory Set
open scoped Topology

namespace UnrestrictedRetrieval

variable {N : ℕ} {Ω C Q H : Type} [MeasurableSpace Ω] [Fintype Q] [DecidableEq Q]
  [Nonempty Q] [Fintype H] [DecidableEq H] (P : UnrestrictedRetrieval N Ω C Q H)

theorem maximum_threshold_data_tradeoff (N2 : 2≤N) (s : ℕ) (dim : Fintype.card Q≤2^s)
    (a δ T : ℝ) (a0 : 0<a) (δ0 : 0≤δ) (T0 : 0≤T)
    (meas : P.ReadoutMeasurable) (error : P.DataWorstError δ) (time : P.DataWorstMean a T)
    (prefixIntegrable : ∀ n bits i, Integrable (P.prefixTime n a bits i) P.law) :
    maximumThresholdCost N s a δ N2≤T := by
  apply Finset.sup'_le
  intro r hr
  have bound := Finset.mem_Icc.mp hr
  have mp : 0<N-r := by omega
  have inside : N-r<N := by omega
  have step := P.unrestricted_tradeoff_data (N-r) s mp inside dim a δ T a0 δ0 T0 error time
    (fun bits i b => P.mean_integrable_probability (meas.eventual bits i b) (P.eventualError_unit bits i b))
    (fun n bits i b => P.mean_integrable_probability (meas.returned n bits i b) (P.returnedError_unit n bits i b))
    prefixIntegrable
    (fun n bits i b => P.mean_integrable_probability (meas.answered n bits i b) (P.cutoffAnswerError_unit n bits i b))
    (fun n j hj => by
      simpa using (P.censored_fairMean_integrable (N-r) n ⟨j+1,by omega⟩ meas).1)
    (fun n j hj => by
      simpa using (P.censored_fairMean_integrable (N-r) n ⟨j+1,by omega⟩ meas).2)
  have distance : (N : ℝ)-((N-r : ℕ) : ℝ)=r := by
    rw [Nat.cast_sub (show r≤N by omega)]
    ring
  rw [distance] at step
  simpa only [thresholdCost,dif_pos mp] using step

end UnrestrictedRetrieval

/-- The sharp asymptotic coefficient (1-2\delta) applies to any
sequence of admissible worst means, including error zero. -/
theorem unrestricted_worst_means_asymptotic (a δ : ℝ) (a0 : 0<a) (δ0 : 0≤δ) (δhalf : δ≤1/2)
    (s : ℕ → ℕ) (sublinear : Tendsto (fun N => (s N : ℝ)/N) atTop (𝓝 0))
    (T : ℕ → ℝ) (admissible : ∀ᶠ N in atTop, T N∈achievableMeans N (s N) a δ) :
    ∀ ε>0, ∀ᶠ N in atTop, (1-2*δ-ε)*(N : ℝ)/a≤T N := by
  apply asymptotic_time_lower a δ a0 δhalf s sublinear T
  filter_upwards [protected_length_eventually_valid s sublinear,admissible] with N ⟨mp,inside⟩ h
  exact ⟨by exact_mod_cast mp,achievableMeans_lower N (s N) _ mp inside a δ a0 δ0 _ h⟩

private def initialRead : PathQuery 1 Unit := .read PathQuery.answer

noncomputable def oneEdgeReadCandidate : UnrestrictedCandidate 1 where
  Ω := Unit
  C := PathQuery 1 Unit
  Q := Unit
  H := Unit
  measΩ := ⊤
  cq := inferInstance
  eq := inferInstance
  iq := inferInstance
  ch := inferInstance
  eh := inferInstance
  protocol := {
    law := Measure.dirac ()
    probability := inferInstance
    workspace := fun _ => ⟨1,by simp⟩
    summary := fun _ _ => PathQuery.unitSummary
    instruction := fun _ _ => PathQuery.instruction
    initial := fun _ _ => initialRead }

theorem oneEdge_zero_time_exact (a : ℝ) (a0 : 0<a) :
    Fintype.card oneEdgeReadCandidate.Q=1 ∧
    oneEdgeReadCandidate.protocol.DataWorstError 0 ∧
    oneEdgeReadCandidate.protocol.DataWorstCap a 0 := by
  refine ⟨rfl,?_ ,?_⟩
  · intro bits i hi
    let P := oneEdgeReadCandidate.protocol
    have index : i=Fin.last 1 := Fin.ext (by have bound := i.isLt; simp; omega)
    subst i
    have point (w : Unit) : P.eventualError bits (Fin.last 1) (bits (Fin.last 1).val) w=0 := by
      change 1-QueryInstruction.eventualSuccess PathQuery.instruction bits (bits (Fin.last 1).val)
        initialRead (Fin.last 1) (P.state w bits)=0
      rw [PathQuery.finite_eventual_success _ _ _ _ _ (P.state_positive w bits)]
      simp [initialRead,PathQuery.toQueryTree,QueryTree.execute,Decoder.probability,P.state_trace]
    change (∫ w, P.eventualError bits (Fin.last 1) (bits (Fin.last 1).val) w ∂P.law)≤0
    simp [point]
  · intro n w i hi
    apply PathQuery.finite_truncate_cap initialRead n a 0 a0
    exact fun _ => le_rfl

end QuantumPath
