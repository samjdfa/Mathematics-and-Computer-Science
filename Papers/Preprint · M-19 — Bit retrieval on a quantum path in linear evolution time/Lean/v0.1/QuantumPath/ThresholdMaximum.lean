import QuantumPath.UnboundedExposure

namespace QuantumPath

noncomputable def thresholdCost (N s : ℕ) (a δ : ℝ) (r : ℕ) : ℝ :=
  if h : 0<N-r then
    2*(r : ℝ)/a*max 0 (beta s (N-r) (by positivity) (by exact_mod_cast h)-δ)
  else 0

noncomputable def maximumThresholdCost (N s : ℕ) (a δ : ℝ) (N2 : 2≤N) : ℝ :=
  (Finset.Icc 1 (N-1)).sup' (by refine ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩)
    (thresholdCost N s a δ)

namespace UnrestrictedRetrieval

open MeasureTheory
variable {N : ℕ} {Ω C Q H : Type} [MeasurableSpace Ω] [Fintype Q] [DecidableEq Q]
  [Nonempty Q] [Fintype H] [DecidableEq H] (P : UnrestrictedRetrieval N Ω C Q H)

theorem maximum_threshold_tradeoff (N2 : 2≤N) (s : ℕ) (dim : Fintype.card Q≤2^s)
    (a δ T : ℝ) (a0 : 0<a) (δ0 : 0≤δ) (T0 : 0≤T)
    (meas : P.ReadoutMeasurable) (error : P.WorstError δ) (time : P.WorstMean a T) :
    maximumThresholdCost N s a δ N2≤T := by
  apply Finset.sup'_le
  intro r hr
  have bound := Finset.mem_Icc.mp hr
  have mp : 0<N-r := by omega
  have inside : N-r<N := by omega
  have step := P.unrestricted_measurable_tradeoff (N-r) s mp inside dim a δ T a0 δ0 T0 meas error time
  have distance : (N : ℝ)-((N-r : ℕ) : ℝ)=r := by
    rw [Nat.cast_sub (show r≤N by omega)]
    ring
  rw [distance] at step
  simpa only [thresholdCost,dif_pos mp] using step

theorem exact_no_summary_tradeoff (N2 : 2≤N) (dim : Fintype.card Q≤1)
    (a δ T : ℝ) (a0 : 0<a) (δ0 : 0≤δ) (δhalf : δ≤1/2) (T0 : 0≤T)
    (meas : P.ReadoutMeasurable) (error : P.WorstError δ) (time : P.WorstMean a T) :
    (1-2*δ)*((N : ℝ)-1)/a≤T := by
  have oneN : 1<N := by omega
  have h := P.unrestricted_measurable_tradeoff 1 0 (by decide) oneN (by simpa using dim) a δ T
    a0 δ0 T0 meas error time
  have s0 : (0 : ℝ)≤0 := le_rfl
  have m1 : (0 : ℝ)<1 := zero_lt_one
  have b := beta_spec s0 m1
  have value : beta 0 1 s0 m1=1/2 := by
    apply binaryEntropy_strictMono.injectiveOn b.1 ⟨by norm_num,le_rfl⟩
    rw [b.2,binaryEntropy_half]
    norm_num
  simpa [value,max_eq_right (sub_nonneg.mpr δhalf),show
    2*((N : ℝ)-1)/a*(1/2-δ)=(1-2*δ)*((N : ℝ)-1)/a by ring] using h

end UnrestrictedRetrieval
end QuantumPath
