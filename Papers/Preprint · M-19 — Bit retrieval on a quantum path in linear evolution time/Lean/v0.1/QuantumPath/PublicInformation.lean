import QuantumPath.ConditionalSummaryBound

namespace QuantumPath

open MeasureTheory Filter Set
open scoped BigOperators Topology

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Binary entropy Jensen for an arbitrary public-randomness law,
including the degenerate conditional errors at zero and one. -/
theorem binaryEntropy_integral_jensen (e : Ω → ℝ) (he : Integrable e μ)
    (hent : Integrable (fun ω => binaryEntropy (e ω)) μ)
    (domain : ∀ᵐ ω ∂μ, e ω ∈ Icc 0 1) :
    (∫ ω, binaryEntropy (e ω) ∂μ) ≤ binaryEntropy (∫ ω, e ω ∂μ) := by
  let p := ∫ ω, e ω ∂μ
  have p0 : 0 ≤ p := integral_nonneg_of_ae (domain.mono fun _ h => h.1)
  have p1 : p ≤ 1 := by
    have h := integral_mono_ae he (integrable_const (1 : ℝ)) (domain.mono fun _ h => h.2)
    simpa [p] using h
  by_cases zero : p = 0
  · have aeZero : e =ᵐ[μ] fun _ => 0 := by
      first | exact (integral_eq_zero_iff_of_nonneg_ae (domain.mono fun _ h => h.1) he).mp zero
            | exact?
    rw [integral_congr_ae (aeZero.mono (fun _ h => congrArg binaryEntropy h))]
    change _ ≤ binaryEntropy p
    simp [zero,binaryEntropy_zero]
  · by_cases one : p = 1
    · have zeroInt : ∫ ω, 1-e ω ∂μ = 0 := by
        rw [integral_sub (integrable_const _) he]
        simp [← p, one]
      have aeZero : (fun ω => 1-e ω) =ᵐ[μ] fun _ => 0 := by
        first
        | exact (integral_eq_zero_iff_of_nonneg_ae (domain.mono fun _ h => sub_nonneg.mpr h.2)
            ((integrable_const _).sub he)).mp zeroInt
        | exact?
      have aeOne : (fun ω => binaryEntropy (e ω)) =ᵐ[μ] fun _ => binaryEntropy 1 :=
        aeZero.mono (fun ω h => by rw [show e ω = 1 by linarith])
      rw [integral_congr_ae aeOne]
      change _ ≤ binaryEntropy p
      simp [one]
    · have interior : p ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne p0 (Ne.symm zero), lt_of_le_of_ne p1 one⟩
      let s := (Real.log (1-p)-Real.log p)/Real.log 2
      have major : ∀ᵐ ω ∂μ, binaryEntropy (e ω) ≤ binaryEntropy p + s*(e ω-p) :=
        domain.mono fun _ h => binaryEntropy_tangent h interior
      have integrable : Integrable (fun ω => binaryEntropy p+s*(e ω-p)) μ :=
        (integrable_const _).add ((he.sub (integrable_const _)).const_mul _)
      have h := integral_mono_ae hent integrable major
      rw [integral_add (integrable_const _) ((he.sub (integrable_const _)).const_mul _),
        integral_const_mul, integral_sub he (integrable_const _)] at h
      simpa [← p] using h

variable {H : Type} [Fintype H] [DecidableEq H] [Nonempty H]

/-- The protected-prefix bound averaged over public side information
with an arbitrary probability law. The assumptions on integrability
refer only to bounded scalar errors, not to posteriors of quantum
states conditioned on nonexposure. -/
theorem public_summary_bound (leaf : Ω → List Bool → SummaryDensity H)
    (D : Ω → ℕ → Decoder H) (m s : ℕ) (history : List Bool)
    (dimension : Fintype.card H ≤ 2^s)
    (errorIntegrable : ∀ j < m, Integrable (fun ω =>
      fairMean (summaryQueryError (leaf ω) (D ω) m j) j history) μ)
    (entropyIntegrable : ∀ j < m, Integrable (fun ω =>
      binaryEntropy (fairMean (summaryQueryError (leaf ω) (D ω) m j) j history)) μ)
    {ε : ℝ} (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1/2)
    (error : ∀ j < m, (∫ ω, fairMean (summaryQueryError (leaf ω) (D ω) m j) j history ∂μ) ≤ ε) :
    (m : ℝ)*(1-binaryEntropy ε) ≤ s := by
  let e (j : ℕ) (ω : Ω) := fairMean (summaryQueryError (leaf ω) (D ω) m j) j history
  have bounds (j : ℕ) (ω : Ω) : e j ω ∈ Icc 0 1 :=
    fairMean_domain _ (fun y => fairDecodingError_range _ _ _) j history
  have perLevel (j : ℕ) (hj : j < m) :
      (1-binaryEntropy ε) ≤ ∫ ω, (1-binaryEntropy (e j ω)) ∂μ := by
    have lo : 0 ≤ ∫ ω, e j ω ∂μ := integral_nonneg fun ω => (bounds j ω).1
    have hi := error j hj
    have mono := binaryEntropy_strictMono.monotoneOn ⟨lo,hi.trans ε1⟩ ⟨ε0,ε1⟩ hi
    have Jensen := binaryEntropy_integral_jensen μ (e j) (errorIntegrable j hj)
      (entropyIntegrable j hj) (ae_of_all _ (bounds j))
    rw [integral_sub (integrable_const _) (entropyIntegrable j hj), integral_const]
    simp only [measure_univ, ENNReal.toReal_one, one_smul]
    linarith
  have norm (j : ℕ) (hj : j ∈ Finset.range m) : Integrable
      (fun ω => 1-binaryEntropy (e j ω)) μ :=
    (integrable_const _).sub (entropyIntegrable j (Finset.mem_range.mp hj))
  calc
    _ = ∑ _j ∈ Finset.range m, (1-binaryEntropy ε) := by simp
    _ ≤ ∑ j ∈ Finset.range m, ∫ ω, (1-binaryEntropy (e j ω)) ∂μ :=
      Finset.sum_le_sum fun j hj => perLevel j (Finset.mem_range.mp hj)
    _ = ∫ ω, ∑ j ∈ Finset.range m, (1-binaryEntropy (e j ω)) ∂μ := by
      first | exact (integral_finset_sum _ norm).symm | exact?
    _ ≤ ∫ _ : Ω, (s : ℝ) ∂μ := by
      apply integral_mono (integrable_finset_sum _ norm) (integrable_const _)
      intro ω
      exact individual_query_costs (leaf ω) (D ω) m s history dimension
    _ = _ := by simp

end QuantumPath
