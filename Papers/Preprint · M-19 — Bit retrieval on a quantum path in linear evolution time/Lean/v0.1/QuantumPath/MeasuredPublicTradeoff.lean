import QuantumPath.UnrestrictedOptimum

namespace QuantumPath

open Filter MeasureTheory Set
open scoped Topology

variable {N : ℕ} {Ω C Q H : Type} [MeasurableSpace Ω] [Fintype Q] [DecidableEq Q]
  [Nonempty Q] [Fintype H] [DecidableEq H]

private theorem unit_decoder_error (D : Decoder H) (ρ : Matrix H H ℂ)
    (positive : QueryTree.Positive ρ) (trace : ρ.trace=1) (b : Bool) :
    1-(D.probability b ρ).re∈Icc (0 : ℝ) 1 := by
  have lo := decoder_probability_nonnegative D ρ positive b
  have other := decoder_probability_nonnegative D ρ positive (!b)
  have sum := decoder_probability_total D ρ
  rw [Fintype.sum_bool,trace,Complex.one_re] at sum
  constructor
  · cases b <;> simp at other ⊢ <;> linarith
  · linarith

namespace UnrestrictedRetrieval

variable (P : UnrestrictedRetrieval N Ω C Q H)

theorem cutoffAnswerError_unit (n : ℕ) (bits : ℕ → Bool) (i : Site N) (b : Bool) (w : Ω) :
    P.cutoffAnswerError n bits i b w∈Icc (0 : ℝ) 1 :=
  unit_decoder_error _ _ (P.state_positive w bits) (P.state_trace w bits) b

theorem cutoffCensoredError_unit (m n : ℕ) (i : Site N) (w : Ω) (b : Bool) (y : List Bool) :
    P.cutoffCensoredError m n i w b y∈Icc (0 : ℝ) 1 :=
  unit_decoder_error _ _ (P.state_positive w _) (P.state_trace w _) b

theorem returnedError_unit (n : ℕ) (bits : ℕ → Bool) (i : Site N) (b : Bool) (w : Ω) :
    P.returnedError n bits i b w∈Icc (0 : ℝ) 1 := by
  have lo := QueryInstruction.returned_nonneg (P.instruction w i) bits b n (P.initial w i)
    (Fin.last N) (P.state w bits) (P.state_positive w bits)
  have hi := QueryInstruction.returned_le_trace (P.instruction w i) bits b n (P.initial w i)
    (Fin.last N) (P.state w bits) (P.state_positive w bits)
  rw [P.state_trace w bits,Complex.one_re] at hi
  unfold returnedError
  exact ⟨by linarith,by linarith⟩

theorem eventualError_unit (bits : ℕ → Bool) (i : Site N) (b : Bool) (w : Ω) :
    P.eventualError bits i b w∈Icc (0 : ℝ) 1 := by
  have arrow := QueryInstruction.returned_tendsto (P.instruction w i) bits b (P.initial w i)
    (Fin.last N) (P.state w bits) (P.state_positive w bits)
  have h : Tendsto (fun n => P.returnedError n bits i b w) atTop
      (𝓝 (P.eventualError bits i b w)) := tendsto_const_nhds.sub arrow
  exact ⟨ge_of_tendsto h (Eventually.of_forall fun n => (P.returnedError_unit n bits i b w).1),
    le_of_tendsto h (Eventually.of_forall fun n => (P.returnedError_unit n bits i b w).2)⟩

theorem mean_integrable_probability (P : UnrestrictedRetrieval N Ω C Q H) {f : Ω → ℝ}
    (meas : AEStronglyMeasurable f P.law) (unit : ∀ w, f w∈Icc (0 : ℝ) 1) :
    Integrable f P.law := by
  letI := P.probability
  exact (integrable_const (1 : ℝ)).mono' meas (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (unit w).1]
    exact (unit w).2)

private theorem binaryEntropy_unit' {p : ℝ} (unit : p∈Icc (0 : ℝ) 1) :
    binaryEntropy p∈Icc (0 : ℝ) 1 := by
  have lower (u : ℝ) (u0 : 0≤u) (uh : u≤1/2) :
      binaryEntropy u∈Icc (0 : ℝ) 1 := by
    have low := binaryEntropy_strictMono.monotoneOn
      (show (0 : ℝ)∈Icc 0 (1/2) from ⟨le_rfl,by norm_num⟩) ⟨u0,uh⟩ u0
    have high := binaryEntropy_strictMono.monotoneOn ⟨u0,uh⟩
      (show (1/2 : ℝ)∈Icc 0 (1/2) from ⟨by norm_num,le_rfl⟩) uh
    simpa only [binaryEntropy_zero,binaryEntropy_half] using And.intro low high
  by_cases small : p≤1/2
  · exact lower p unit.1 small
  · rw [← binaryEntropy_symmetry]
    exact lower (1-p) (by linarith [unit.2]) (by linarith)

private theorem twoBranch_interval (f : Bool → List Bool → ℝ) (unit : ∀ b y, f b y∈Icc (0 : ℝ) 1)
    (m j : ℕ) (history : List Bool) : twoBranchMean f m j history∈Icc (0 : ℝ) 1 := by
  apply fairMean_domain
  intro prefix
  have h := fairMean_domain (f false) (unit false) (m-(j+1)) (false::prefix)
  have k := fairMean_domain (f true) (unit true) (m-(j+1)) (true::prefix)
  exact ⟨by linarith [h.1,k.1],by linarith [h.2,k.2]⟩

/-- Scalar measurability conditions on the public-coin implementation.
All probability and entropy integrability obligations are consequences
of normalization. Finite worst mean dominates the finite prefix costs. -/
structure ReadoutMeasurable : Prop where
  eventual : ∀ bits i b, AEStronglyMeasurable (P.eventualError bits i b) P.law
  returned : ∀ n bits i b, AEStronglyMeasurable (P.returnedError n bits i b) P.law
  time : ∀ n a bits i, AEStronglyMeasurable (P.prefixTime n a bits i) P.law
  answered : ∀ n bits i b, AEStronglyMeasurable (P.cutoffAnswerError n bits i b) P.law
  censored : ∀ m n i b y, AEStronglyMeasurable (fun w => P.cutoffCensoredError m n i w b y) P.law

theorem prefixTime_integrable_of_mean (a T : ℝ) (a0 : 0<a) (worst : P.WorstMean a T)
    (n : ℕ) (bits : ℕ → Bool) (i : Site N) (meas : AEStronglyMeasurable (P.prefixTime n a bits i) P.law) :
    Integrable (P.prefixTime n a bits i) P.law := by
  obtain ⟨total,bounded,_⟩ := worst bits i
  apply total.mono' meas
  refine bounded.mono fun w h => ?_
  have nonneg : 0≤P.prefixTime n a bits i w := by
    have step := QueryInstruction.truncate_time_mono (P.instruction w i) false a a0 bits
      (P.initial w i) (Fin.last N) (P.state w bits) (P.state_positive w bits)
      (Nat.zero_le n)
    simpa [prefixTime,prefix,QueryInstruction.truncate,PathQuery.expectedTime] using step
  rw [Real.norm_eq_abs,abs_of_nonneg nonneg]
  exact le_ciSup h n

theorem censored_fairMean_integrable (m n : ℕ) (i : Site N) (meas : P.ReadoutMeasurable) :
    let e (w : Ω) := twoBranchMean (P.cutoffCensoredError m n i w) m (i.val-1) []
    Integrable e P.law ∧ Integrable (fun w => binaryEntropy (e w)) P.law := by
  intro e
  have each (b : Bool) (y : List Bool) : Integrable (fun w => P.cutoffCensoredError m n i w b y) P.law :=
    mean_integrable_probability P (meas.censored m n i b y)
      (fun w => P.cutoffCensoredError_unit m n i w b y)
  have int := (twoBranchMean_integral P.law (fun w b y => P.cutoffCensoredError m n i w b y)
    each m (i.val-1) []).1
  have entMeas : AEStronglyMeasurable (fun w => binaryEntropy (e w)) P.law :=
    continuous_binaryEntropy.comp_aestronglyMeasurable int.aestronglyMeasurable
  exact ⟨int,mean_integrable_probability P entMeas
    (fun w => binaryEntropy_unit' (twoBranch_interval _ (P.cutoffCensoredError_unit m n i w) _ _ _))⟩

/-- The finite-size information lower bound with arbitrary measurable public
randomness. No separate moment conditions on the error variables or their
entropies occur in the hypothesis. -/
theorem unrestricted_measurable_tradeoff (m s : ℕ) (mp : 0<m) (inside : m<N)
    (dim : Fintype.card Q≤2^s) (a δ T : ℝ) (a0 : 0<a) (δ0 : 0≤δ) (T0 : 0≤T)
    (meas : P.ReadoutMeasurable) (error : P.WorstError δ) (time : P.WorstMean a T) :
    2*((N : ℝ)-m)/a*max 0 (beta s m (by positivity) (by exact_mod_cast mp)-δ)≤T := by
  refine P.unrestricted_tradeoff m s mp inside dim a δ T a0 δ0 T0 error time ?_ ?_ ?_ ?_ ?_ ?_
  · intro bits i b
    exact mean_integrable_probability P (meas.eventual bits i b) (P.eventualError_unit bits i b)
  · intro n bits i b
    exact mean_integrable_probability P (meas.returned n bits i b) (P.returnedError_unit n bits i b)
  · intro n bits i
    exact P.prefixTime_integrable_of_mean a T a0 time n bits i (meas.time n a bits i)
  · intro n bits i b
    exact mean_integrable_probability P (meas.answered n bits i b) (P.cutoffAnswerError_unit n bits i b)
  · intro n j hj
    simpa using (P.censored_fairMean_integrable m n ⟨j+1,by omega⟩ meas).1
  · intro n j hj
    simpa using (P.censored_fairMean_integrable m n ⟨j+1,by omega⟩ meas).2

end UnrestrictedRetrieval
end QuantumPath
