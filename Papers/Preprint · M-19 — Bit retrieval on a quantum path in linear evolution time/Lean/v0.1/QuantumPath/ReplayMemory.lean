import QuantumPath.AdaptiveExposure

namespace QuantumPath

open MeasureTheory
open scoped BigOperators

variable {H : Type} [Fintype H] [DecidableEq H] [Nonempty H]

theorem fairMean_add (f g : List Bool → ℝ) (n : ℕ) (h : List Bool) :
    fairMean (fun y => f y+g y) n h = fairMean f n h+fairMean g n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [fairMean, ih]; ring

theorem fairMean_scale (a : ℝ) (f : List Bool → ℝ) (n : ℕ) (h : List Bool) :
    fairMean (fun y => a*f y) n h = a*fairMean f n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [fairMean, ih]; ring

/-- Bounds restricted to the actual completions suffice for averaging
over a fair suffix. -/
theorem fairMean_completion_mono (f g : List Bool → ℝ) (n : ℕ) (prefix : List Bool)
    (le : ∀ tail : List Bool, tail.length=n → f (tail++prefix) ≤ g (tail++prefix)) :
    fairMean f n prefix ≤ fairMean g n prefix := by
  induction n generalizing prefix with
  | zero => simpa [fairMean] using le [] rfl
  | succ n ih =>
    simp only [fairMean]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply add_le_add
    · apply ih
      intro tail len
      simpa [List.append_assoc] using le (tail++[false]) (by simp [len])
    · apply ih
      intro tail len
      simpa [List.append_assoc] using le (tail++[true]) (by simp [len])

noncomputable def twoBranchMean (err : Bool → List Bool → ℝ)
    (m j : ℕ) (history : List Bool) : ℝ :=
  fairMean (fun prefix =>
    (fairMean (err false) (m-(j+1)) (false::prefix) +
      fairMean (err true) (m-(j+1)) (true::prefix))/2) j history

theorem twoBranchMean_mono (f g : Bool → List Bool → ℝ) (m j : ℕ) (history : List Bool)
    (le : ∀ bit y, f bit y ≤ g bit y) :
    twoBranchMean f m j history ≤ twoBranchMean g m j history := by
  apply fairMean_mono
  intro prefix
  exact div_le_div_of_nonneg_right
    (add_le_add (fairMean_mono _ _ (le false) _ _) (fairMean_mono _ _ (le true) _ _)) (by norm_num)

theorem twoBranchMean_add_half (f g : Bool → List Bool → ℝ) (m j : ℕ) (history : List Bool) :
    twoBranchMean (fun b y => f b y+g b y/2) m j history =
      twoBranchMean f m j history + twoBranchMean g m j history/2 := by
  unfold twoBranchMean
  have eq (prefix : List Bool) :
      (fairMean (fun y => f false y+g false y/2) (m-(j+1)) (false::prefix) +
        fairMean (fun y => f true y+g true y/2) (m-(j+1)) (true::prefix))/2 =
        ((fairMean (f false) (m-(j+1)) (false::prefix) +
          fairMean (f true) (m-(j+1)) (true::prefix))/2) +
          ((fairMean (g false) (m-(j+1)) (false::prefix) +
            fairMean (g true) (m-(j+1)) (true::prefix))/2)/2 := by
    simp only [div_eq_mul_inv, mul_comm _ ((2 : ℝ)⁻¹), fairMean_add, fairMean_scale]
    ring
  simp only [eq, div_eq_mul_inv, mul_comm _ ((2 : ℝ)⁻¹), fairMean_add, fairMean_scale]

theorem fair_error_average (leaf : List Bool → SummaryDensity H) (D : ℕ → Decoder H)
    (m j : ℕ) (history : List Bool) :
    fairMean (summaryQueryError leaf D m j) j history =
      twoBranchMean (fun b y => 1-((D j).probability b (leaf y).state).re) m j history := by
  unfold twoBranchMean
  congr 1
  funext prefix
  unfold summaryQueryError fairDecodingError
  rw [decoder_fair_average, decoder_fair_average, fairMean_one_sub, fairMean_one_sub]
  have sum0 (k : ℕ) (h : List Bool) :
      fairMean (fun y => ((D j).probability true (leaf y).state).re) k h +
        fairMean (fun y => ((D j).probability false (leaf y).state).re) k h = 1 := by
    have t := decoder_probability_total (D j) (averageState SummaryDensity.fairMix leaf k h).state
    rw [Fintype.sum_bool] at t
    simpa only [decoder_fair_average, (averageState SummaryDensity.fairMix leaf k h).trace_one,
      Complex.one_re, add_comm] using t
  linarith only [sum0 (m-(j+1)) (false::prefix),sum0 (m-(j+1)) (true::prefix)]

section Public

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- End-to-end finite censored-query bound. The measured quantum
decoder is the fixed suffix replay, and the premises average the
actual retrieval errors and exposures over the fair inputs and the
unconditional public law. -/
theorem finite_replay_memory_exposure
    (leaf : Ω → List Bool → SummaryDensity H) (protocol : Ω → ℕ → QueryTree H)
    (m s start : ℕ) (history : List Bool) (dimension : Fintype.card H ≤ 2^s)
    (suffix : Ω → ℕ → Bool) (bits : Ω → List Bool → ℕ → Bool)
    (outside : m < start)
    (local : ∀ w j, (protocol w j).Local start)
    (sameSuffix : ∀ w y i, m < i → bits w y i = suffix w i)
    (δ η : ℝ) (δ0 : 0 ≤ δ) (η0 : 0 ≤ η) (small : δ+η/2 ≤ 1/2)
    (error : ∀ j < m, (∫ w,
      twoBranchMean (fun b y => 1-(((protocol w j).execute (bits w y)).probability b (leaf w y).state).re)
        m j history ∂μ) ≤ δ)
    (exposed : ∀ j < m, (∫ w,
      twoBranchMean (fun b y => (((protocol w j).massUntil m (bits w y) b (leaf w y).state).2).re)
        m j history ∂μ) ≤ η)
    (actualInt : ∀ j < m, Integrable (fun w =>
      twoBranchMean (fun b y => 1-(((protocol w j).execute (bits w y)).probability b (leaf w y).state).re)
        m j history) μ)
    (exposureInt : ∀ j < m, Integrable (fun w =>
      twoBranchMean (fun b y => (((protocol w j).massUntil m (bits w y) b (leaf w y).state).2).re)
        m j history) μ)
    (censoredInt : ∀ j < m, Integrable (fun w =>
      fairMean (summaryQueryError (leaf w) (fun i => (protocol w i).censored m (suffix w)) m j) j history) μ)
    (censoredEntropyInt : ∀ j < m, Integrable (fun w =>
      binaryEntropy (fairMean (summaryQueryError (leaf w)
        (fun i => (protocol w i).censored m (suffix w)) m j) j history)) μ) :
    (m : ℝ)*(1-binaryEntropy (δ+η/2)) ≤ s := by
  apply public_summary_bound μ leaf (fun w j => (protocol w j).censored m (suffix w)) m s history
    dimension censoredInt censoredEntropyInt (by positivity) small
  intro j hj
  let act (w : Ω) (b : Bool) (y : List Bool) :=
    1-(((protocol w j).execute (bits w y)).probability b (leaf w y).state).re
  let exp (w : Ω) (b : Bool) (y : List Bool) :=
    (((protocol w j).massUntil m (bits w y) b (leaf w y).state).2).re
  have le (w : Ω) :
      fairMean (summaryQueryError (leaf w) (fun i => (protocol w i).censored m (suffix w)) m j) j history ≤
        twoBranchMean (act w) m j history+twoBranchMean (exp w) m j history/2 := by
    rw [fair_error_average, ← twoBranchMean_add_half]
    apply twoBranchMean_mono
    intro b y
    exact (protocol w j).censored_replay_error m (bits w y) (suffix w) (sameSuffix w y) b
      start outside (local w j) (leaf w y).state (leaf w y).positive
  have avg := integral_mono (censoredInt j hj) ((actualInt j hj).add ((exposureInt j hj).div_const 2)) le
  rw [integral_add (actualInt j hj) ((exposureInt j hj).div_const 2), integral_div] at avg
  exact avg.trans (add_le_add (error j hj) (div_le_div_of_nonneg_right (exposed j hj) (by norm_num)))

end Public
end QuantumPath
