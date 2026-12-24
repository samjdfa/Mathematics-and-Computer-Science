import QuantumPath.SummaryDensity

namespace QuantumPath

open scoped BigOperators

variable {H : Type} [Fintype H] [DecidableEq H] [Nonempty H]

def Decoder.flip (D : Decoder H) : Decoder H :=
  match D with
  | .answer b => .answer (!b)
  | .censor => .censor
  | .instrument n K h branch => .instrument n K h (fun i => (branch i).flip)

theorem Decoder.flip_probability (D : Decoder H) (b : Bool) (ρ : Matrix H H ℂ) :
    D.flip.probability b ρ = D.probability (!b) ρ := by
  induction D generalizing ρ with
  | answer a => cases a <;> cases b <;> simp [Decoder.probability, Decoder.flip]
  | censor => rfl
  | instrument n K h branch ih => simp [Decoder.probability, Decoder.flip, ih]

noncomputable def fairDecodingError (A B : SummaryDensity H) (D : Decoder H) : ℝ :=
  ((D.probability true A.state).re+(D.probability false B.state).re)/2

theorem fairDecodingError_range (A B : SummaryDensity H) (D : Decoder H) :
    fairDecodingError A B D ∈ Set.Icc 0 1 := by
  have p₀ := decoder_probability_nonnegative D A.state A.positive
  have p₁ := decoder_probability_nonnegative D B.state B.positive
  have t₀ := decoder_probability_total D A.state
  have t₁ := decoder_probability_total D B.state
  rw [Fintype.sum_bool, A.trace_one, Complex.one_re] at t₀
  rw [Fintype.sum_bool, B.trace_one, Complex.one_re] at t₁
  exact ⟨by unfold fairDecodingError; linarith [p₀ true, p₁ false],
    by unfold fairDecodingError; linarith [p₀ false,p₁ true]⟩

theorem fairDecodingError_flip (A B : SummaryDensity H) (D : Decoder H) :
    fairDecodingError A B D.flip = 1-fairDecodingError A B D := by
  have t₀ := decoder_probability_total D A.state
  have t₁ := decoder_probability_total D B.state
  rw [Fintype.sum_bool, A.trace_one, Complex.one_re] at t₀
  rw [Fintype.sum_bool, B.trace_one, Complex.one_re] at t₁
  simp only [fairDecodingError, Decoder.flip_probability, Bool.not_true, Bool.not_false]
  linarith

theorem fair_summary_information (A B : SummaryDensity H) (D : Decoder H) :
    1-binaryEntropy (fairDecodingError A B D) ≤
      (A.fairMix B).entropy - (A.entropy+B.entropy)/2 := by
  by_cases enough : fairDecodingError A B D ≤ 1/2
  · exact A.binary_information_small_error B D _ enough le_rfl
  · have opposite : fairDecodingError A B D.flip ≤ 1/2 := by
      rw [fairDecodingError_flip]
      linarith
    simpa only [fairDecodingError_flip, binaryEntropy_symmetry] using
      A.binary_information_small_error B D.flip _ opposite le_rfl

/-- Splitting the remaining fair suffix of an encoded tree averages
the decoder's branch probability exactly. -/
theorem decoder_fair_average (leaf : List Bool → SummaryDensity H)
    (D : Decoder H) (bit : Bool) (n : ℕ) (history : List Bool) :
    (D.probability bit (averageState SummaryDensity.fairMix leaf n history).state).re =
      fairMean (fun y => (D.probability bit (leaf y).state).re) n history := by
  induction n generalizing history with
  | zero => rfl
  | succ n ih =>
    rw [averageState, SummaryDensity.decoder_probability_mix, ih, ih]
    rfl

noncomputable def summaryQueryError (leaf : List Bool → SummaryDensity H)
    (D : ℕ → Decoder H) (m j : ℕ) (history : List Bool) : ℝ :=
  fairDecodingError
    (averageState SummaryDensity.fairMix leaf (m-(j+1)) (false::history))
    (averageState SummaryDensity.fairMix leaf (m-(j+1)) (true::history)) (D j)

/-- The exact memory/exposure inequality for finite censored decoders
on a uniformly random protected prefix. The hypothesis on each error
is unconditional over the earlier prefix and the encoded suffix. -/
theorem summary_memory_exposure (leaf : List Bool → SummaryDensity H) (D : ℕ → Decoder H)
    (m s : ℕ) (history : List Bool) (dimension : Fintype.card H ≤ 2^s) (δ η : ℝ)
    (δ0 : 0 ≤ δ) (η0 : 0 ≤ η) (small : δ+η/2 ≤ 1/2)
    (errors : ∀ j < m, fairMean (summaryQueryError leaf D m j) j history ≤ δ+η/2) :
    (m : ℝ)*(1-binaryEntropy (δ+η/2)) ≤ s := by
  apply protected_prefix_entropy SummaryDensity.fairMix SummaryDensity.entropy leaf m history
    (summaryQueryError leaf D m) (fun _ _ => fairDecodingError_range _ _ _) _ (by positivity)
    small errors _ s SummaryDensity.entropy_nonnegative
    ((averageState SummaryDensity.fairMix leaf m history).entropy_memory s dimension)
  intro j _ prefix
  exact fair_summary_information _ _ (D j)

theorem summary_threshold_lower (leaf : List Bool → SummaryDensity H) (D : ℕ → Decoder H)
    (m s : ℕ) (m0 : 0 < m) (history : List Bool) (dimension : Fintype.card H ≤ 2^s)
    (δ a r T : ℝ) (δ0 : 0 ≤ δ) (a0 : 0 < a) (r0 : 0 < r) (t0 : 0 ≤ T)
    (errors : ∀ j < m, fairMean (summaryQueryError leaf D m j) j history ≤ δ+(a*T/r)/2) :
    let mp : (0 : ℝ) < m := by exact_mod_cast m0
    (2*r/a)*max 0 (beta s m (by positivity) mp-δ) ≤ T := by
  dsimp only
  apply threshold_tradeoff a0 r0 (by exact_mod_cast m0) (by positivity) δ0 t0
  intro small
  exact summary_memory_exposure leaf D m s history dimension δ (a*T/r) δ0 (by positivity)
    small.le errors

end QuantumPath
