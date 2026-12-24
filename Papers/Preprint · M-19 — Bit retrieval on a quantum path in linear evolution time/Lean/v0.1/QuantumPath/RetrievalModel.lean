import QuantumPath.OptimalTimeOrder

namespace QuantumPath

open MeasureTheory Set
open scoped BigOperators

/-- A finite adaptive retrieval representation with input dependence
only through the stored summary and later physical reads. Public
side information is sampled from one common law for all inputs. -/
structure FiniteRetrieval (N : ℕ) (Ω Q H : Type) [MeasurableSpace Ω]
    [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype H] [DecidableEq H] where
  publicLaw : Measure Ω
  probability : IsProbabilityMeasure publicLaw
  workspace : Ω → WorkspacePreparation Q H
  summary : Ω → (ℕ → Bool) → SummaryDensity Q
  get : Ω → Site N → PathQuery N H

namespace FiniteRetrieval

variable {N : ℕ} {Ω Q H : Type} [MeasurableSpace Ω]
  [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype H] [DecidableEq H]
variable (P : FiniteRetrieval N Ω Q H)

noncomputable def inputState (w : Ω) (bits : ℕ → Bool) : Matrix H H ℂ :=
  (P.workspace w).embed (P.summary w bits).state

noncomputable def answerError (bits : ℕ → Bool) (i : Site N) (b : Bool) (w : Ω) : ℝ :=
  1-((((P.get w i).toQueryTree (Fin.last N)).execute bits).probability b (P.inputState w bits)).re

noncomputable def evolutionTime (a : ℝ) (bits : ℕ → Bool) (i : Site N) (w : Ω) : ℝ :=
  (P.get w i).expectedTime a bits (Fin.last N) (P.inputState w bits)

def WorstError (δ : ℝ) : Prop :=
  ∀ bits i, (∫ w, P.answerError bits i (bits i.val) w ∂P.publicLaw) ≤ δ

def WorstMean (a T : ℝ) : Prop :=
  ∀ bits i, (∫ w, P.evolutionTime a bits i w ∂P.publicLaw) ≤ T

def WorstCap (a T : ℝ) : Prop :=
  ∀ w i, (P.get w i).TimeCap a T

theorem inputState_positive (w : Ω) (bits : ℕ → Bool) :
    QueryTree.Positive (P.inputState w bits) :=
  originalState_positive P.workspace (fun w (_ : List Bool) => P.summary w bits) w []

theorem inputState_trace (w : Ω) (bits : ℕ → Bool) :
    (P.inputState w bits).trace=1 :=
  originalState_trace P.workspace (fun w (_ : List Bool) => P.summary w bits) w []

theorem worstCap_implies_mean (a T : ℝ) (cap : P.WorstCap a T)
    (integrable : ∀ bits i, Integrable (P.evolutionTime a bits i) P.publicLaw) :
    P.WorstMean a T := by
  letI := P.probability
  intro bits i
  have bound (w : Ω) : P.evolutionTime a bits i w≤T := by
    have h := PathQuery.timeCap_expected a bits (P.get w i) T (cap w i)
      (Fin.last N) (P.inputState w bits) (P.inputState_positive w bits)
    simpa only [evolutionTime,inputState_trace,Complex.one_re,mul_one] using h
  simpa using integral_mono (integrable bits i) (integrable_const T) bound

noncomputable def censoredPrefixError (m : ℕ) (i : Site N)
    (w : Ω) (b : Bool) (y : List Bool) : ℝ :=
  let decoder := ((P.get w i).toQueryTree (Fin.last N)).censored m (fun _ => false)
  let bits := prefixInput m (fun _ => false) y
  1-(decoder.probability b (P.inputState w bits)).re

/-- The finite information theorem on a physical retrieval
representation, using a fixed public suffix for the hard inputs. -/
theorem exact_finite_tradeoff (m s : ℕ) (mp : 0<m) (inside : m<N)
    (size : Fintype.card Q≤2^s) (δ a T : ℝ) (δ0 : 0≤δ) (a0 : 0<a) (T0 : 0≤T)
    (error : P.WorstError δ) (mean : P.WorstMean a T)
    (errMeas : ∀ bits i b, Integrable (P.answerError bits i b) P.publicLaw)
    (timeMeas : ∀ bits i, Integrable (P.evolutionTime a bits i) P.publicLaw)
    (censorMeas : ∀ j < m, Integrable (fun w =>
      twoBranchMean (P.censoredPrefixError m ⟨j+1,by omega⟩ w) m j []) P.publicLaw)
    (entropyMeas : ∀ j < m, Integrable (fun w => binaryEntropy
      (twoBranchMean (P.censoredPrefixError m ⟨j+1,by omega⟩ w) m j [])) P.publicLaw) :
    2*((N : ℝ)-m)/a*max 0 (beta s m (by positivity) (by exact_mod_cast mp)-δ)≤T := by
  letI := P.probability
  let protocol (w : Ω) (i : ℕ) := if hi : i≤N then P.get w ⟨i,by omega⟩ else .answer false
  let leaf (w : Ω) (y : List Bool) := P.summary w (prefixInput m (fun _ => false) y)
  have choice (w : Ω) (i : ℕ) (hi : i≤N) : protocol w i=P.get w ⟨i,by omega⟩ := by
    simp [protocol,hi]
  apply worst_input_protocol_time_tradeoff P.publicLaw P.workspace leaf N m s mp inside size
    protocol (fun _ _ => false) δ a T δ0 a0 T0
  · intro j hj y len
    have hi : j+1≤N := by omega
    simp only [choice _ _ hi]
    exact error (prefixInput m (fun _ => false) y) ⟨j+1,by omega⟩
  · intro j hj y len
    have hi : j+1≤N := by omega
    simp only [choice _ _ hi]
    exact mean (prefixInput m (fun _ => false) y) ⟨j+1,by omega⟩
  · intro j hj y b
    have hi : j+1≤N := by omega
    simpa only [choice _ _ hi] using errMeas (prefixInput m (fun _ => false) y) ⟨j+1,by omega⟩ b
  · intro j hj y
    have hi : j+1≤N := by omega
    simpa only [choice _ _ hi] using timeMeas (prefixInput m (fun _ => false) y) ⟨j+1,by omega⟩
  · intro j hj
    have hi : j+1≤N := by omega
    simpa only [choice _ _ hi,censoredPrefixError] using censorMeas j hj
  · intro j hj
    have hi : j+1≤N := by omega
    simpa only [choice _ _ hi,censoredPrefixError] using entropyMeas j hj

end FiniteRetrieval
end QuantumPath
