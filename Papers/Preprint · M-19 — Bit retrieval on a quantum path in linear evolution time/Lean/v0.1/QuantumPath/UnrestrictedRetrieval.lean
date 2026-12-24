import QuantumPath.FiniteAsUnbounded

namespace QuantumPath

open MeasureTheory Filter

structure UnrestrictedRetrieval (N : ℕ) (Ω C Q H : Type) [MeasurableSpace Ω]
    [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype H] [DecidableEq H] where
  law : Measure Ω
  probability : IsProbabilityMeasure law
  workspace : Ω → WorkspacePreparation Q H
  summary : Ω → (ℕ → Bool) → SummaryDensity Q
  instruction : Ω → Site N → C → QueryInstruction C H N
  initial : Ω → Site N → C

namespace UnrestrictedRetrieval

variable {N : ℕ} {Ω C Q H : Type} [MeasurableSpace Ω] [Fintype Q] [DecidableEq Q] [Nonempty Q]
  [Fintype H] [DecidableEq H] (P : UnrestrictedRetrieval N Ω C Q H)

noncomputable def state (w : Ω) (bits : ℕ → Bool) : Matrix H H ℂ :=
  (P.workspace w).embed (P.summary w bits).state

noncomputable def prefix (n : ℕ) (w : Ω) (i : Site N) : PathQuery N H :=
  QueryInstruction.truncate (P.instruction w i) false n (P.initial w i)

noncomputable def returnedError (n : ℕ) (bits : ℕ → Bool) (i : Site N) (b : Bool) (w : Ω) : ℝ :=
  1-QueryInstruction.returnedSuccess (P.instruction w i) bits b n (P.initial w i)
    (Fin.last N) (P.state w bits)

noncomputable def eventualError (bits : ℕ → Bool) (i : Site N) (b : Bool) (w : Ω) : ℝ :=
  1-QueryInstruction.eventualSuccess (P.instruction w i) bits b (P.initial w i)
    (Fin.last N) (P.state w bits)

noncomputable def prefixTime (n : ℕ) (a : ℝ) (bits : ℕ → Bool) (i : Site N) (w : Ω) : ℝ :=
  (P.prefix n w i).expectedTime a bits (Fin.last N) (P.state w bits)

noncomputable def meanTime (a : ℝ) (bits : ℕ → Bool) (i : Site N) (w : Ω) : ℝ :=
  QueryInstruction.meanEvolution (P.instruction w i) a bits (P.initial w i)
    (Fin.last N) (P.state w bits)

def WorstError (δ : ℝ) : Prop :=
  ∀ bits i, (∫ w, P.eventualError bits i (bits i.val) w ∂P.law)≤δ

def WorstMean (a T : ℝ) : Prop :=
  ∀ bits i, Integrable (P.meanTime a bits i) P.law ∧
    (∀ᵐ w ∂P.law, BddAbove (Set.range fun n => P.prefixTime n a bits i w)) ∧
    (∫ w, P.meanTime a bits i w ∂P.law)≤T

def WorstCap (a T : ℝ) : Prop :=
  ∀ n w i, (P.prefix n w i).TimeCap a T

/-- Site zero is available to the motion but carries no requested data bit. -/
def DataWorstError (δ : ℝ) : Prop :=
  ∀ bits (i : Site N), 0<i.val → (∫ w, P.eventualError bits i (bits i.val) w ∂P.law)≤δ

def DataWorstMean (a T : ℝ) : Prop :=
  ∀ bits (i : Site N), 0<i.val → Integrable (P.meanTime a bits i) P.law ∧
    (∀ᵐ w ∂P.law, BddAbove (Set.range fun n => P.prefixTime n a bits i w)) ∧
    (∫ w, P.meanTime a bits i w ∂P.law)≤T

def DataWorstCap (a T : ℝ) : Prop :=
  ∀ n w (i : Site N), 0<i.val → (P.prefix n w i).TimeCap a T

theorem state_positive (w : Ω) (bits : ℕ → Bool) : QueryTree.Positive (P.state w bits) :=
  originalState_positive P.workspace (fun w (_ : List Bool) => P.summary w bits) w []

theorem state_trace (w : Ω) (bits : ℕ → Bool) : (P.state w bits).trace=1 :=
  originalState_trace P.workspace (fun w (_ : List Bool) => P.summary w bits) w []

theorem capped_mean_point (a T : ℝ) (cap : P.WorstCap a T)
    (bits : ℕ → Bool) (i : Site N) (w : Ω) :
    P.meanTime a bits i w≤T := by
  have h := QueryInstruction.boundedEvolution_implies_mean (P.instruction w i)
    a T bits (P.initial w i) (Fin.last N) (P.state w bits) (P.state_positive w bits)
    (fun n => cap n w i)
  simpa only [meanTime,state_trace,Complex.one_re,mul_one] using h

theorem capped_worstMean (a T : ℝ) (cap : P.WorstCap a T)
    (integrable : ∀ bits i, Integrable (P.meanTime a bits i) P.law) : P.WorstMean a T := by
  letI := P.probability
  intro bits i
  refine ⟨integrable bits i, ae_of_all _ fun w => ⟨T,?_⟩,?_⟩
  · rintro _ ⟨n,rfl⟩
    have h := PathQuery.timeCap_expected a bits (P.prefix n w i) T (cap n w i)
      (Fin.last N) (P.state w bits) (P.state_positive w bits)
    simpa only [prefixTime,state_trace,Complex.one_re,mul_one] using h
  · simpa using integral_mono (integrable bits i) (integrable_const _) (P.capped_mean_point a T cap bits i)

noncomputable def cutoffAnswerError (n : ℕ) (bits : ℕ → Bool)
    (i : Site N) (b : Bool) (w : Ω) :=
  1-((((P.prefix n w i).toQueryTree (Fin.last N)).execute bits).probability b (P.state w bits)).re

noncomputable def cutoffCensoredError (m n : ℕ) (i : Site N)
    (w : Ω) (b : Bool) (y : List Bool) : ℝ :=
  let D := ((P.prefix n w i).toQueryTree (Fin.last N)).censored m (fun _ => false)
  1-(D.probability b (P.state w (prefixInput m (fun _ => false) y))).re

/-- The unrestricted worst-mean theorem for actual physical input
bits. No per-input uniform bound on the number of operations is
used. -/
theorem unrestricted_tradeoff_data (m s : ℕ) (mp : 0<m) (inside : m<N)
    (dim : Fintype.card Q≤2^s) (a δ T : ℝ) (a0 : 0<a) (δ0 : 0≤δ) (T0 : 0≤T)
    (error : P.DataWorstError δ) (time : P.DataWorstMean a T)
    (eventualInt : ∀ bits i b, Integrable (P.eventualError bits i b) P.law)
    (observedInt : ∀ n bits i b, Integrable (P.returnedError n bits i b) P.law)
    (timeInt : ∀ n bits i, Integrable (P.prefixTime n a bits i) P.law)
    (errorInt : ∀ n bits i b, Integrable (P.cutoffAnswerError n bits i b) P.law)
    (censored : ∀ n j, ∀ hp : j<m, Integrable (fun w =>
      twoBranchMean (P.cutoffCensoredError m n ⟨j+1,by omega⟩ w) m j []) P.law)
    (entropy : ∀ n j, ∀ hp : j<m, Integrable (fun w =>
      binaryEntropy (twoBranchMean (P.cutoffCensoredError m n ⟨j+1,by omega⟩ w) m j [])) P.law) :
    2*((N : ℝ)-m)/a*max 0 (beta s m (by positivity) (by exact_mod_cast mp)-δ)≤T := by
  letI := P.probability
  let query (j : ℕ) : Site N := if h : j<m then ⟨j+1,by omega⟩ else Fin.last N
  let bits (_ : Ω) (y : List Bool) := prefixInput m (fun _ => false) y
  let leaf (w : Ω) (y : List Bool) := P.summary w (bits w y)
  let instr (w : Ω) (j : ℕ) := P.instruction w (query j)
  let init (w : Ω) (j : ℕ) := P.initial w (query j)
  have physical (j : ℕ) (hj : j<m) : (query j).val=j+1 := by simp [query,hj]
  have first (j : ℕ) (hj : j<m) :
      (∫ w, unboundedError P.workspace leaf bits instr init m j w ∂P.law)≤δ := by
    apply per_input_to_fair_bound P.law m j hj
      (fun w b y => P.eventualError (bits w y) (query j) b w) δ (fun _ _ => eventualInt _ _ _)
    intro y len
    simpa only [physical j hj,bits,prefixInput,if_pos (show 0<j+1 ∧ j+1≤m by omega)] using
      error (prefixInput m (fun _ => false) y) (query j) (by rw [physical j hj]; omega)
  have observed (j : ℕ) (hj : j<m) (n : ℕ) :
      AEStronglyMeasurable (observedError P.workspace leaf bits instr init m j n) P.law := by
    have h := (twoBranchMean_integral P.law
      (fun w b y => P.returnedError n (bits w y) (query j) b w)
      (fun _ _ => observedInt _ _ _ _) m j []).1
    exact h.aestronglyMeasurable
  have truncTime (n j : ℕ) (hj : j<m) :
      (∫ w, twoBranchMean (fun _ y => P.prefixTime n a (bits w y) (query j) w) m j [] ∂P.law)≤T := by
    apply per_input_to_fair_bound P.law m j hj _ T (fun _ _ => timeInt _ _ _)
    intro y _
    let d := prefixInput m (fun _ => false) y
    have h := time d (query j) (by rw [physical j hj]; omega)
    refine (integral_mono_ae (timeInt n d (query j)) h.1 ?_).trans h.2.2
    exact h.2.1.mono (fun w hb => le_ciSup hb n)
  refine unbounded_protocol_time_tradeoff P.law P.workspace leaf m s mp inside dim instr init bits
    (fun _ _ => false) (fun _ y j h => prefixInput_suffix m _ y j h)
    δ a T δ0 a0 T0 first observed truncTime ?_ ?_ ?_ ?_
  · intro n j _
    exact (twoBranchMean_integral P.law
      (fun w b y => P.cutoffAnswerError n (bits w y) (query j) b w)
      (fun _ _ => errorInt _ _ _ _) m j []).1
  · intro n j _
    exact (twoBranchMean_integral P.law
      (fun w _ y => P.prefixTime n a (bits w y) (query j) w)
      (fun _ _ => timeInt _ _ _) m j []).1
  · intro n j hj
    simpa [query,hj] using censored n j hj
  · intro n j hj
    simpa [query,hj] using entropy n j hj

theorem unrestricted_tradeoff (m s : ℕ) (mp : 0<m) (inside : m<N)
    (dim : Fintype.card Q≤2^s) (a δ T : ℝ) (a0 : 0<a) (δ0 : 0≤δ) (T0 : 0≤T)
    (error : P.WorstError δ) (time : P.WorstMean a T)
    (eventualInt : ∀ bits i b, Integrable (P.eventualError bits i b) P.law)
    (observedInt : ∀ n bits i b, Integrable (P.returnedError n bits i b) P.law)
    (timeInt : ∀ n bits i, Integrable (P.prefixTime n a bits i) P.law)
    (errorInt : ∀ n bits i b, Integrable (P.cutoffAnswerError n bits i b) P.law)
    (censored : ∀ n j, ∀ hp : j<m, Integrable (fun w =>
      twoBranchMean (P.cutoffCensoredError m n ⟨j+1,by omega⟩ w) m j []) P.law)
    (entropy : ∀ n j, ∀ hp : j<m, Integrable (fun w =>
      binaryEntropy (twoBranchMean (P.cutoffCensoredError m n ⟨j+1,by omega⟩ w) m j [])) P.law) :
    2*((N : ℝ)-m)/a*max 0 (beta s m (by positivity) (by exact_mod_cast mp)-δ)≤T := by
  exact P.unrestricted_tradeoff_data m s mp inside dim a δ T a0 δ0 T0
    (fun bits i _ => error bits i) (fun bits i _ => time bits i)
    eventualInt observedInt timeInt errorInt censored entropy

end UnrestrictedRetrieval
end QuantumPath
