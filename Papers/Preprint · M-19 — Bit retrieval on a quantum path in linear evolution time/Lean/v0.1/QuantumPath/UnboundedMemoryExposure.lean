import QuantumPath.ThresholdMaximum

namespace QuantumPath

open Filter MeasureTheory Set
open scoped Topology

namespace UnrestrictedRetrieval

variable {N : ℕ} {Ω C Q H : Type} [MeasurableSpace Ω] [Fintype Q] [DecidableEq Q]
  [Nonempty Q] [Fintype H] [DecidableEq H] (P : UnrestrictedRetrieval N Ω C Q H)

def WorstExposure (r η : ℝ) : Prop :=
  ∀ bits i, (∫ w, P.eventualExposure r bits i w ∂P.law)≤η

def DataWorstExposure (r η : ℝ) : Prop :=
  ∀ bits (i : Site N), 0<i.val → (∫ w, P.eventualExposure r bits i w ∂P.law)≤η

theorem prefixExposure_le_eventual (n : ℕ) (r : ℝ) (bits : ℕ → Bool) (i : Site N) (w : Ω) :
    P.prefixExposure n r bits i w≤P.eventualExposure r bits i w := by
  have bounded : BddAbove (range fun t => P.prefixExposure t r bits i w) :=
    ⟨1,by rintro _ ⟨t,rfl⟩; exact (P.prefixExposure_unit t r bits i w).2⟩
  exact le_ciSup bounded n

theorem prefixExposure_integral_le (n : ℕ) (r : ℝ) (bits : ℕ → Bool) (i : Site N)
    (meas : ∀ t, AEStronglyMeasurable (P.prefixExposure t r bits i) P.law) :
    (∫ w, P.prefixExposure n r bits i w ∂P.law)≤(∫ w, P.eventualExposure r bits i w ∂P.law) := by
  letI := P.probability
  have step : Monotone (fun t => ∫ w, P.prefixExposure t r bits i w ∂P.law) := by
    intro a b ab
    apply integral_mono
    · exact P.mean_integrable_probability (meas a) (P.prefixExposure_unit a r bits i)
    · exact P.mean_integrable_probability (meas b) (P.prefixExposure_unit b r bits i)
    · intro w
      exact QueryInstruction.exposure_truncate_mono (P.instruction w i) false (Fin.last N) r bits
        (P.initial w i) (Fin.last N) (P.state w bits) (P.state_positive w bits) ab
  apply ge_of_tendsto (P.eventualExposure_integral r bits i meas)
  exact (eventually_ge_atTop n).mono (fun t ht => step ht)

/-- The paper's memory–exposure inequality for an unbounded physical
controller. The protected-prefix event is the eventual first remote
observation. The replay keeps the actual preparation and replaces the
answer by a fair bit precisely on that event. -/
theorem unrestricted_memory_exposure (m s : ℕ) (mp : 0<m) (inside : m<N)
    (dim : Fintype.card Q≤2^s) (δ η : ℝ) (δ0 : 0≤δ) (η0 : 0≤η)
    (small : δ+η/2<1/2) (meas : P.ReadoutMeasurable)
    (exposureMeas : ∀ n bits i, AEStronglyMeasurable (P.prefixExposure n ((N : ℝ)-m) bits i) P.law)
    (error : P.DataWorstError δ) (exposure : P.DataWorstExposure ((N : ℝ)-m) η) :
    (m : ℝ)*(1-binaryEntropy (δ+η/2))≤s := by
  classical
  letI := P.probability
  let index (j : ℕ) : Site N := if hj : j<m then ⟨j+1,by omega⟩ else Fin.last N
  let data (y : List Bool) := prefixInput m (fun _ => false) y
  let prep (w : Ω) (y : List Bool) := P.summary w (data y)
  let instr (w : Ω) (j : ℕ) := P.instruction w (index j)
  let init (w : Ω) (j : ℕ) := P.initial w (index j)
  have index_val (j : ℕ) (hj : j<m) : (index j).val=j+1 := by simp [index,hj]
  have eventInt (bits : ℕ → Bool) (i : Site N) (b : Bool) :=
    P.mean_integrable_probability (meas.eventual bits i b) (P.eventualError_unit bits i b)
  have returnedInt (n : ℕ) (bits : ℕ → Bool) (i : Site N) (b : Bool) :=
    P.mean_integrable_probability (meas.returned n bits i b) (P.returnedError_unit n bits i b)
  have answeredInt (n : ℕ) (bits : ℕ → Bool) (i : Site N) (b : Bool) :=
    P.mean_integrable_probability (meas.answered n bits i b) (P.cutoffAnswerError_unit n bits i b)
  have actual (j : ℕ) (hj : j<m) : (∫ w,
      unboundedError P.workspace prep (fun _ => data) instr init m j w ∂P.law)≤δ := by
    apply per_input_to_fair_bound P.law m j hj
      (fun w b y => P.eventualError (data y) (index j) b w) δ (fun b y => eventInt (data y) _ b)
    intro y len
    simpa [data,index_val j hj,prefixInput,show 0<j+1 ∧ j+1≤m by omega] using error (data y) (index j) (by rw [index_val j hj]; omega)
  have prefixMean (n j : ℕ) :
      Integrable (observedError P.workspace prep (fun _ => data) instr init m j n) P.law :=
    (twoBranchMean_integral P.law (fun w b y => P.returnedError n (data y) (index j) b w)
      (fun b y => returnedInt n (data y) _ b) m j []).1
  have limit (j : ℕ) := cutoff_integral_limit P.law P.workspace prep (fun _ => data) instr init m j
    (fun n => (prefixMean n j).aestronglyMeasurable)
  have withSlack (ε : ℝ) (ε0 : 0<ε) (gap : δ+ε+η/2≤1/2) :
      (m : ℝ)*(1-binaryEntropy (δ+ε+η/2))≤s := by
    have ev (j : Fin m) : ∀ᶠ n in atTop,
        (∫ w, observedError P.workspace prep (fun _ => data) instr init m j n w ∂P.law)≤δ+ε :=
      (limit j).eventually (le_mem_nhds ((actual j j.isLt).trans_lt (by linarith)))
    obtain ⟨n,all⟩ := (Filter.eventually_all.mpr ev).exists
    let R (w : Ω) (j : ℕ) := (P.prefix n w (index j)).toQueryTree (Fin.last N)
    let D₀ (w : Ω) (j : ℕ) := (R w j).censored m (fun _ => false)
    have reducible (w : Ω) (j : ℕ) := (P.workspace w).workspace_eliminate (D₀ w j)
    choose D born using reducible
    let ce (w : Ω) (j : ℕ) := twoBranchMean (P.cutoffCensoredError m n (index j) w) m j []
    let ae (w : Ω) (j : ℕ) := twoBranchMean (fun b y => P.cutoffAnswerError n (data y) (index j) b w) m j []
    let pe (w : Ω) (j : ℕ) := twoBranchMean (fun _ y => P.prefixExposure n ((N : ℝ)-m)
      (data y) (index j) w) m j []
    have averagedEq (w : Ω) (j : ℕ) :
        fairMean (summaryQueryError (prep w) (D w) m j) j []=ce w j := by
      rw [fair_error_average]
      congr 1
      funext b y
      rw [born w j]
      rfl
    have censoredInt (j : ℕ) (hj : j<m) : Integrable (fun w => ce w j) P.law := by
      have e : (index j).val-1=j := by rw [index_val j hj]; omega
      simpa only [ce,e] using (P.censored_fairMean_integrable m n (index j) meas).1
    have entropyInt (j : ℕ) (hj : j<m) : Integrable (fun w => binaryEntropy (ce w j)) P.law := by
      have e : (index j).val-1=j := by rw [index_val j hj]; omega
      simpa only [ce,e] using (P.censored_fairMean_integrable m n (index j) meas).2
    have answerInt (j : ℕ) : Integrable (fun w => ae w j) P.law :=
      (twoBranchMean_integral P.law (fun w b y => P.cutoffAnswerError n (data y) (index j) b w)
        (fun b y => answeredInt n (data y) (index j) b) m j []).1
    have expInt (j : ℕ) : Integrable (fun w => pe w j) P.law :=
      (twoBranchMean_integral P.law (fun w _ y =>
        P.prefixExposure n ((N : ℝ)-m) (data y) (index j) w)
        (fun _ y => P.mean_integrable_probability (exposureMeas n (data y) (index j))
          (P.prefixExposure_unit n ((N : ℝ)-m) (data y) (index j))) m j []).1
    have answerBound (j : ℕ) (hj : j<m) : (∫ w, ae w j ∂P.law)≤δ+ε := by
      refine (integral_mono (answerInt j) (prefixMean n j) ?_).trans (all ⟨j,hj⟩)
      intro w
      apply twoBranchMean_mono
      intro b y
      exact sub_le_sub_left (QueryInstruction.truncated_success_ge (instr w j) false (data y) b n
        (init w j) (Fin.last N) _ (P.state_positive w (data y))) 1
    have exposureBound (j : ℕ) (hj : j<m) : (∫ w, pe w j ∂P.law)≤η := by
      apply per_input_to_fair_bound P.law m j hj _ η
        (fun _ y => P.mean_integrable_probability (exposureMeas n (data y) (index j))
          (P.prefixExposure_unit n ((N : ℝ)-m) (data y) (index j)))
      intro y _
      exact (P.prefixExposure_integral_le n ((N : ℝ)-m) (data y) (index j)
        (fun k => exposureMeas k _ _)).trans (exposure _ _ (by rw [index_val j hj]; omega))
    have compare (j : ℕ) (w : Ω) : ce w j≤ae w j+pe w j/2 := by
      rw [← twoBranchMean_add_half]
      apply twoBranchMean_mono
      intro b y
      have h := (P.prefix n w (index j)).censored_path_error (Fin.last N) m
        (by simpa using inside) (data y) (fun _ => false) (prefixInput_suffix m _ _) _
        (P.state_positive w (data y)) b
      have Exp := (P.prefix n w (index j)).exposure_equals_censor_mass m inside (data y) b
        (Fin.last N) (P.state w (data y))
      simp only [Fin.val_last,if_neg (not_le.mpr inside)] at Exp
      rwa [← Exp] at h
    apply public_summary_bound P.law prep D m s [] dim
      (fun j hj => by simpa only [averagedEq] using censoredInt j hj)
      (fun j hj => by simpa only [averagedEq] using entropyInt j hj)
      (by linarith) gap
    intro j hj
    rw [show (fun w => fairMean (summaryQueryError (prep w) (D w) m j) j [])=
      (fun w => ce w j) from funext (fun w => averagedEq w j)]
    have bound := integral_mono (censoredInt j hj) ((answerInt j).add ((expInt j).div_const 2)) (compare j)
    rw [integral_add (answerInt j) ((expInt j).div_const 2),integral_div] at bound
    linarith [answerBound j hj,exposureBound j hj]
  let ε₀ := (1/2-(δ+η/2))/2
  have epos : 0<ε₀ := by unfold ε₀; linarith
  let ε (n : ℕ) := ε₀/((n : ℝ)+1)
  have εlim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε,div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add_const_right 1)).const_mul ε₀
  have readLim : Tendsto (fun n => δ+ε n+η/2) atTop (𝓝 (δ+η/2)) := by
    simpa using (tendsto_const_nhds.add εlim).add_const (η/2)
  have boundLim : Tendsto (fun n => (m : ℝ)*(1-binaryEntropy (δ+ε n+η/2))) atTop
      (𝓝 ((m : ℝ)*(1-binaryEntropy (δ+η/2)))) :=
    (tendsto_const_nhds.sub (continuous_binaryEntropy.continuousAt.tendsto.comp readLim)).const_mul m
  apply le_of_tendsto boundLim
  exact Eventually.of_forall fun n => withSlack (ε n) (by unfold ε; positivity) (by
    have le : ε n≤ε₀ := div_le_self epos.le (by positivity : (1 : ℝ)≤(n : ℝ)+1)
    dsimp [ε₀] at le
    linarith)

end UnrestrictedRetrieval
end QuantumPath
