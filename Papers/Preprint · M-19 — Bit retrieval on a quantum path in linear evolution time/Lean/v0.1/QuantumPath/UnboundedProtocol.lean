import QuantumPath.ProtocolTruncation

namespace QuantumPath

open Filter MeasureTheory
open scoped BigOperators Topology

private theorem fairMean_limit (f : ℕ → List Bool → ℝ) (g : List Bool → ℝ)
    (lim : ∀ y, Tendsto (fun n => f n y) atTop (𝓝 (g y))) (m : ℕ) (history : List Bool) :
    Tendsto (fun n => fairMean (f n) m history) atTop (𝓝 (fairMean g m history)) := by
  induction m generalizing history with
  | zero => exact lim _
  | succ m ih =>
    simpa only [fairMean] using ((ih (false :: history)).add (ih (true :: history))).div_const 2

private theorem twoBranchMean_limit (f : ℕ → Bool → List Bool → ℝ)
    (g : Bool → List Bool → ℝ) (lim : ∀ b y, Tendsto (fun n => f n b y) atTop (𝓝 (g b y)))
    (m j : ℕ) (history : List Bool) :
    Tendsto (fun n => twoBranchMean (f n) m j history) atTop (𝓝 (twoBranchMean g m j history)) := by
  apply fairMean_limit
  intro prefix
  exact ((fairMean_limit (fun n => f n false) (g false) (lim false) _ _).add
    (fairMean_limit (fun n => f n true) (g true) (lim true) _ _)).div_const 2

private theorem fairMean_const (v : ℝ) (n : ℕ) (y : List Bool) :
    fairMean (fun _ => v) n y = v := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => simp only [fairMean, ih]; ring

private theorem twoBranchMean_const (v : ℝ) (m j : ℕ) (y : List Bool) :
    twoBranchMean (fun _ _ => v) m j y = v := by
  unfold twoBranchMean
  simp only [fairMean_const, show (v+v)/2=v by ring]

variable {Ω C H Q : Type} [MeasurableSpace Ω] [Fintype H] [DecidableEq H]
  [Fintype Q] [DecidableEq Q] [Nonempty Q]

theorem originalState_trace (J : Ω → WorkspacePreparation Q H)
    (leaf : Ω → List Bool → SummaryDensity Q) (w : Ω) (y : List Bool) :
    (originalState J leaf w y).trace = 1 := by
  have h := (J w).pull_born 1 (leaf w y).state
  rwa [(J w).pull_one, one_mul, one_mul, (leaf w y).trace_one, eq_comm] at h

variable {N : ℕ}

noncomputable def cutoffProtocol (instr : Ω → ℕ → C → QueryInstruction C H N)
    (control : Ω → ℕ → C) (n : ℕ) (w : Ω) (j : ℕ) : PathQuery N H :=
  QueryInstruction.truncate (instr w j) false n (control w j)

noncomputable def observedError (J : Ω → WorkspacePreparation Q H)
    (leaf : Ω → List Bool → SummaryDensity Q) (bits : Ω → List Bool → ℕ → Bool)
    (instr : Ω → ℕ → C → QueryInstruction C H N) (control : Ω → ℕ → C)
    (m j n : ℕ) (w : Ω) : ℝ :=
  twoBranchMean (fun b y => 1-QueryInstruction.returnedSuccess (instr w j)
    (bits w y) b n (control w j) (Fin.last N) (originalState J leaf w y)) m j []

noncomputable def unboundedError (J : Ω → WorkspacePreparation Q H)
    (leaf : Ω → List Bool → SummaryDensity Q) (bits : Ω → List Bool → ℕ → Bool)
    (instr : Ω → ℕ → C → QueryInstruction C H N) (control : Ω → ℕ → C)
    (m j : ℕ) (w : Ω) : ℝ :=
  twoBranchMean (fun b y => 1-QueryInstruction.eventualSuccess (instr w j)
    (bits w y) b (control w j) (Fin.last N) (originalState J leaf w y)) m j []

theorem observed_error_unit (J : Ω → WorkspacePreparation Q H)
    (leaf : Ω → List Bool → SummaryDensity Q) (bits : Ω → List Bool → ℕ → Bool)
    (instr : Ω → ℕ → C → QueryInstruction C H N) (control : Ω → ℕ → C)
    (m j n : ℕ) (w : Ω) :
    0 ≤ observedError J leaf bits instr control m j n w ∧
      observedError J leaf bits instr control m j n w ≤ 1 := by
  unfold observedError
  constructor
  · rw [← twoBranchMean_const 0 m j []]
    apply twoBranchMean_mono
    intro b y
    apply sub_nonneg.mpr
    have h := QueryInstruction.returned_le_trace (instr w j) (bits w y) b n (control w j)
      (Fin.last N) (originalState J leaf w y) (originalState_positive J leaf w y)
    simpa only [originalState_trace, Complex.one_re] using h
  · rw [← twoBranchMean_const 1 m j []]
    apply twoBranchMean_mono
    intro b y
    exact sub_le_self _ (QueryInstruction.returned_nonneg (instr w j) (bits w y) b n
      (control w j) (Fin.last N) (originalState J leaf w y) (originalState_positive J leaf w y))

theorem cutoff_integral_limit (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Ω → WorkspacePreparation Q H) (leaf : Ω → List Bool → SummaryDensity Q)
    (bits : Ω → List Bool → ℕ → Bool)
    (instr : Ω → ℕ → C → QueryInstruction C H N) (control : Ω → ℕ → C)
    (m j : ℕ)
    (meas : ∀ n, AEStronglyMeasurable (observedError J leaf bits instr control m j n) μ) :
    Tendsto (fun n => ∫ w, observedError J leaf bits instr control m j n w ∂μ)
      atTop (𝓝 (∫ w, unboundedError J leaf bits instr control m j w ∂μ)) := by
  have point (w : Ω) : Tendsto (fun n => observedError J leaf bits instr control m j n w)
      atTop (𝓝 (unboundedError J leaf bits instr control m j w)) := by
    apply twoBranchMean_limit
    intro b y
    exact tendsto_const_nhds.sub (QueryInstruction.returned_tendsto (instr w j) (bits w y) b
      (control w j) (Fin.last N) (originalState J leaf w y) (originalState_positive J leaf w y))
  have dom (n : ℕ) : ∀ᵐ w ∂μ, ‖observedError J leaf bits instr control m j n w‖ ≤ (1 : ℝ) :=
    ae_of_all _ fun w => by
      obtain ⟨lo,hi⟩ := observed_error_unit J leaf bits instr control m j n w
      simpa only [Real.norm_eq_abs, abs_of_nonneg lo] using hi
  exact tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ)) meas
    (integrable_const 1) dom (ae_of_all _ point)

/-- The lower bound for a single unbounded controller. The time
premise bounds the increasing family of mean truncated evolution
times, equivalently their supremum. Unreturned mass counts as error. -/
theorem unbounded_protocol_time_tradeoff (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Ω → WorkspacePreparation Q H) (leaf : Ω → List Bool → SummaryDensity Q)
    (m s : ℕ) (mp : 0 < m) (inside : m < N) (dimension : Fintype.card Q ≤ 2^s)
    (instr : Ω → ℕ → C → QueryInstruction C H N) (control : Ω → ℕ → C)
    (bits : Ω → List Bool → ℕ → Bool) (suffix : Ω → ℕ → Bool)
    (sameSuffix : ∀ w y i, m < i → bits w y i=suffix w i)
    (δ a T : ℝ) (δ0 : 0 ≤ δ) (a0 : 0 < a) (T0 : 0 ≤ T)
    (actualError : ∀ j < m, (∫ w, unboundedError J leaf bits instr control m j w ∂μ) ≤ δ)
    (observedMeas : ∀ j < m, ∀ n,
      AEStronglyMeasurable (observedError J leaf bits instr control m j n) μ)
    (time : ∀ n j, j < m → (∫ w, twoBranchMean (fun _ y =>
      (cutoffProtocol instr control n w j).expectedTime a (bits w y)
        (Fin.last N) (originalState J leaf w y)) m j [] ∂μ) ≤ T)
    (finiteErrorInt : ∀ n j, j < m → Integrable (fun w => twoBranchMean (fun b y =>
      1-((((cutoffProtocol instr control n w j).toQueryTree (Fin.last N)).execute (bits w y)).probability b
        (originalState J leaf w y)).re) m j []) μ)
    (timeInt : ∀ n j, j < m → Integrable (fun w => twoBranchMean (fun _ y =>
      (cutoffProtocol instr control n w j).expectedTime a (bits w y)
        (Fin.last N) (originalState J leaf w y)) m j []) μ)
    (censoredInt : ∀ n j, j < m → Integrable (fun w => twoBranchMean (fun b y =>
      1-((((cutoffProtocol instr control n w j).toQueryTree (Fin.last N)).censored m (suffix w)).probability b
        (originalState J leaf w y)).re) m j []) μ)
    (entropyInt : ∀ n j, j < m → Integrable (fun w => binaryEntropy (twoBranchMean (fun b y =>
      1-((((cutoffProtocol instr control n w j).toQueryTree (Fin.last N)).censored m (suffix w)).probability b
        (originalState J leaf w y)).re) m j [])) μ) :
    2*((N : ℝ)-m)/a * max 0 (beta s m (by positivity) (by exact_mod_cast mp)-δ) ≤ T := by
  let B := beta s m (by positivity) (by exact_mod_cast mp)
  let A := 2*((N : ℝ)-m)/a
  have finite (ε : ℝ) (ep : 0 < ε) : A * max 0 (B-(δ+ε)) ≤ T := by
    have ev (j : Fin m) : ∀ᶠ n in atTop,
        (∫ w, observedError J leaf bits instr control m j n w ∂μ) ≤ δ+ε := by
      apply (cutoff_integral_limit μ J leaf bits instr control m j
        (observedMeas j j.isLt)).eventually
      have strict : (∫ w, unboundedError J leaf bits instr control m j w ∂μ) < δ+ε :=
        (actualError j j.isLt).trans_lt (by linarith)
      exact le_mem_nhds strict
    obtain ⟨n,hn⟩ := (Filter.eventually_all.mpr ev).exists
    have fit (j : ℕ) (hj : j < m) :
        (∫ w, twoBranchMean (fun b y =>
          1-((((cutoffProtocol instr control n w j).toQueryTree (Fin.last N)).execute (bits w y)).probability b
            (originalState J leaf w y)).re) m j [] ∂μ) ≤ δ+ε := by
      refine (integral_mono (finiteErrorInt n j hj) ?_ ?_).trans (hn ⟨j,hj⟩)
      · have bounded : ∀ᵐ w ∂μ, ‖observedError J leaf bits instr control m j n w‖ ≤ (1 : ℝ) :=
          ae_of_all _ fun w => by
            obtain ⟨lo, hi⟩ := observed_error_unit J leaf bits instr control m j n w
            simpa only [Real.norm_eq_abs, abs_of_nonneg lo] using hi
        exact (integrable_const (1 : ℝ)).mono' (observedMeas j hj n) bounded
      · intro w
        apply twoBranchMean_mono
        intro b y
        exact sub_le_sub_left (QueryInstruction.truncated_success_ge (instr w j) false
          (bits w y) b n (control w j) (Fin.last N) (originalState J leaf w y)
          (originalState_positive J leaf w y)) 1
    exact finite_protocol_time_tradeoff μ J leaf N m s mp inside dimension
      (cutoffProtocol instr control n) bits suffix sameSuffix (δ+ε) a T
      (add_nonneg δ0 ep.le) a0 T0 fit (time n) (finiteErrorInt n) (timeInt n)
      (censoredInt n) (entropyInt n)
  let ε : ℕ → ℝ := fun n => ((n : ℝ)+1)⁻¹
  have ε0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add_const_right 1)
  have arg : Tendsto (fun n => B-(δ+ε n)) atTop (𝓝 (B-δ)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.sub (tendsto_const_nhds.add ε0) :
        Tendsto (fun n => B-(δ+ε n)) atTop (𝓝 (B-(δ+0))))
  have lim : Tendsto (fun n => A * max 0 (B-(δ+ε n))) atTop (𝓝 (A*max 0 (B-δ))) :=
    ((tendsto_const_nhds (x := (0 : ℝ))).max arg).const_mul A
  exact le_of_tendsto lim (Filter.Eventually.of_forall fun n => finite (ε n) (by unfold ε; positivity))

end QuantumPath
