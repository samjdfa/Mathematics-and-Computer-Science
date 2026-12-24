import QuantumPath.UnrestrictedRetrieval

namespace QuantumPath

open MeasureTheory Set Filter
open scoped Topology

structure UnrestrictedCandidate (N : ℕ) where
  Ω : Type
  C : Type
  Q : Type
  H : Type
  measΩ : MeasurableSpace Ω
  cq : Fintype Q
  eq : DecidableEq Q
  iq : Nonempty Q
  ch : Fintype H
  eh : DecidableEq H
  protocol : @UnrestrictedRetrieval N Ω C Q H measΩ cq eq iq ch eh

namespace UnrestrictedCandidate

attribute [instance] UnrestrictedCandidate.measΩ UnrestrictedCandidate.cq UnrestrictedCandidate.eq
  UnrestrictedCandidate.iq UnrestrictedCandidate.ch UnrestrictedCandidate.eh

variable {N : ℕ} (C : UnrestrictedCandidate N)

def MeasurableCosts (a : ℝ) : Prop :=
  (∀ bits i, Integrable (C.protocol.meanTime a bits i) C.protocol.law) ∧
  (∀ bits i b, Integrable (C.protocol.eventualError bits i b) C.protocol.law) ∧
  (∀ n bits i b, Integrable (C.protocol.returnedError n bits i b) C.protocol.law) ∧
  (∀ n bits i, Integrable (C.protocol.prefixTime n a bits i) C.protocol.law) ∧
  (∀ n bits i b, Integrable (C.protocol.cutoffAnswerError n bits i b) C.protocol.law) ∧
  (∀ m n j i, Integrable (fun w => twoBranchMean (C.protocol.cutoffCensoredError m n i w) m j [])
    C.protocol.law) ∧
  (∀ m n j i, Integrable (fun w => binaryEntropy
    (twoBranchMean (C.protocol.cutoffCensoredError m n i w) m j [])) C.protocol.law)

def Feasible (s : ℕ) (a δ : ℝ) : Prop :=
  Fintype.card C.Q≤2^s ∧ C.MeasurableCosts a ∧ C.protocol.WorstError δ

end UnrestrictedCandidate

def achievableCaps (N s : ℕ) (a δ : ℝ) : Set ℝ :=
  {T | 0≤T ∧ ∃ C : UnrestrictedCandidate N, C.Feasible s a δ ∧ C.protocol.WorstCap a T}

def achievableMeans (N s : ℕ) (a δ : ℝ) : Set ℝ :=
  {T | 0≤T ∧ ∃ C : UnrestrictedCandidate N, C.Feasible s a δ ∧ C.protocol.WorstMean a T}

theorem achievableCaps_means (N s : ℕ) (a δ : ℝ) :
    achievableCaps N s a δ ⊆ achievableMeans N s a δ := by
  rintro T ⟨T0,C,valid,cap⟩
  exact ⟨T0,C,valid,C.protocol.capped_worstMean a T cap valid.2.1.1⟩

theorem achievableMeans_lower (N s m : ℕ) (mp : 0<m) (inside : m<N)
    (a δ : ℝ) (a0 : 0<a) (δ0 : 0≤δ) (T : ℝ) (feasible : T∈achievableMeans N s a δ) :
    2*((N : ℝ)-m)/a*max 0 (beta s m (by positivity) (by exact_mod_cast mp)-δ)≤T := by
  obtain ⟨T0,C,⟨dim,⟨_,event,observed,truncated,err,censor,entropy⟩,error⟩,mean⟩ := feasible
  exact C.protocol.unrestricted_tradeoff m s mp inside dim a δ T a0 δ0 T0
    error mean event observed truncated err (fun n j _ => censor m n j _)
    (fun n j _ => entropy m n j _)

private noncomputable def feedbackCandidate (N L : ℕ) (δ : ℝ) : UnrestrictedCandidate N where
  Ω := Unit
  C := PathQuery N Unit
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
    initial := fun _ i => guardedPath i false (2^26*(failureBits δ+1+(L+1)/2))
      ((failureBits δ+1)*(2^31+16)*N) (Fin.last N) }

theorem feedback_achievableCaps (N s : ℕ) (Np : 0<N) (a δ : ℝ) (a0 : 0<a)
    (δ0 : 0<δ) (δ1 : δ<1/2) (L : ℕ) (addr : N≤2^L) :
    (((failureBits δ+1)*(2^31+16)*N : ℕ) : ℝ)/(64*a)∈achievableCaps N s a δ := by
  let C := feedbackCandidate N L δ
  have all (f : Unit → ℝ) : Integrable f C.protocol.law := by
    have eq : f=(fun _ => f ()) := funext fun x => by cases x; rfl
    rw [eq]
    letI := C.protocol.probability
    exact integrable_const _
  refine ⟨by positivity,C,⟨by change 1≤2^s; positivity,?_ ,?_⟩,?_⟩
  · exact ⟨fun _ _ => all _,fun _ _ _ => all _,fun _ _ _ _ => all _,
      fun _ _ _ => all _,fun _ _ _ _ => all _,fun _ _ _ _ => all _,fun _ _ _ _ => all _⟩
  · intro bits i
    have point : C.protocol.eventualError bits i (bits i.val) ()≤δ := by
      have eqState : C.protocol.state () bits=PathQuery.unitSummary.state := by
        simp [C,feedbackCandidate,UnrestrictedRetrieval.state,WorkspacePreparation.embed]
      change 1-QueryInstruction.eventualSuccess PathQuery.instruction bits (bits i.val)
        (C.protocol.initial () i) (Fin.last N) (C.protocol.state () bits)≤δ
      rw [eqState,PathQuery.finite_eventual_success _ _ _ _ _ PathQuery.unitSummary.positive]
      have h := guardedPath_error_mass i false bits (2^26*(failureBits δ+1+(L+1)/2))
        ((failureBits δ+1)*(2^31+16)*N) (Fin.last N)
        PathQuery.unitSummary.state PathQuery.unitSummary.positive
      rw [PathQuery.unitSummary.trace_one,Complex.one_re,mul_one] at h
      exact h.trans (guarded_error_at_most N Np δ a δ0 δ1 i (Fin.last N) L addr).1
    have eq : (fun w : Unit => C.protocol.eventualError bits i (bits i.val) w)=
      fun _ => C.protocol.eventualError bits i (bits i.val) () := by funext w; cases w; rfl
    rw [eq]
    letI := C.protocol.probability
    simpa using point
  · intro n w i
    apply PathQuery.finite_truncate_cap _ n a _ a0
    exact PathQuery.guardedPath_has_time_cap a0 i false _ _ (Fin.last N)

theorem unrestricted_retrieval_optimum (a δ : ℝ) (a0 : 0<a) (δ0 : 0<δ) (δ1 : δ<1/2)
    (s : ℕ → ℕ) (small : Tendsto (fun N => (s N : ℝ)/N) atTop (𝓝 0)) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ N : ℕ in atTop,
      c*(N : ℝ)/a≤sInf (achievableMeans N (s N) a δ) ∧
      sInf (achievableMeans N (s N) a δ)≤sInf (achievableCaps N (s N) a δ) ∧
      sInf (achievableCaps N (s N) a δ)≤C*(N : ℝ)/a := by
  let C := ((failureBits δ+1 : ℕ) : ℝ)*((2 : ℝ)^31+16)/64
  have order := asymptotic_infimum_order a δ a0 δ1 small
    (fun N => achievableCaps N (s N) a δ)
    (fun N => achievableMeans N (s N) a δ)
    (fun N => achievableCaps_means N (s N) a δ)
    (fun _ _ h => h.1)
    (fun N m mp mn T ht => achievableMeans_lower N (s N) m mp mn a δ a0 δ0.le T ht)
    C (by
      intro N np
      have addr : N≤2^N := Nat.le_of_lt (Nat.lt_two_pow_self N)
      have h := feedback_achievableCaps N (s N) np a δ a0 δ0 δ1 N addr
      convert h using 1
      unfold C
      push_cast
      field_simp [ne_of_gt a0] <;> ring)
  obtain ⟨c,cp,every⟩ := order
  exact ⟨c,C,cp,by unfold C; positivity,every⟩

end QuantumPath
