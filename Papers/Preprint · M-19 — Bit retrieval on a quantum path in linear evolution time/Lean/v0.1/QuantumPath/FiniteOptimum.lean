import QuantumPath.RetrievalModel

namespace QuantumPath

open MeasureTheory Filter
open scoped Topology

/-- Package the underlying public, summary and query registers
with a finite protocol, so the cost infima range over all three
spaces instead of fixing their dimensions in advance. -/
structure FiniteCandidate (N : ℕ) where
  Ω : Type
  Q : Type
  H : Type
  measΩ : MeasurableSpace Ω
  cardQ : Fintype Q
  eqQ : DecidableEq Q
  inhabitedQ : Nonempty Q
  cardH : Fintype H
  eqH : DecidableEq H
  protocol : @FiniteRetrieval N Ω Q H measΩ cardQ eqQ inhabitedQ cardH eqH

namespace FiniteCandidate

variable {N : ℕ} (C : FiniteCandidate N)

attribute [instance] FiniteCandidate.measΩ FiniteCandidate.cardQ FiniteCandidate.eqQ
  FiniteCandidate.inhabitedQ FiniteCandidate.cardH FiniteCandidate.eqH

/-- Measurability is imposed only on the real scalar observables
used to define the worst costs and the entropy average. -/
def MeasurableCosts (a : ℝ) : Prop :=
  (∀ bits i b, Integrable (C.protocol.answerError bits i b) C.protocol.publicLaw) ∧
  (∀ bits i, Integrable (C.protocol.evolutionTime a bits i) C.protocol.publicLaw) ∧
  (∀ m (i : Site N) j, Integrable (fun w =>
      twoBranchMean (C.protocol.censoredPrefixError m i w) m j []) C.protocol.publicLaw) ∧
  (∀ m (i : Site N) j, Integrable (fun w =>
      binaryEntropy (twoBranchMean (C.protocol.censoredPrefixError m i w) m j [])) C.protocol.publicLaw)

def feasible (s : ℕ) (a δ : ℝ) : Prop :=
  Fintype.card C.Q≤2^s ∧ C.MeasurableCosts a ∧ C.protocol.WorstError δ

end FiniteCandidate

def achievableFiniteCaps (N s : ℕ) (a δ : ℝ) : Set ℝ :=
  {T | 0≤T ∧ ∃ C : FiniteCandidate N, C.feasible s a δ ∧ C.protocol.WorstCap a T}

def achievableFiniteMeans (N s : ℕ) (a δ : ℝ) : Set ℝ :=
  {T | 0≤T ∧ ∃ C : FiniteCandidate N, C.feasible s a δ ∧ C.protocol.WorstMean a T}

theorem achievableFiniteCaps_means (N s : ℕ) (a δ : ℝ) :
    achievableFiniteCaps N s a δ ⊆ achievableFiniteMeans N s a δ := by
  rintro T ⟨T0,C,valid,cap⟩
  exact ⟨T0,C,valid,C.protocol.worstCap_implies_mean a T cap valid.2.1.2.1⟩

theorem achievableFiniteMeans_lower (N s m : ℕ) (mp : 0<m) (inside : m<N)
    (a δ : ℝ) (a0 : 0<a) (δ0 : 0≤δ) (T : ℝ) (feasible : T∈achievableFiniteMeans N s a δ) :
    2*((N : ℝ)-m)/a*max 0 (beta s m (by positivity) (by exact_mod_cast mp)-δ)≤T := by
  obtain ⟨T0,C,⟨dim,obs,good⟩,mean⟩ := feasible
  exact C.protocol.exact_finite_tradeoff m s mp inside dim δ a T δ0 a0 T0 good mean obs.1 obs.2.1
    (fun j hj => obs.2.2.1 m _ j) (fun j hj => obs.2.2.2 m _ j)

private instance : MeasurableSpace Unit := ⊤

noncomputable def unitCandidate (N : ℕ) (δ : ℝ) (L : ℕ) : FiniteCandidate N where
  Ω := Unit
  Q := Unit
  H := Unit
  measΩ := inferInstance
  cardQ := inferInstance
  eqQ := inferInstance
  inhabitedQ := inferInstance
  cardH := inferInstance
  eqH := inferInstance
  protocol := {
    publicLaw := Measure.dirac ()
    probability := inferInstance
    workspace := fun _ => ⟨1,by simp⟩
    summary := fun _ _ => PathQuery.unitSummary
    get := fun _ i => guardedPath i false (2^26*(failureBits δ+1+(L+1)/2))
      ((failureBits δ+1)*(2^31+16)*N) (Fin.last N) }

private theorem unitCandidate_observables (N : ℕ) (δ a : ℝ) (L : ℕ) :
    (unitCandidate N δ L).MeasurableCosts a := by
  let C := unitCandidate N δ L
  have all (f : Unit → ℝ) : Integrable f C.protocol.publicLaw := by
    have eq : f=(fun _ => f ()) := funext fun x => by cases x; rfl
    rw [eq]
    letI := C.protocol.probability
    exact integrable_const _
  exact ⟨fun _ _ _ => all _,fun _ _ => all _,fun _ _ _ => all _,fun _ _ _ => all _⟩

theorem achievableFiniteCaps_upper (N s : ℕ) (Np : 0<N) (a δ : ℝ) (a0 : 0<a)
    (δ0 : 0<δ) (δ1 : δ<1/2) (L : ℕ) (addr : N≤2^L) :
    (((failureBits δ+1)*(2^31+16)*N : ℕ) : ℝ)/(64*a)∈achievableFiniteCaps N s a δ := by
  let C := unitCandidate N δ L
  let h := failureBits δ
  let b := (h+1)*(2^31+16)*N
  let m := 2^26*(h+1+(L+1)/2)
  refine ⟨by positivity,C,⟨by change 1≤2^s; positivity,unitCandidate_observables N δ a L,?_⟩,?_⟩
  · intro bits i
    have point : C.protocol.answerError bits i (bits i.val) ()≤δ := by
      have bound := guardedPath_error_mass i false bits m b (Fin.last N)
        PathQuery.unitSummary.state PathQuery.unitSummary.positive
      rw [PathQuery.unitSummary.trace_one,Complex.one_re,mul_one] at bound
      have init : C.protocol.inputState () bits=PathQuery.unitSummary.state := by
        simp [C,unitCandidate,FiniteRetrieval.inputState,WorkspacePreparation.embed]
      simpa only [FiniteRetrieval.answerError,init] using
        bound.trans (guarded_error_at_most N Np δ a δ0 δ1 i (Fin.last N) L addr).1
    have eq : (fun w : Unit => C.protocol.answerError bits i (bits i.val) w)=
      fun _ => C.protocol.answerError bits i (bits i.val) () := by funext w; cases w; rfl
    rw [eq]
    letI := C.protocol.probability
    simpa using point
  · intro w i
    exact PathQuery.guardedPath_has_time_cap a0 i false m b (Fin.last N)

/-- The optimum for finite physical representations has the
manuscript's linear time order, both for caps and worst means. -/
theorem finite_retrieval_optimum (a δ : ℝ) (a0 : 0<a) (δ0 : 0<δ) (δ1 : δ<1/2)
    (s : ℕ → ℕ) (small : Tendsto (fun N => (s N : ℝ)/N) atTop (𝓝 0)) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ N : ℕ in atTop,
      c*(N : ℝ)/a≤sInf (achievableFiniteMeans N (s N) a δ) ∧
      sInf (achievableFiniteMeans N (s N) a δ)≤sInf (achievableFiniteCaps N (s N) a δ) ∧
      sInf (achievableFiniteCaps N (s N) a δ)≤C*(N : ℝ)/a := by
  let C := ((failureBits δ+1 : ℕ) : ℝ)*((2 : ℝ)^31+16)/64
  obtain ⟨c,cp,order⟩ := asymptotic_infimum_order a δ a0 δ1 small
    (fun N => achievableFiniteCaps N (s N) a δ)
    (fun N => achievableFiniteMeans N (s N) a δ)
    (fun N => achievableFiniteCaps_means N (s N) a δ)
    (fun _ _ h => h.1)
    (fun N m mp mn T hit => achievableFiniteMeans_lower N (s N) m mp mn a δ a0 δ0.le T hit)
    C (by
      intro N np
      have addr : N≤2^N := Nat.le_of_lt (Nat.lt_two_pow_self N)
      have h := achievableFiniteCaps_upper N (s N) np a δ a0 δ0 δ1 N addr
      convert h using 1
      unfold C
      push_cast
      field_simp [ne_of_gt a0] <;> ring)
  exact ⟨c,C,cp,by unfold C; positivity,order⟩

end QuantumPath
