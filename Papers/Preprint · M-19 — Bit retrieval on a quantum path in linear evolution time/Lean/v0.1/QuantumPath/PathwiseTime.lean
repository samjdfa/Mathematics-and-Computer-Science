import QuantumPath.GuardedPathQuery

namespace QuantumPath.PathQuery

open scoped BigOperators

variable {H : Type} [Fintype H] [DecidableEq H] {N : ℕ}

/-- A capacity proof pays each wait on every possible branch.
Reads, replies and workspace-only operations cost zero evolution. -/
def TimeCap (a : ℝ) : PathQuery N H → ℝ → Prop
  | .answer _, B => 0≤B
  | .read t, B => ∀ b, TimeCap a (t b) B
  | .wait z _ t, B => 0≤B-z/a ∧ ∀ y, TimeCap a (t y) (B-z/a)
  | .operation _ _ _ t, B => 0≤B ∧ ∀ i, TimeCap a (t i) B

theorem timeCap_mono (a : ℝ) (T : PathQuery N H) {B B' : ℝ}
    (cap : T.TimeCap a B) (le : B≤B') : T.TimeCap a B' := by
  induction T generalizing B B' with
  | answer => exact cap.trans le
  | read t ih => exact fun b => ih b (cap b) le
  | wait z hz t ih =>
    exact ⟨cap.1.trans (sub_le_sub_right le _),fun y => ih y (cap.2 y) (sub_le_sub_right le _)⟩
  | operation k K normal t ih => exact ⟨cap.1.trans le,fun i => ih i (cap.2 i) le⟩

theorem timeCap_expected (a : ℝ) (bits : ℕ → Bool) (T : PathQuery N H)
    (B : ℝ) (cap : T.TimeCap a B) (x : Site N)
    (ρ : Matrix H H ℂ) (positive : QueryTree.Positive ρ) :
    T.expectedTime a bits x ρ≤B*ρ.trace.re := by
  induction T generalizing B x ρ with
  | answer => exact mul_nonneg cap (QueryTree.trace_nonnegative positive)
  | read t ih => exact ih (bits x.val) B (cap (bits x.val)) x ρ positive
  | wait z hz t ih =>
    let K (y : Site N) := positionOperation (H := H) x y z
    let branch (y : Site N) := K y*ρ*(K y).conjTranspose
    have traceSum : (∑ y, (branch y).trace.re)=ρ.trace.re :=
      trace_operation_total K (positionOperation_closed x z) ρ
    change (z/a)*ρ.trace.re+(∑ y, (t y).expectedTime a bits y (branch y))≤_
    have bound := Finset.sum_le_sum (fun y _ =>
      ih y (B-z/a) (cap.2 y) y (branch y) (QueryTree.positive_branch positive _))
    refine (add_le_add_left bound _).trans_eq ?_
    rw [← Finset.mul_sum,traceSum]
    ring
  | operation k K normal t ih =>
    have traceSum := trace_operation_total K normal ρ
    change (∑ j, (t j).expectedTime a bits x (K j*ρ*(K j).conjTranspose))≤_
    refine (Finset.sum_le_sum (fun i _ => ih i B (cap.2 i) x _ (QueryTree.positive_branch positive _))).trans_eq ?_
    rw [← Finset.mul_sum,traceSum]

theorem guardedPath_has_time_cap {a : ℝ} (a0 : 0<a) (target : Site N) (fallback : Bool)
    (m b : ℕ) (x : Site N) :
    (guardedPath target fallback m b x : PathQuery N H).TimeCap a (b/(64*a)) := by
  have non (b : ℕ) : 0≤(b : ℝ)/(64*a) := by positivity
  induction m generalizing b x with
  | zero =>
    by_cases done : x=target <;> simp [guardedPath,done,TimeCap,non]
  | succ m ih =>
    by_cases done : x=target
    · simp [guardedPath,done,TimeCap,non]
    · by_cases stopped : b<tickCharge target x
      · simp [guardedPath,done,stopped,TimeCap,non]
      · let q := tickCharge target x
        have hq : q≤b := Nat.le_of_not_gt stopped
        rw [guardedPath,if_neg done,if_neg stopped]
        change 0≤(b : ℝ)/(64*a) - ((q : ℝ)/64)/a ∧
          ∀ y, (guardedPath target fallback m (b-q) y : PathQuery N H).TimeCap a
            ((b : ℝ)/(64*a)-((q : ℝ)/64)/a)
        have eq : (b : ℝ)/(64*a)-((q : ℝ)/64)/a = ((b-q : ℕ) : ℝ)/(64*a) := by
          rw [Nat.cast_sub hq]
          field_simp [ne_of_gt a0]
          ring
        rw [eq]
        exact ⟨non (b-q),fun y => ih _ y⟩

def unitSummary : SummaryDensity Unit where
  state := 1
  hermitian := Matrix.conjTranspose_one
  positive := by
    intro v
    rw [Matrix.one_mulVec]
    simp only [energyPair,Fintype.sum_unique]
    have h : (star (v ()) * v ()).re=‖v ()‖^2 := by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
    rw [h]
    positivity
  trace_one := by simp

/-- Finite deterministic realization of the main upper bound,
with a one-dimensional input-independent workspace and an actual
cap rather than merely an expected cost. -/
theorem no_summary_cap (N : ℕ) (Np : 0<N) (target start : Site N)
    (a δ : ℝ) (a0 : 0<a) (δ0 : 0<δ) (δ1 : δ<1/2) (L : ℕ) (addr : N≤2^L) :
    ∃ T : PathQuery N Unit, T.TimeCap a ((((failureBits δ+1)*(2^31+16)*N : ℕ) : ℝ)/(64*a)) ∧
      ∀ bits : ℕ → Bool,
        1-(((T.toQueryTree start).execute bits).probability (bits target.val) unitSummary.state).re≤δ := by
  let b := (failureBits δ+1)*(2^31+16)*N
  let m := 2^26*(failureBits δ+1+(L+1)/2)
  refine ⟨guardedPath target false m b start,guardedPath_has_time_cap a0 target false m b start,?_⟩
  intro bits
  have h := guardedPath_error_mass target false bits m b start unitSummary.state unitSummary.positive
  rw [unitSummary.trace_one,Complex.one_re,mul_one] at h
  exact h.trans (guarded_error_at_most N Np δ a δ0 δ1 target start L addr).1

end QuantumPath.PathQuery
