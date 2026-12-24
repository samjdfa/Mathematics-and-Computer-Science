import QuantumPath.UnboundedTimeCap

namespace QuantumPath.PathQuery

open scoped BigOperators

variable {N : ℕ} {H : Type} [Fintype H] [DecidableEq H]

def instruction (T : PathQuery N H) : QueryInstruction (PathQuery N H) H N :=
  match T with
  | .answer b => .answer b
  | .read next => .read next
  | .wait z hz next => .wait z hz next
  | .operation n K normal next => .operation n K normal next

noncomputable def operationDepth : PathQuery N H → ℕ
  | .answer _ => 1
  | .read next => Finset.univ.sup (fun b => operationDepth (next b))+1
  | .wait _ _ next => Finset.univ.sup (fun j => operationDepth (next j))+1
  | .operation _ _ _ next => Finset.univ.sup (fun j => operationDepth (next j))+1

theorem operationDepth_pos (T : PathQuery N H) : 0<T.operationDepth := by
  cases T <;> simp [operationDepth]

theorem finite_truncate_eq (T : PathQuery N H) (n : ℕ) (complete : T.operationDepth≤n) :
    QueryInstruction.truncate instruction false n T=T := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by
    have := operationDepth_pos T
    omega : n≠0)
  induction T generalizing k with
  | answer => rfl
  | read next ih =>
    simp only [QueryInstruction.truncate,instruction,PathQuery.read.injEq]
    funext b
    apply ih b
    have h := Finset.le_sup (f := fun b => (next b).operationDepth) (Finset.mem_univ b)
    simp only [operationDepth] at complete
    omega
  | wait z hz next ih =>
    change PathQuery.wait z hz (fun j => QueryInstruction.truncate instruction false k (next j)) =
      PathQuery.wait z hz next
    congr 1
    funext j
    apply ih j
    have h := Finset.le_sup (f := fun j => (next j).operationDepth) (Finset.mem_univ j)
    simp only [operationDepth] at complete
    omega
  | operation q K normal next ih =>
    change PathQuery.operation q K normal (fun j => QueryInstruction.truncate instruction false k (next j)) =
      PathQuery.operation q K normal next
    congr 1
    funext j
    apply ih j
    have h := Finset.le_sup (f := fun j => (next j).operationDepth) (Finset.mem_univ j)
    simp only [operationDepth] at complete
    omega

theorem finite_returned_success (T : PathQuery N H) (n : ℕ)
    (complete : T.operationDepth≤n) (bits : ℕ → Bool) (b : Bool)
    (x : Site N) (ρ : Matrix H H ℂ) :
    QueryInstruction.returnedSuccess instruction bits b n T x ρ =
      (((T.toQueryTree x).execute bits).probability b ρ).re := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by
    have := operationDepth_pos T
    omega : n≠0)
  induction T generalizing k x ρ with
  | answer c =>
    by_cases h : c=b <;> simp [QueryInstruction.returnedSuccess,instruction,toQueryTree,
      QueryTree.execute,Decoder.probability,h]
  | read next ih =>
    apply ih (bits x.val)
    have h := Finset.le_sup (f := fun b => (next b).operationDepth) (Finset.mem_univ (bits x.val))
    simp only [operationDepth] at complete
    omega
  | wait z hz next ih =>
    simp only [QueryInstruction.returnedSuccess,instruction,toQueryTree,QueryTree.execute,
      Decoder.probability,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply ih j
    have h := Finset.le_sup (f := fun j => (next j).operationDepth) (Finset.mem_univ j)
    simp only [operationDepth] at complete
    omega
  | operation q K normal next ih =>
    simp only [QueryInstruction.returnedSuccess,instruction,toQueryTree,QueryTree.execute,
      Decoder.probability,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply ih j
    have h := Finset.le_sup (f := fun j => (next j).operationDepth) (Finset.mem_univ j)
    simp only [operationDepth] at complete
    omega

theorem finite_eventual_success (T : PathQuery N H) (bits : ℕ → Bool) (b : Bool)
    (x : Site N) (ρ : Matrix H H ℂ) (pos : QueryTree.Positive ρ) :
    QueryInstruction.eventualSuccess instruction bits b T x ρ =
      (((T.toQueryTree x).execute bits).probability b ρ).re := by
  let f (n : ℕ) := QueryInstruction.returnedSuccess instruction bits b n T x ρ
  have bound (n : ℕ) : f n≤(((T.toQueryTree x).execute bits).probability b ρ).re :=
    (QueryInstruction.returned_mono instruction bits b T x ρ pos (le_max_left n T.operationDepth)).trans_eq
      (finite_returned_success T _ (le_max_right n T.operationDepth) bits b x ρ)
  have bdd : BddAbove (Set.range f) := ⟨_,by rintro _ ⟨n,rfl⟩; exact bound n⟩
  apply le_antisymm (ciSup_le bound)
  have h := le_ciSup bdd T.operationDepth
  rwa [show f T.operationDepth=_ from finite_returned_success T _ le_rfl bits b x ρ] at h

theorem finite_mean_evolution (T : PathQuery N H) (a : ℝ) (a0 : 0<a)
    (bits : ℕ → Bool) (x : Site N) (ρ : Matrix H H ℂ) (pos : QueryTree.Positive ρ) :
    QueryInstruction.meanEvolution instruction a bits T x ρ=T.expectedTime a bits x ρ := by
  let f (n : ℕ) := (QueryInstruction.truncate instruction false n T).expectedTime a bits x ρ
  have bound (n : ℕ) : f n≤T.expectedTime a bits x ρ := by
    have h := QueryInstruction.truncate_time_mono instruction false a a0 bits T x ρ pos
      (le_max_left n T.operationDepth)
    change f n≤f (max n T.operationDepth) at h
    simpa only [f,finite_truncate_eq T _ (le_max_right n T.operationDepth)] using h
  have bdd : BddAbove (Set.range f) := ⟨_,by rintro _ ⟨n,rfl⟩; exact bound n⟩
  apply le_antisymm (ciSup_le bound)
  have h := le_ciSup bdd T.operationDepth
  simpa only [f,finite_truncate_eq T _ le_rfl] using h

theorem timeCap_nonnegative (T : PathQuery N H) (a B : ℝ) (a0 : 0<a)
    (cap : T.TimeCap a B) : 0≤B := by
  induction T generalizing B with
  | answer => exact cap
  | read t ih => exact ih false _ (cap false)
  | wait z hz t ih =>
    have h := cap.1
    have z0 := div_nonneg hz a0.le
    linarith
  | operation => exact cap.1

theorem finite_truncate_cap (T : PathQuery N H) (n : ℕ) (a B : ℝ) (a0 : 0<a)
    (cap : T.TimeCap a B) :
    (QueryInstruction.truncate instruction false n T).TimeCap a B := by
  induction n generalizing B T with
  | zero => exact T.timeCap_nonnegative a B a0 cap
  | succ n ih =>
    cases T with
    | answer => exact cap
    | read t => exact fun b => ih _ _ (cap b)
    | wait z hz t => exact ⟨cap.1,fun y => ih _ _ (cap.2 y)⟩
    | operation r K normalized t => exact ⟨cap.1,fun j => ih _ _ (cap.2 j)⟩

end QuantumPath.PathQuery
