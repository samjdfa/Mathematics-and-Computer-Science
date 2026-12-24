import RB_RandomBases.Proofs.ResidualAlgorithm
import RB_RandomBases.Proofs.MainTheorem

namespace BasisExchange.RB

open Set
open scoped BigOperators Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}

structure EagerState (n : ℕ) (K : Type) where
  chosen : List (Fin n)
  left : Matrix (Fin n) (Fin n) K
  right : Matrix (Fin n) (Fin n) K
  work : ℕ

def EagerState.valid (P : Sample n K) (stop : ℕ) (state : EagerState n K) : Prop :=
  LegalMatrixPrefix P state.chosen ∧ state.chosen.length ≤ stop ∧
  ∃ he : state.chosen.length ≤ n, ∀ i : Fin n, state.chosen.length ≤ i.val → i.val < stop →
    IsResidual (↑state.chosen.toFinset : Set (Fin n))
      (selectedRowSpan P.val.1 state.chosen he) (P.val.1 i) (state.left i) ∧
    IsResidual (↑state.chosen.toFinset : Set (Fin n))
      (selectedRowSpan P.val.2 state.chosen he) (P.val.2 i) (state.right i)

def EagerState.initial (P : Sample n K) : EagerState n K :=
  ⟨[],P.val.1,P.val.2,0⟩

theorem EagerState.initial_valid (P : Sample n K) (stop : ℕ) :
    (EagerState.initial P).valid P stop := by
  refine ⟨by simp [EagerState.initial,LegalMatrixPrefix],by simp [EagerState.initial],by simp [EagerState.initial],?_⟩
  intro i _ _
  exact ⟨⟨by simp [EagerState.initial],by simp [EagerState.initial]⟩,
    ⟨by simp [EagerState.initial],by simp [EagerState.initial]⟩⟩

def eagerEligible (state : EagerState n K) (p j : Fin n) : Bool :=
  decide (state.left p j ≠ 0 ∧ state.right p j ≠ 0)

theorem eagerEligible_eq (P : Sample n K) (stop : ℕ) (state : EagerState n K) (h : state.valid P stop)
    (hp : state.chosen.length < stop) (ht : state.chosen.length+1 ≤ n) (j : Fin n) :
    eagerEligible state (stepRow state.chosen ht) j = matrixEligible P state.chosen j := by
  obtain ⟨hc,_,hN,hR⟩ := h
  obtain ⟨hP,hQ⟩ := legalPrefix_selected_cuts hc state.chosen.length le_rfl hN
  have hP' : Function.Bijective (selectedRowMap P.val.1 state.chosen (by omega)) := by simpa using hP
  have hQ' : Function.Bijective (selectedRowMap P.val.2 state.chosen (by omega)) := by simpa using hQ
  let A := LinearEquiv.ofBijective _ hP'
  let B := LinearEquiv.ofBijective _ hQ'
  have hp' := hR (stepRow state.chosen ht) le_rfl hp
  apply Bool.eq_iff_iff.mpr
  rw [eagerEligible,decide_eq_true_eq]
  exact (cached_pivots_iff P state.chosen ht j A B rfl rfl _ _ hp'.1 hp'.2).symm

def nextLiveRows (state : EagerState n K) (stop : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => state.chosen.length < i.val ∧ i.val < stop

def EagerState.advance (state : EagerState n K) (stop : ℕ) (p j : Fin n) : EagerState n K :=
  let live := nextLiveRows state stop
  ⟨state.chosen ++ [j],eagerEliminate state.left p j live,eagerEliminate state.right p j live,
    state.work+eagerPivotCost n live⟩

theorem EagerState.advance_valid (P : Sample n K) (stop : ℕ) (state : EagerState n K)
    (h : state.valid P stop) (hp : state.chosen.length < stop) (ht : state.chosen.length+1 ≤ n)
    (j : Fin n) (hj : j ∉ state.chosen.toFinset)
    (hE : eagerEligible state (stepRow state.chosen ht) j = true) :
    (state.advance stop (stepRow state.chosen ht) j).valid P stop := by
  have htest := (eagerEligible_eq P stop state h hp ht j).symm.trans hE
  obtain ⟨hP,hQ⟩ := of_decide_eq_true hE
  obtain ⟨hc,_,hN,hR⟩ := h
  refine ⟨legalMatrixPrefix_append hc hj htest,by simp [EagerState.advance]; omega,
    by simp [EagerState.advance]; omega,?_⟩
  intro i hi hstop
  have hi' : state.chosen.length < i.val := by simpa [EagerState.advance] using hi
  have hp' := hR (stepRow state.chosen ht) le_rfl hp
  have hh (a : Fin n) (ha : a ∈ insert (stepRow state.chosen ht) (nextLiveRows state stop)) :=
    if he : a = stepRow state.chosen ht then he.symm ▸ hp'
    else hR a (Nat.le_of_lt ((Finset.mem_filter.mp ((Finset.mem_insert.mp ha).resolve_left he)).2.1))
      ((Finset.mem_filter.mp ((Finset.mem_insert.mp ha).resolve_left he)).2.2)
  have hm : i ∈ nextLiveRows state stop := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi',hstop⟩
  exact ⟨eagerEliminate_residual P.val.1 state.left state.chosen ht j (nextLiveRows state stop)
      hP (fun a ha => (hh a ha).1) i hm,
    eagerEliminate_residual P.val.2 state.right state.chosen ht j (nextLiveRows state stop)
      hQ (fun a ha => (hh a ha).2) i hm⟩

def chooseForward (ordinary spare : Finset (Fin n)) (chosen : List (Fin n))
    (eligible : Fin n → Bool) : Option (Fin n) :=
  let R := remainingLabels ordinary chosen
  let Q := remainingLabels spare chosen
  match ordinaryTurn R Q eligible with
  | .done => firstLabel ((Finset.univ \ chosen.toFinset).filter (fun i => eligible i = true))
  | .useOrdinary j | .useSpare j => some j
  | .failed => none

theorem chooseForward_eligible (ordinary spare : Finset (Fin n)) (c : List (Fin n))
    (eligible : Fin n → Bool) {j : Fin n} (h : chooseForward ordinary spare c eligible = some j) :
    j ∉ c.toFinset ∧ eligible j = true := by
  unfold chooseForward at h
  split at h
  · have hh := Finset.mem_filter.mp (firstLabel_mem h)
    exact ⟨(Finset.mem_sdiff.mp hh.1).2,hh.2⟩
  · rename_i i hi
    cases h
    have hh := ordinaryTurn_ordinary hi
    exact ⟨(Finset.mem_sdiff.mp hh.1).2,hh.2.1⟩
  · rename_i i hi
    cases h
    have hh := ordinaryTurn_spare hi
    exact ⟨(Finset.mem_sdiff.mp hh.1).2,hh.2.1⟩
  · contradiction

/-- The forward part performs precisely one eager rank-one update
per successful pivot. The original bottom rows are never passed to
the update. -/
def eagerForward (ordinary spare : Finset (Fin n)) (stop : ℕ) :
    ℕ → EagerState n K → Option (EagerState n K)
  | 0, state => if state.chosen.length = stop then some state else none
  | fuel+1, state =>
    if state.chosen.length = stop then some state
    else if h : state.chosen.length < n then
      let p : Fin n := ⟨state.chosen.length,h⟩
      (chooseForward ordinary spare state.chosen (eagerEligible state p)).bind
        (fun j => eagerForward ordinary spare stop fuel (state.advance stop p j))
    else none

def exactForward (P : Sample n K) (ordinary spare : Finset (Fin n)) (stop : ℕ) :
    ℕ → List (Fin n) → Option (List (Fin n))
  | 0, c => if c.length = stop then some c else none
  | fuel+1, c =>
    if c.length = stop then some c
    else if c.length < n then
      (chooseForward ordinary spare c (matrixEligible P c)).bind
        (fun j => exactForward P ordinary spare stop fuel (c ++ [j]))
    else none

theorem eagerForward_correct (P : Sample n K) (ordinary spare : Finset (Fin n)) (stop : ℕ)
    (fuel : ℕ) (state : EagerState n K) (h : state.valid P stop) :
    (eagerForward ordinary spare stop fuel state).map EagerState.chosen =
      exactForward P ordinary spare stop fuel state.chosen := by
  induction fuel generalizing state with
  | zero =>
    by_cases ht : state.chosen.length = stop <;> simp [eagerForward,exactForward,ht]
  | succ fuel ih =>
    by_cases he : state.chosen.length = stop
    · simp [eagerForward,exactForward,he]
    · by_cases hn : state.chosen.length < n
      · rw [eagerForward,exactForward,if_neg he,if_neg he,dif_pos hn,if_pos hn]
        have hs : state.chosen.length < stop := lt_of_le_of_ne h.2.1 he
        let p : Fin n := ⟨state.chosen.length,hn⟩
        have hc : eagerEligible state p = matrixEligible P state.chosen :=
          funext (eagerEligible_eq P stop state h hs (by omega))
        cases ht : chooseForward ordinary spare state.chosen (eagerEligible state p) with
        | none => simp [hc.symm,ht,p]
        | some j =>
          obtain ⟨hj,hE⟩ := chooseForward_eligible ordinary spare state.chosen _ ht
          have hn' := EagerState.advance_valid P stop state h hs (by omega) j hj hE
          have hh := ih (state.advance stop p j) hn'
          simpa [hc.symm,ht,EagerState.advance,p] using hh
      · simp [eagerForward,exactForward,he,hn]

theorem eagerForward_work (ordinary spare : Finset (Fin n)) (stop fuel : ℕ)
    (state result : EagerState n K)
    (h : eagerForward ordinary spare stop fuel state = some result) :
    result.work ≤ state.work+fuel*(2*n*(1+2*n)) := by
  induction fuel generalizing state with
  | zero =>
    by_cases he : state.chosen.length = stop
    · simp [eagerForward,he] at h
      subst result
      simp
    · simp [eagerForward,he] at h
  | succ fuel ih =>
    rw [eagerForward] at h
    by_cases he : state.chosen.length = stop
    · simp [he] at h
      subst result
      omega
    · rw [if_neg he] at h
      split_ifs at h with hn
      · let p : Fin n := ⟨state.chosen.length,hn⟩
        cases ht : chooseForward ordinary spare state.chosen (eagerEligible state p) with
        | none => simp [p,ht] at h
        | some j =>
          have hh := ih (state.advance stop p j) (by simpa only [p,ht,Option.some_bind] using h)
          have hc := Finset.card_le_univ (nextLiveRows state stop)
          have hcost := Nat.mul_le_mul_right (1+2*n) (Nat.mul_le_mul_left 2 (by simpa using hc))
          unfold EagerState.advance eagerPivotCost at hh
          rw [Nat.succ_mul]
          omega
      · contradiction

end
end BasisExchange.RB
