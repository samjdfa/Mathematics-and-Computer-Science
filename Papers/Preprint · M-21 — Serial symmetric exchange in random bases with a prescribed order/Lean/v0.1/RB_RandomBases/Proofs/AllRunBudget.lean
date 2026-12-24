import RB_RandomBases.Proofs.EncodedExchange

namespace BasisExchange.RB

open Fintype
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n k : ℕ}

structure Budgeted (A : Type) where
  result : Option A
  fieldBudget : ℕ

/-- Carry the charged work out of an ordinary abort as well as a
successful forward run. -/
def eagerForwardCharged (ordinary spare : Finset (Fin n)) (stop : ℕ) :
    ℕ → EagerState n K → Budgeted (EagerState n K)
  | 0, s => ⟨if s.chosen.length = stop then some s else none,s.work⟩
  | fuel+1, s =>
    if s.chosen.length = stop then ⟨some s,s.work⟩
    else if h : s.chosen.length < n then
      let p : Fin n := ⟨s.chosen.length,h⟩
      match chooseForward ordinary spare s.chosen (eagerEligible s p) with
      | none => ⟨none,s.work⟩
      | some j => eagerForwardCharged ordinary spare stop fuel (s.advance stop p j)
    else ⟨none,s.work⟩

theorem eagerForwardCharged_result (ordinary spare : Finset (Fin n)) (stop fuel : ℕ)
    (s : EagerState n K) :
    (eagerForwardCharged ordinary spare stop fuel s).result =
      eagerForward ordinary spare stop fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ f ih =>
    by_cases he : s.chosen.length = stop
    · simp [eagerForwardCharged,eagerForward,he]
    · by_cases hs : s.chosen.length < n
      · simp only [eagerForwardCharged,eagerForward,if_neg he,dif_pos hs]
        cases h : chooseForward ordinary spare s.chosen (eagerEligible s ⟨s.chosen.length,hs⟩)
        · rfl
        · exact ih _
      · simp [eagerForwardCharged,eagerForward,he,hs]

theorem eagerForwardCharged_bound (ordinary spare : Finset (Fin n)) (stop fuel : ℕ)
    (s : EagerState n K) :
    (eagerForwardCharged ordinary spare stop fuel s).fieldBudget ≤
      s.work+fuel*(2*n*(1+2*n)) := by
  induction fuel generalizing s with
  | zero => simp [eagerForwardCharged]
  | succ f ih =>
    by_cases he : s.chosen.length = stop
    · simp [eagerForwardCharged,he]
    · by_cases hs : s.chosen.length < n
      · let p : Fin n := ⟨s.chosen.length,hs⟩
        cases h : chooseForward ordinary spare s.chosen (eagerEligible s p) with
        | none => simp [eagerForwardCharged,he,hs,p,h]
        | some j =>
          have hh := ih (s.advance stop p j)
          have hc : (nextLiveRows s stop).card ≤ n := by
            simpa using Finset.card_le_univ (nextLiveRows s stop)
          have hStep := Nat.mul_le_mul_right (1+2*n) (Nat.mul_le_mul_left 2 hc)
          simp only [eagerForwardCharged,if_neg he,dif_pos hs,← p,h]
          simp only [EagerState.advance,eagerPivotCost] at hh
          rw [Nat.succ_mul]
          omega
      · simp [eagerForwardCharged,he,hs]

def threePhasesBudgeted (P : Sample n K) (L : ReserveLayout n k) :
    Budgeted (Equiv.Perm (Fin n) × ℕ) :=
  let out := eagerForwardCharged L.ordinary L.spare (n-k) (n-k) (EagerState.initial P)
  let result := out.result.bind fun s =>
    (finishReleased P s.chosen).map fun tail => (tail.1,s.work+tail.2)
  let suffixBudget := if out.result.isSome then k^2+2*k^3 else 0
  ⟨result,out.fieldBudget+suffixBudget⟩

theorem threePhasesBudgeted_result (P : Sample n K) (L : ReserveLayout n k) :
    (threePhasesBudgeted P L).result = costedThreePhases P L := by
  simp [threePhasesBudgeted,costedThreePhases,eagerForwardCharged_result,
    Option.bind_eq_bind,Option.map_eq_bind_pure]

theorem threePhasesBudgeted_bound (P : Sample n K) (L : ReserveLayout n k) :
    (threePhasesBudgeted P L).fieldBudget ≤ 2*n^2+4*n^3+(k^2+2*k^3) := by
  have h := eagerForwardCharged_bound L.ordinary L.spare (n-k) (n-k) (EagerState.initial P)
  have h' := Nat.mul_le_mul_right (2*n*(1+2*n)) (Nat.sub_le n k)
  have he : n*(2*n*(1+2*n)) = 2*n^2+4*n^3 := by ring
  rw [he] at h'
  have hσ (z : Bool) : (if z then k^2+2*k^3 else 0) ≤ k^2+2*k^3 := by cases z <;> simp
  simp only [EagerState.initial,zero_add] at h
  exact Nat.add_le_add (h.trans h') (hσ _)

def searchedSerialBudgeted (A : FieldEnumeration K) (hn : 0 < n) (P : Sample n K) :
    Budgeted (Equiv.Perm (Fin n) × ℕ) :=
  let q := card K
  let d := chosenReserve q n
  let V := computedReserve A d
  let group := reserveGroupLayout (n/2) (4*d+d)
  have hq : 2 ≤ q := one_lt_card
  have hk : 4*d ≤ n := (show 4*d ≤ 10*d by omega).trans
    (reserve_length_bound hq (chosenReserve_bounds hq hn).1)
  let reserve := (concreteReserve A d).work
  if h : groupFound (directSystematicWord V) (directGroupWord hk P group) = true then
    let r := threePhasesBudgeted P (reserveLayoutOfCopy (directReserve hk P group V h))
    ⟨r.result.map (fun z => (z.1,z.2+reserve)),r.fieldBudget+reserve⟩
  else ⟨none,reserve⟩

theorem searchedSerialBudgeted_result (A : FieldEnumeration K) (hn : 0 < n) (P : Sample n K) :
    (searchedSerialBudgeted A hn P).result = searchedSerial A hn P := by
  unfold searchedSerialBudgeted searchedSerial
  split_ifs <;> simp [threePhasesBudgeted_result]

theorem searchedSerialBudgeted_bound (A : FieldEnumeration K) (hn : 0 < n) (P : Sample n K) :
    (searchedSerialBudgeted A hn P).fieldBudget ≤ 17*n^3 := by
  let q := card K
  let d := chosenReserve q n
  have hq : 2 ≤ q := one_lt_card
  have hscale := (chosenReserve_bounds hq hn).1
  have hk : 4*d ≤ n := (show 4*d ≤ 10*d by omega).trans (reserve_length_bound hq hscale)
  have hd : d ≤ n := by omega
  have hp : q^(3*d) ≤ n :=
    (Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 3*d ≤ 10*d)).trans hscale
  have hR : (concreteReserve A d).work ≤ 8*n^3 := by
    calc
      _ ≤ 8*(4*d)*d*q^(3*d) := concreteReserve_cost A d
      _ ≤ 8*n*n*n := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hk) hd) hp
      _ = _ := by ring
  have hB := Nat.add_le_add (Nat.pow_le_pow_left hk 2)
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hk 3))
  have hS : n^2 ≤ n^3 := by
    simpa [pow_succ,mul_comm] using Nat.mul_le_mul_left (n^2) (Nat.succ_le_of_lt hn)
  unfold searchedSerialBudgeted
  split
  · rename_i h
    have hh := threePhasesBudgeted_bound P (reserveLayoutOfCopy
      (directReserve hk P (reserveGroupLayout (n/2) (4*d+d)) (computedReserve A d) h))
    change _ + (concreteReserve A d).work ≤ _
    omega
  · exact hR.trans (by omega)

def encodedExchangeBudgeted (A : FieldEnumeration K) (hn : 0 < n) (X Y : EncodedBasis K n) :
    Budgeted (Equiv.Perm (Fin n) × ℕ) := by
  match h : coordinateSetup (basisColumns X) (basisColumns Y) with
  | none => exact ⟨none,4*n+6*n^2+14*n^3⟩
  | some (B,w) =>
    let P : Sample n K := ⟨B,(coordinateSetup_agrees X Y h).1.symm ▸ (orderedBasisPairs X Y).property⟩
    let r := searchedSerialBudgeted A hn P
    exact ⟨r.result.map (fun r => (r.1,w+r.2)),w+r.fieldBudget⟩

/-- The field-operation guarantee holds for all ordered-basis inputs,
including a reserve miss or ordinary abort. -/
theorem encodedExchange_all_run_budget (A : FieldEnumeration K) (hn : 0 < n)
    (X Y : EncodedBasis K n) :
    (encodedExchangeBudgeted A hn X Y).result = encodedExchange A hn X Y ∧
      (encodedExchangeBudgeted A hn X Y).fieldBudget ≤ 41*n^3 := by
  obtain ⟨w,hw,hwBound⟩ := coordinateSetup_ordered X Y
  have h := searchedSerialBudgeted_bound A hn (orderedBasisPairs X Y)
  have hn2 : n^2 ≤ n^3 := by
    simpa [pow_succ,mul_comm] using Nat.mul_le_mul_left (n^2) (Nat.succ_le_of_lt hn)
  have hn1 : n ≤ n^2 := by
    simpa [pow_two,mul_comm] using Nat.mul_le_mul_left n (Nat.succ_le_of_lt hn)
  constructor
  · simp [encodedExchangeBudgeted,encodedExchange,hw,searchedSerialBudgeted_result]
  · simp only [encodedExchangeBudgeted,hw,Option.some.injEq,Prod.mk.injEq]
    omega

end
end BasisExchange.RB
