import RB_RandomBases.Proofs.ExecutableReserve
import RB_RandomBases.Proofs.JoinForward

namespace BasisExchange.RB

open Set
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n k d : ℕ}

def costedThreePhases (P : Sample n K) (L : ReserveLayout n k) :
    Option (Equiv.Perm (Fin n) × ℕ) := do
  let state ← eagerForward L.ordinary L.spare (n-k) (n-k) (EagerState.initial P)
  let tail ← finishReleased P state.chosen
  pure (tail.1,state.work + tail.2)

theorem costedThreePhases_computes (P : Sample n K) (L : ReserveLayout n k)
    (hk : k ≤ n) (copy : ActualReserve P hk C)
    (hcopy : ∀ j ∈ L.spare ∪ (Finset.univ.map L.protected), j ∈ range copy.labels) :
    (costedThreePhases P L = none ↔
      matrixOrdinaryPhase P L.ordinary L.spare (L.ordinary.card+L.spare.card) [] = none) ∧
    (∀ o work, costedThreePhases P L = some (o,work) →
      FullSerialCuts P o ∧ work ≤ 2*n^2+4*n^3+(k^2+2*k^3)) := by
  have hp := eagerForward_eq_phases P L
  let run := eagerForward L.ordinary L.spare (n-k) (n-k) (EagerState.initial P)
  change run.map EagerState.chosen = _ at hp
  cases hOrd : matrixOrdinaryPhase P L.ordinary L.spare (L.ordinary.card+L.spare.card) [] with
  | none =>
    have hr : run = none := by
      rw [hOrd] at hp
      cases run <;> simp_all
    simp [costedThreePhases,← run,hr,hOrd]
  | some c =>
    obtain ⟨prefix,hRelease,hLen,hLegal,hRest⟩ :=
      forward_after_ordinary P L hk copy hcopy hOrd
    rw [hOrd,Option.some_bind,hRelease] at hp
    obtain ⟨state,hRun,hChoose⟩ : ∃ s, run = some s ∧ s.chosen = prefix := by
      cases h : run with
      | none => simp [h] at hp
      | some s => exact ⟨s,rfl,by simpa [h] using hp⟩
    obtain ⟨order,work,hEnd,hCuts,hTail⟩ := finishReleased_computes P hk copy prefix hLen hLegal hRest
    have hAll : costedThreePhases P L = some (order,state.work+work) := by
      simp [costedThreePhases,← run,hRun,hChoose,hEnd]
    refine ⟨by simp [hOrd,hAll],?_⟩
    intro o w hw
    have hEq := Option.some.inj (hAll.symm.trans hw)
    have hFront := eagerForward_work L.ordinary L.spare (n-k) (n-k) (EagerState.initial P) state hRun
    have hN := Nat.mul_le_mul_right (2*n*(1+2*n)) (Nat.sub_le n k)
    have he : n*(2*n*(1+2*n)) = 2*n^2+4*n^3 := by ring
    rw [he] at hN
    exact ⟨(congrArg Prod.fst hEq) ▸ hCuts,by
      have h := congrArg Prod.snd hEq
      simp only [EagerState.initial,zero_add] at hFront
      omega⟩

def costedReserveScheme (S : ReserveScheme n d K) (P : Sample n K) :
    Option (Equiv.Perm (Fin n) × ℕ) :=
  if h : P ∈ S.good then costedThreePhases P (S.chosen P h) else none

theorem costedReserveScheme_equivalent (S : ReserveScheme n d K) (P : Sample n K) :
    (costedReserveScheme S P = none ↔ completeScheme d S P = none) ∧
    (∀ o work, costedReserveScheme S P = some (o,work) →
      FullSerialCuts P o ∧ work ≤ 2*n^2+4*n^3+((4*d)^2+2*(4*d)^3)) := by
  by_cases h : P ∈ S.good
  · let L := S.chosen P h
    have hk : 4*d ≤ n := by
      simpa using Fintype.card_le_of_injective L.protected L.protected.injective
    obtain ⟨hNone,hSome⟩ := costedThreePhases_computes P L hk (S.copy P h) (S.coversCopy P h)
    refine ⟨?_,fun o w hw => hSome o w (by simpa [costedReserveScheme,h,L] using hw)⟩
    rw [costedReserveScheme,dif_pos h,hNone,completeScheme_none_of_good d S P h]
    simp [executionFails,L]
  · simp [costedReserveScheme,completeScheme,h]

def computedSerial (A : FieldEnumeration K) (hn : 0 < n) (P : Sample n K) :
    Option (Equiv.Perm (Fin n) × ℕ) :=
  let q := card K
  let d := chosenReserve q n
  have hq : 2 ≤ q := one_lt_card
  let S := makeReserveScheme q d hq (chosenReserve_bounds hq hn).1
    (computedReserve A d) (computedReserve_intersecting A d)
  (costedReserveScheme S P).map (fun result => (result.1,result.2+(concreteReserve A d).work))

theorem computedSerial_valid_and_probable (A : FieldEnumeration K) (hn : 0 < n) :
    (∀ (P : Sample n K) o work, computedSerial A hn P = some (o,work) →
      FullSerialCuts P o ∧ work ≤ 17*n^3) ∧
    uniformProbability (Sample n K) (fun P => computedSerial A hn P = none) ≤
      (5001+1000/(10*Real.log 2))*(1+Real.log n)*targetRate n := by
  let q := card K
  let d := chosenReserve q n
  let V := computedReserve A d
  have hV := computedReserve_intersecting A d
  have hq : 2 ≤ q := one_lt_card
  have hscale := (chosenReserve_bounds hq hn).1
  let S := makeReserveScheme q d hq hscale V hV
  have hk : 4*d ≤ n := by
    have h₁ : 4*d ≤ 10*d+1 := by omega
    have h₂ : 10*d+1 ≤ 2^(10*d) := Nat.succ_le_of_lt (Nat.lt_two_pow _)
    exact h₁.trans (h₂.trans ((Nat.pow_le_pow_left hq _).trans hscale))
  have hd : d ≤ n := by omega
  have hPow : q^(3*d) ≤ n :=
    (Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 3*d ≤ 10*d)).trans hscale
  refine ⟨?_,?_⟩
  · intro P o work h
    cases hrun : costedReserveScheme S P with
    | none => simp [computedSerial,q,d,V,S,hrun] at h
    | some r =>
      have he : (r.1,r.2+(concreteReserve A d).work) = (o,work) := by
        simpa [computedSerial,q,d,V,S,hrun] using h
      obtain ⟨hcuts,hfield⟩ := (costedReserveScheme_equivalent S P).2 r.1 r.2
        (by simpa using hrun)
      refine ⟨(congrArg Prod.fst he) ▸ hcuts,?_⟩
      have hr := concreteReserve_cost A d
      have hR : (concreteReserve A d).work ≤ 8*n^3 := by
        calc
          _ ≤ 8*(4*d)*d*q^(3*d) := hr
          _ ≤ 8*n*n*n :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hk) hd) hPow
          _ = _ := by ring
      have hB : (4*d)^2+2*(4*d)^3 ≤ n^2+2*n^3 :=
        Nat.add_le_add (Nat.pow_le_pow_left hk _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _))
      have hs : n^2 ≤ n^3 := by
        have h := Nat.mul_le_mul_right (n^2) (Nat.succ_le_of_lt hn)
        simpa [pow_succ,mul_comm] using h
      have hh := congrArg Prod.snd he
      simp only [Prod.snd] at hh
      omega
  · have hEq (P : Sample n K) : computedSerial A hn P = none ↔ completeScheme d S P = none := by
      change (costedReserveScheme S P).map _ = none ↔ _
      rw [Option.map_eq_none_iff,(costedReserveScheme_equivalent S P).1]
    have he : (fun P : Sample n K => computedSerial A hn P = none) =
        (fun P : Sample n K => completeScheme d S P = none) := funext fun P => propext (hEq P)
    rw [he,uniformProbability_filter]
    let fail := (Finset.univ : Finset (Sample n K)).filter (fun P => completeScheme d S P = none)
    letI : Nonempty (Sample n K) := ⟨⟨(1,1),by simp⟩⟩
    exact uniform_main_rate hq hn S.good fail
      (reserveScheme_search_bound q d hq hscale rfl V hV)
      (fun hg => by
        have hh := reserve_conditional_ordinary_bound q d hq hscale rfl V hV hg
        rw [Finset.inter_comm]
        exact hh)

end
end BasisExchange.RB
