import RB_RandomBases.Proofs.MainAssembly

namespace BasisExchange.RB

open Set
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] {n : ℕ}

def completeScheme (d : ℕ) (S : ReserveScheme n d K) (P : Sample n K) :
    Option (Equiv.Perm (Fin n)) := by
  if hg : P ∈ S.good then
    let L := S.chosen P hg
    have hk : 4*d ≤ n := by
      simpa using Fintype.card_le_of_injective L.protected L.protected.injective
    let call := matrixOrdinaryPhase P L.ordinary L.spare (L.ordinary.card+L.spare.card) []
    exact match hc : call with
    | none => none
    | some c => some ((complete_after_ordinary P L hk (S.copy P hg) (S.coversCopy P hg) hc).choose)
  else exact none

theorem completeScheme_sound (d : ℕ) (S : ReserveScheme n d K) (P : Sample n K)
    (o : Equiv.Perm (Fin n)) (ho : completeScheme d S P = some o) :
    FullSerialCuts P o := by
  unfold completeScheme at ho
  split_ifs at ho with hg
  · split at ho
    · contradiction
    · cases ho
      exact (complete_after_ordinary _ _ _ _ _ ‹_›).choose_spec
  · contradiction

theorem completeScheme_none_of_good (d : ℕ) (S : ReserveScheme n d K) (P : Sample n K)
    (hg : P ∈ S.good) :
    completeScheme d S P = none ↔
      P ∈ executionFails (K := K) (S.chosen P hg).ordinary (S.chosen P hg).spare := by
  simp only [completeScheme,dif_pos hg,executionFails,Finset.mem_filter,
    Finset.mem_univ,true_and]
  split <;> simp_all

theorem reserve_conditional_ordinary_bound (q d : ℕ)
    (hq : 2 ≤ q) (hscale : q^(10*d) ≤ n) (hField : Fintype.card K = q)
    (V : Fin (4*d) → Rows (Fin d) K) (hV : Intersecting (reserveCheck V))
    (hGood : (makeReserveScheme q d hq hscale V hV).good.Nonempty) :
    let S := makeReserveScheme q d hq hscale V hV
    let fail := (Finset.univ : Finset (Sample n K)).filter (fun p => completeScheme d S p = none)
    ((S.good ∩ fail).card : ℝ)/S.good.card ≤ 1000*(d+1)*(rho q)^(d+1) := by
  let S := makeReserveScheme q d hq hscale V hV
  obtain ⟨P,hP⟩ := hGood
  have hk : 4*d ≤ n := by
    simpa using Fintype.card_le_of_injective (S.chosen P hP).protected (S.chosen P hP).protected.injective
  let observe := bottomObservation (K := K) hk
  let fail := (Finset.univ : Finset (Sample n K)).filter (fun p => completeScheme d S p = none)
  apply uniform_fiber_failure_bound S.good fail observe _ _ hGood
  intro o ho
  obtain ⟨P₀,hP₀,he⟩ := Finset.mem_image.mp ho
  let L := S.chosen P₀ hP₀
  let F := executionFiber (lastRowSet hk) 0 P₀
  have hF : revealFiber S.good observe o = F := by
    ext P
    simp only [revealFiber,F,executionFiber,Finset.mem_filter,Finset.mem_univ,true_and,
      ← he]
    constructor
    · exact fun h => (bottomObservation_eq_iff hk P₀ P).mp h.2.symm
    · intro h
      have he' := reserveScheme_stable q d hq hscale V hV P₀ P hk h
      exact ⟨he'.1.mp hP₀,((bottomObservation_eq_iff hk P₀ P).mpr h).symm⟩
  have hf : F ∩ fail = F ∩ executionFails (K := K) L.ordinary L.spare := by
    ext P
    by_cases hP : P ∈ F
    · have hSeen := (Finset.mem_filter.mp hP).2
      have hSt := reserveScheme_stable q d hq hscale V hV P₀ P hk hSeen
      have hg : P ∈ S.good := hSt.1.mp hP₀
      have he' : S.chosen P hg = L := (hSt.2 hP₀ hg).symm
      simp [fail,hP,completeScheme_none_of_good d S P hg,he']
    · simp [hP]
  rw [hF,hf]
  have hh := ordinary_phase_conditional_bound L hk P₀ (S.protectedGood P₀ hP₀)
    (by rwa [hField])
  simpa [L,S.spareSize P₀ hP₀,hField,F] using hh

private theorem prescribed_reserve_exists (d : ℕ) :
    ∃ V : Fin (4*d) → Rows (Fin d) K, Intersecting (reserveCheck V) := by
  by_cases hd : d = 0
  · subst d
    refine ⟨fun _ => 0,?_⟩
    intro a b ha hb hna hnb
    exact (hna (funext (fun i => Fin.elim0 (by simpa using i : Fin 0)))).elim
  · have hCard : 0 < Fintype.card (Fin d) := by simpa using Nat.pos_of_ne_zero hd
    obtain ⟨V,hV⟩ := systematic_reserve (K := K) (I := Fin d) hCard
    simpa only [Fintype.card_fin] using ⟨V,reserveCheck_intersecting V hV⟩

def chosenFieldReserve (d : ℕ) : Fin (4*d) → Rows (Fin d) K :=
  (prescribed_reserve_exists (K := K) d).choose

theorem chosenFieldReserve_intersecting (d : ℕ) :
    Intersecting (reserveCheck (chosenFieldReserve (K := K) d)) :=
  (prescribed_reserve_exists (K := K) d).choose_spec

def manuscriptSerialOrder (hn : 0 < n) (P : Sample n K) : Option (Equiv.Perm (Fin n)) :=
  let q := Fintype.card K
  let d := chosenReserve q n
  have hq : 2 ≤ q := Fintype.one_lt_card
  let S := makeReserveScheme q d hq (chosenReserve_bounds hq hn).1
    (chosenFieldReserve (K := K) d) (chosenFieldReserve_intersecting d)
  completeScheme d S P

/-- Probability and validity of the full deterministic serial order
on uniform coordinate matrices. The absolute constant is independent
of the field. -/
theorem random_bases_full_serial (hn : 0 < n) :
    (∀ (P : Sample n K) o, manuscriptSerialOrder hn P = some o → FullSerialCuts P o) ∧
    uniformProbability (Sample n K) (fun P => manuscriptSerialOrder hn P = none) ≤
      (5001+1000/(10*Real.log 2))*(1+Real.log n)*targetRate n := by
  let q := Fintype.card K
  let d := chosenReserve q n
  have hq : 2 ≤ q := Fintype.one_lt_card
  let V := chosenFieldReserve (K := K) d
  have hV := chosenFieldReserve_intersecting (K := K) d
  have hscale := (chosenReserve_bounds hq hn).1
  let S := makeReserveScheme q d hq hscale V hV
  refine ⟨fun P o ho => completeScheme_sound d S P o ho,?_⟩
  rw [uniformProbability_filter]
  let fail := (Finset.univ : Finset (Sample n K)).filter (fun P => completeScheme d S P = none)
  letI : Nonempty (Sample n K) := ⟨⟨(1,1),by simp⟩⟩
  have h := uniform_main_rate hq hn S.good fail
    (reserveScheme_search_bound q d hq hscale rfl V hV)
    (fun hg => by
      have hh := reserve_conditional_ordinary_bound q d hq hscale rfl V hV hg
      rw [Finset.inter_comm]
      exact hh)
  exact h

end
end BasisExchange.RB
