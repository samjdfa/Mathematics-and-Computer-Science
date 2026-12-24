import RB_RandomBases.Proofs.OrdinaryPhaseBound
import RB_RandomBases.Proofs.OrdinaryGreedy
import RB_RandomBases.Proofs.ReserveFailure

namespace BasisExchange.RB

open Set
open scoped BigOperators Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] {n : ℕ}

/-- Stop once the requested prefix has been made, even if there are
still unused labels. Each requested trade uses the ordinary rule. -/
def greedyPrefix (P : Sample n K) : ℕ → List (Fin n) → Option (List (Fin n))
  | 0, c => some c
  | t+1, c => match matrixOrdinaryTurn P c Finset.univ ∅ with
    | .useOrdinary j => greedyPrefix P t (c ++ [j])
    | _ => none

theorem greedyPrefix_continuation {P : Sample n K} {c : List (Fin n)}
    (h : ActualPrefix P Finset.univ ∅ c) (t : ℕ) :
    greedyPrefix P (c.length+t) [] = greedyPrefix P t c := by
  induction h generalizing t with
  | start => rfl
  | @ordinary c j h ht ih =>
    rw [List.length_append,List.length_singleton,Nat.add_assoc,show 1+t = t+1 by omega,ih,greedyPrefix,ht]
  | @spare c j h ht ih =>
    exact (Finset.notMem_empty _ (Finset.mem_sdiff.mp (ordinaryTurn_spare ht).1).1).elim

theorem greedyPrefix_correct {P : Sample n K} {c C : List (Fin n)}
    (h : ActualPrefix P Finset.univ ∅ c) {t : ℕ} (hw : greedyPrefix P t c = some C) :
    ActualPrefix P Finset.univ ∅ C ∧ C.length = c.length+t := by
  induction t generalizing c with
  | zero =>
    have he := Option.some.inj hw
    subst C
    exact ⟨h,by simp⟩
  | succ t ih =>
    cases ht : matrixOrdinaryTurn P c Finset.univ ∅ with
    | useOrdinary j =>
      rw [greedyPrefix,ht] at hw
      obtain ⟨hC,hL⟩ := ih (h.ordinary ht) hw
      exact ⟨hC,by simpa [List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hL⟩
    | useSpare j => simp [greedyPrefix,ht] at hw
    | failed => simp [greedyPrefix,ht] at hw
    | done => simp [greedyPrefix,ht] at hw

private def noReserve : ReserveLayout n 0 where
  protected := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  ordinary := Finset.univ
  spare := ∅
  disjoint := Finset.disjoint_empty_right _
  excludesProtected := by rintro i _ ⟨j,_⟩; exact Fin.elim0 j
  coversFree := by simp

private theorem noReserve_good (P : Sample n K) : GoodProtected noReserve (Nat.zero_le n) P := by
  constructor <;> exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun x => ⟨x,Subsingleton.elim _ _⟩⟩

private theorem greedy_history_miss {m : ℕ}
    (h : ActualHistory Finset.univ ∅ (GoodProtected (K := K) noReserve (Nat.zero_le n)) (m+1) 0) :
    let F := executionFiber (lastRowSet (Nat.zero_le n)) h.chosen.length h.sample
    ((F.filter (fun P => ∀ j ∈ remainingLabels Finset.univ h.chosen,
      matrixEligible P h.chosen j = false)).card : ℝ)/F.card ≤ ordinaryMiss (Fintype.card K) (m+1) := by
  have he := h.prefix.remaining_sum (Finset.disjoint_empty_right _)
  rw [h.ordinaryCount,h.spareCount,Finset.card_univ,Fintype.card_fin,Finset.card_empty] at he
  have h₀ := reachable_ordinary_ceiling noReserve (Nat.zero_le n) h
    (remainingLabels Finset.univ h.chosen) Finset.subset_union_left
  rw [Nat.sub_zero,h.ordinaryCount,show n-h.chosen.length = m+1 by omega] at h₀
  exact h₀.trans (missCeiling_le_full _ _)

private def greedyExecution (K : Type*) [Field K] [Fintype K] (n : ℕ) :=
  concreteCountedExecution (K := K) (Finset.univ : Finset (Fin n)) ∅ (lastRowSet (Nat.zero_le n))
    (Finset.disjoint_empty_right _) (goodProtected_stable noReserve (Nat.zero_le n)) (rho (Fintype.card K))
    (fun s r h => by
      have hR : r = 0 := by simpa [remainingLabels] using h.spareCount.symm
      subst r
      have hm := greedy_history_miss h
      have hRange := ordinaryMiss_range (q := (Fintype.card K : ℝ))
        (by exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)) s
      exact ⟨hm.trans hRange.2,by simpa [remainingLabels] using hm.trans hRange.2⟩)

def prefixFailureBound (q : ℝ) (r m : ℕ) : ℝ :=
  1-∏ j ∈ Finset.range (m-r), (1-ordinaryMiss q (r+j+1))

private theorem prefixFailureBound_succ (q : ℝ) {r m : ℕ} (hr : r ≤ m) :
    prefixFailureBound q r (m+1) =
      ordinaryMiss q (m+1)+(1-ordinaryMiss q (m+1))*prefixFailureBound q r m := by
  rw [prefixFailureBound,prefixFailureBound,show m+1-r = m-r+1 by omega,Finset.prod_range_succ,
    show r+(m-r)+1 = m+1 by omega]
  ring

private theorem prefixFailureBound_range {q : ℝ} (hq : 2 ≤ q) (r m : ℕ) :
    0 ≤ prefixFailureBound q r m ∧ prefixFailureBound q r m ≤ 1 := by
  have hρ := rho_range hq
  have hf (j : ℕ) : 0 ≤ 1-ordinaryMiss q (r+j+1) ∧ 1-ordinaryMiss q (r+j+1) ≤ 1 := by
    obtain ⟨h₀,h₁⟩ := ordinaryMiss_range hq (r+j)
    exact ⟨by linarith only [h₁,pow_le_one₀ hρ.1 (hρ.2.trans (by norm_num)) (r+j+1)],by linarith⟩
  unfold prefixFailureBound
  exact ⟨sub_nonneg.mpr (Finset.prod_le_one (fun j _ => (hf j).1) (fun j _ => (hf j).2)),
    sub_le_self _ (Finset.prod_nonneg fun j _ => (hf j).1)⟩

private theorem greedy_prefix_count (r : ℕ) :
    ∀ m ≥ r, ∀ h : ActualHistory Finset.univ ∅
      (GoodProtected (K := K) (n := n) noReserve (Nat.zero_le n)) m 0,
      let F := (greedyExecution K n).fiber m 0 h
      let bad := (Finset.univ : Finset (Sample n K)).filter
        (fun P => greedyPrefix P (n-r) [] = none)
      ((F ∩ bad).card : ℝ)/F.card ≤ prefixFailureBound (Fintype.card K) r m := by
  let T := greedyExecution K n
  let q := (Fintype.card K : ℝ)
  have hq : 2 ≤ q := by dsimp [q]; exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  let bad := (Finset.univ : Finset (Sample n K)).filter (fun P => greedyPrefix P (n-r) [] = none)
  have hLocal (m : ℕ) (hm : r ≤ m) (h : ActualHistory Finset.univ ∅
      (GoodProtected (K := K) (n := n) noReserve (Nat.zero_le n)) m 0)
      (P : Sample n K) (hP : P ∈ T.fiber m 0 h) :
      P ∈ bad ↔ greedyPrefix P (m-r) h.chosen = none := by
    have he := h.prefix.remaining_sum (Finset.disjoint_empty_right _)
    rw [h.ordinaryCount,h.spareCount,Finset.card_univ,Fintype.card_fin,Finset.card_empty] at he
    have hSeen : RowsSeen (lastRowSet (Nat.zero_le n)) h.chosen.length h.sample P :=
      (Finset.mem_filter.mp hP).2
    simp [bad,show n-r = h.chosen.length+(m-r) by omega,(h.prefix.stable hSeen).greedyPrefix_continuation]
  intro m
  induction m with
  | zero =>
    intro hm h
    have hr : r = 0 := by omega
    have he : T.fiber 0 0 h ∩ bad = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro P hp
      have hh := (hLocal 0 hm h P (Finset.mem_inter.mp hp).1).mp (Finset.mem_inter.mp hp).2
      simp [greedyPrefix] at hh
    change (((T.fiber 0 0 h ∩ bad).card : ℝ) / _) ≤ prefixFailureBound q r 0
    simp [he,prefixFailureBound]
  | succ m ih =>
    intro hm h
    by_cases hr : r ≤ m
    · let D := T.splitNoSpare m h
      let C := T.noSpareChild m h
      have hBad : D.abort ⊆ bad := by
        intro P hP
        obtain ⟨hF,ht⟩ := Finset.mem_filter.mp hP
        apply (hLocal (m+1) hm h P hF).mpr
        rw [show m+1-r = m-r+1 by omega,greedyPrefix]
        rw [ht]
      have hAbort : (D.abort.card : ℝ)/D.parent.card ≤ ordinaryMiss q (m+1) := by
        have H := greedy_history_miss h
        have hO : (remainingLabels (Finset.univ : Finset (Fin n)) h.chosen).Nonempty :=
          Finset.card_pos.mp (by rw [h.ordinaryCount]; omega)
        simpa [D,T,greedyExecution,concreteCountedExecution,historySplit,abortEvent,matrixOrdinaryTurn,
          remainingLabels,ordinaryTurn_failed_iff,hO,q] using H
      have hPart := D.failure_partition bad hBad
      have hEmpty : D.spare = ∅ := T.emptySpare m h
      let B := revealBranches D.parent D.ordinary D.observe C
      let f (h' : ActualHistory Finset.univ ∅
          (GoodProtected (K := K) (n := n) noReserve (Nat.zero_le n)) m 0) :=
        ((T.fiber m 0 h' ∩ bad).card : ℝ)/(T.fiber m 0 h').card
      have hPart' := revealBranches_failure D.parent D.ordinary bad D.observe C f (fun o => by
        dsimp [f,C,D]
        rw [T.noSpareFiber])
      have hExp := B.expect_le f (prefixFailureBound q r m) (fun o => ih hr (C o))
      have hMass : B.mass+(D.abort.card : ℝ)/D.parent.card = 1 := by
        rw [B,revealBranches_mass]
        simpa [hEmpty] using D.total
      rw [hEmpty,Finset.empty_inter,Finset.card_empty,Nat.cast_zero,zero_div,add_zero,← hPart'] at hPart
      change (((T.fiber (m+1) 0 h ∩ bad).card : ℝ)/_) ≤ prefixFailureBound q r (m+1)
      rw [← T.parentNoSpare,hPart,prefixFailureBound_succ q hr]
      have hU := (prefixFailureBound_range hq r m).2
      have hGain := mul_le_mul_of_nonneg_right hAbort (sub_nonneg.mpr hU)
      have heMass : B.mass = 1-(D.abort.card : ℝ)/D.parent.card := by linarith only [hMass]
      rw [heMass] at hExp
      nlinarith only [hExp,hGain]
    · have he : m+1-r = 0 := by omega
      have hEmpty : T.fiber (m+1) 0 h ∩ bad = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro P hp
        have hh := (hLocal (m+1) hm h P (Finset.mem_inter.mp hp).1).mp (Finset.mem_inter.mp hp).2
        simp [he,greedyPrefix] at hh
      change (((T.fiber (m+1) 0 h ∩ bad).card : ℝ)/_) ≤ prefixFailureBound q r (m+1)
      simp [hEmpty,prefixFailureBound,he]

private theorem no_bottom_at_start (P : Sample n K) :
    executionFiber (lastRowSet (k := 0) (Nat.zero_le n)) 0 P = Finset.univ := by
  ext Q
  simp [executionFiber,RowsSeen,lastRowSet]

theorem random_greedy_prefix_product (P₀ : Sample n K) {r : ℕ} (hr : r ≤ n) :
    uniformProbability (Sample n K) (fun P => greedyPrefix P (n-r) [] = none) ≤
      prefixFailureBound (Fintype.card K) r n := by
  let h : ActualHistory Finset.univ ∅
      (GoodProtected (K := K) (n := n) noReserve (Nat.zero_le n)) n 0 :=
    ⟨P₀,noReserve_good P₀,[],ActualPrefix.start,by simp [remainingLabels],by simp [remainingLabels]⟩
  have hh := greedy_prefix_count r n hr h
  rw [uniformProbability_filter]
  simpa [greedyExecution,concreteCountedExecution,no_bottom_at_start,h] using hh

private theorem prefixFailureBound_le_sum {q : ℝ} (hq : 2 ≤ q) (r : ℕ) :
    ∀ m, prefixFailureBound q r m ≤ ∑ j ∈ Finset.range (m-r), ordinaryMiss q (r+j+1) := by
  intro m
  induction m with
  | zero => simp [prefixFailureBound]
  | succ m ih =>
    by_cases h : r ≤ m
    · rw [prefixFailureBound_succ q h,show m+1-r = m-r+1 by omega,Finset.sum_range_succ,
        show r+(m-r)+1 = m+1 by omega]
      have h₀ := (ordinaryMiss_range hq m).1
      have hB := (prefixFailureBound_range hq r m).1
      nlinarith only [ih,mul_nonneg h₀ hB]
    · have he : m+1-r = 0 := by omega
      simp [prefixFailureBound,he]

theorem random_greedy_prefix_failure (P₀ : Sample n K) {r : ℕ} (hr : r ≤ n) :
    uniformProbability (Sample n K) (fun P => greedyPrefix P (n-r) [] = none) ≤
      (∑ j ∈ Finset.range (n-r), ordinaryMiss (Fintype.card K) (r+j+1)) ∧
    uniformProbability (Sample n K) (fun P => greedyPrefix P (n-r) [] = none) ≤
      rho (Fintype.card K)^(r+1)/(1-rho (Fintype.card K)) := by
  have hq : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have h := (random_greedy_prefix_product P₀ hr).trans (prefixFailureBound_le_sum hq r n)
  exact ⟨h,h.trans (by simpa only [Nat.add_right_comm] using ordinary_failure_sum hq r (n-r))⟩

theorem random_greedy_full_success (P₀ : Sample n K) (hn : 0 < n) :
    1/8 < uniformProbability (Sample n K) (fun P => (greedyPrefix P n []).isSome) := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have h := random_greedy_prefix_product P₀ (Nat.zero_le n)
  rw [Nat.sub_zero] at h
  have hSum :
      uniformProbability (Sample n K) (fun P => (greedyPrefix P n []).isSome)+
        uniformProbability (Sample n K) (fun P => greedyPrefix P n [] = none) = 1 := by
    rw [uniformProbability_filter,uniformProbability_filter,← add_div,← Nat.cast_add]
    have he : ((Finset.univ : Finset (Sample n K)).filter
      (fun P => (greedyPrefix P n []).isSome)).card+
        ((Finset.univ : Finset (Sample n K)).filter (fun P => greedyPrefix P n [] = none)).card =
        Fintype.card (Sample n K) := by
      have he : (fun P : Sample n K => greedyPrefix P n [] = none) =
          (fun P => ¬ (greedyPrefix P n []).isSome) := by
        funext P
        cases greedyPrefix P n [] <;> simp
      rw [he,Finset.card_filter_add_card_filter_not,Finset.card_univ]
    rw [he,div_self]
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨P₀⟩))
  have hL := ordinary_success_product hq n
  simp [prefixFailureBound] at h
  linarith only [h,hL,hSum]

end
end BasisExchange.RB
