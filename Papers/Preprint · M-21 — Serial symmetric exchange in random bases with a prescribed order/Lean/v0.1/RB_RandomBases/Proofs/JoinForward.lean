import RB_RandomBases.Proofs.EagerExecution

namespace BasisExchange.RB

open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] {n : ℕ}

private theorem exhausted_turn (P : Sample n K) (ordinary spare : Finset (Fin n))
    (c : List (Fin n)) (h : ordinary ⊆ c.toFinset) :
    matrixOrdinaryTurn P c ordinary spare = .done := by
  simp [matrixOrdinaryTurn,ordinaryTurn,Finset.sdiff_eq_empty_iff_subset.mpr h]

private theorem done_exhausted (P : Sample n K) (ordinary spare : Finset (Fin n))
    (c : List (Fin n)) (h : matrixOrdinaryTurn P c ordinary spare = .done) :
    ordinary ⊆ c.toFinset := by
  by_contra hn
  have he : (ordinary \ c.toFinset).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (fun hh => hn (Finset.sdiff_eq_empty_iff_subset.mp hh))
  exact ordinaryTurn_not_done _ _ _ he h

theorem exactForward_release (P : Sample n K) (ordinary spare : Finset (Fin n))
    (stop fuel : ℕ) (hn : stop ≤ n) (c : List (Fin n))
    (h : ordinary ⊆ c.toFinset) (hf : c.length+fuel = stop) :
    exactForward P ordinary spare stop fuel c = matrixReleasePhase P fuel c := by
  induction fuel generalizing c with
  | zero =>
    have he : c.length = stop := by omega
    simp [exactForward,matrixReleasePhase,he]
  | succ fuel ih =>
    have ht : c.length ≠ stop := by omega
    have ht' : c.length < n := by omega
    have he := exhausted_turn P ordinary spare c h
    have hChoose : chooseForward ordinary spare c (matrixEligible P c) = matrixReleaseTurn P c := by
      change ordinaryTurn (remainingLabels ordinary c) (remainingLabels spare c) _ = .done at he
      simp only [chooseForward,he,matrixReleaseTurn]
    rw [exactForward,if_neg ht,if_pos ht',hChoose,matrixReleasePhase]
    congr 1
    funext j
    have h' : ordinary ⊆ (c ++ [j]).toFinset := by
      intro i hi
      simp [h hi]
    exact ih (c ++ [j]) h' (by simp; omega)

/-- Running both phases on the same residual arrays gives exactly the
ordinary choices and then the release choices on the original matrix. -/
theorem exactForward_eq_phases (P : Sample n K) (ordinary spare : Finset (Fin n))
    (stop fuel : ℕ) (hn : stop ≤ n) (hs : (ordinary ∪ spare).card = stop)
    (c : List (Fin n)) (hc : ActualPrefix P ordinary spare c) (hf : c.length+fuel = stop) :
    exactForward P ordinary spare stop fuel c =
      (matrixOrdinaryPhase P ordinary spare fuel c).bind
        (fun d => matrixReleasePhase P (stop-d.length) d) := by
  induction fuel generalizing c with
  | zero =>
    have ht : c.length = stop := by omega
    have he : c.toFinset = ordinary ∪ spare :=
      Finset.eq_of_subset_of_card_le hc.uses_allowed (by
        rw [List.toFinset_card_of_nodup hc.legal.1,ht,hs])
    have hsub : ordinary ⊆ c.toFinset := he.symm ▸ Finset.subset_union_left
    simp [exactForward,matrixOrdinaryPhase,matrixReleasePhase,hsub,ht]
  | succ fuel ih =>
    have ht : c.length ≠ stop := by omega
    have ht' : c.length < n := by omega
    cases he : matrixOrdinaryTurn P c ordinary spare with
    | done =>
      have hsub := done_exhausted P ordinary spare c he
      have hlen : stop-c.length = fuel+1 := by omega
      rw [exactForward_release P ordinary spare stop (fuel+1) hn c hsub hf]
      simp [matrixOrdinaryPhase,he,hlen]
    | failed =>
      have hChoose : chooseForward ordinary spare c (matrixEligible P c) = none := by
        change ordinaryTurn (remainingLabels ordinary c) (remainingLabels spare c) _ = .failed at he
        simp [chooseForward,he]
      simp [exactForward,matrixOrdinaryPhase,ht,ht',hChoose,he]
    | useOrdinary j =>
      have hChoose : chooseForward ordinary spare c (matrixEligible P c) = some j := by
        change ordinaryTurn (remainingLabels ordinary c) (remainingLabels spare c) _ = .useOrdinary j at he
        simp [chooseForward,he]
      simpa [exactForward,matrixOrdinaryPhase,ht,ht',hChoose,he] using
        ih (c ++ [j]) (hc.ordinary he) (by simp; omega)
    | useSpare j =>
      have hChoose : chooseForward ordinary spare c (matrixEligible P c) = some j := by
        change ordinaryTurn (remainingLabels ordinary c) (remainingLabels spare c) _ = .useSpare j at he
        simp [chooseForward,he]
      simpa [exactForward,matrixOrdinaryPhase,ht,ht',hChoose,he] using
        ih (c ++ [j]) (hc.spare he) (by simp; omega)

theorem ReserveLayout.middle_count {k : ℕ} (L : ReserveLayout n k) :
    L.ordinary.card+L.spare.card = n-k := by
  let protected := (Finset.univ : Finset (Fin k)).map L.protected
  have he : L.ordinary ∪ L.spare = Finset.univ \ protected := by
    ext j
    have hP : j ∈ protected ↔ j ∈ Set.range L.protected := by simp [protected,Set.mem_range]
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,hP]
    exact ⟨L.excludesProtected j,L.coversFree j⟩
  have hU := Finset.card_union_of_disjoint L.disjoint
  rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ _)] at hU
  simpa [protected] using hU.symm

theorem eagerForward_eq_phases [DecidableEq K] (P : Sample n K) {k : ℕ}
    (L : ReserveLayout n k) :
    (eagerForward L.ordinary L.spare (n-k) (n-k) (EagerState.initial P)).map EagerState.chosen =
      (matrixOrdinaryPhase P L.ordinary L.spare (L.ordinary.card+L.spare.card) []).bind
        (fun d => matrixReleasePhase P (n-k-d.length) d) := by
  rw [eagerForward_correct _ _ _ _ _ _ (EagerState.initial_valid P (n-k))]
  have hcount : (L.ordinary ∪ L.spare).card = n-k :=
    (Finset.card_union_of_disjoint L.disjoint).trans L.middle_count
  simpa [EagerState.initial,L.middle_count] using
    exactForward_eq_phases P L.ordinary L.spare (n-k) (n-k) (Nat.sub_le _ _) hcount []
      ActualPrefix.start (by simp)

end
end BasisExchange.RB
