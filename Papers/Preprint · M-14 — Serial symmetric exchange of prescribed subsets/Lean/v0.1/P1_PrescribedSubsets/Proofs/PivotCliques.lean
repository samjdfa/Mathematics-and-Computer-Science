import P1_PrescribedSubsets.Proofs.CliqueEnumeration

namespace BasisExchange.P1.BinaryTypes

open Set

variable {E : Type} [Fintype E] {X : Set E} [DecidableEq (Pair X)]

private def nextCandidates (R : FiniteFamily X) (rest : Finset (Pair X)) (p : Pair X) :
    Finset (Pair X) := (rest.erase p).filter fun q => adjacent R p q = true

private def pivotChoices (R : FiniteFamily X) (rest : Finset (Pair X)) (a : Pair X) :
    Finset (Pair X) := rest.filter fun p => p = a ∨ adjacent R a p = false

/-- The pivot branching rule considers only the pivot itself and
its nonneighbors. The final maximality test also handles duplicates. -/
def pivotCliques (U : Finset (Pair X)) (R : FiniteFamily X) :
    ℕ → Finset (Pair X) → Finset (Pair X) → Finset (Finset (Pair X))
  | 0, C, _ => if maximalCheck U R C then {C} else ∅
  | k+1, C, rest =>
    match rest.toList.head? with
    | none => if maximalCheck U R C then {C} else ∅
    | some a => (pivotChoices R rest a).biUnion fun p =>
        if canInsert R C p then pivotCliques U R k (insert p C) (nextCandidates R rest p) else ∅

private theorem pivot_head_mem {rest : Finset (Pair X)} {a : Pair X}
    (h : rest.toList.head? = some a) : a ∈ rest := by
  apply Finset.mem_toList.mp
  cases hs : rest.toList with
  | nil => simp [hs] at h
  | cons p more =>
    simp only [hs,List.head?_cons,Option.some.injEq] at h
    rw [hs,← h]
    exact List.mem_cons_self

private theorem pivot_head_none {rest : Finset (Pair X)} (h : rest.toList.head? = none) :
    rest = ∅ := by
  cases hs : rest.toList with
  | nil =>
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hh := Finset.mem_toList.mpr hp
    simp [hs] at hh
  | cons p more => simp [hs] at h

theorem pivotCliques_sound (U : Finset (Pair X)) (R : FiniteFamily X)
    (k : ℕ) (C rest : Finset (Pair X)) (hC : C ⊆ U) (hc : cliqueFinite R C) (hr : rest ⊆ U)
    {D : Finset (Pair X)} (hD : D ∈ pivotCliques U R k C rest) :
    IsMaximalClique U R D := by
  have leaf (h : D ∈ (if maximalCheck U R C then ({C} : Finset _) else ∅)) :
      IsMaximalClique U R D := by
    by_cases hm : maximalCheck U R C = true
    · have he : D = C := by simpa [hm] using h
      subst D
      exact (maximalCheck_iff U R C hC hc).mp hm
    · simp [hm] at h
  induction k generalizing C rest with
  | zero => exact leaf hC hc hD
  | succ k ih =>
    rw [pivotCliques] at hD
    cases ha : rest.toList.head? with
    | none => exact leaf hC hc (by simpa [ha] using hD)
    | some a =>
      rw [ha] at hD
      obtain ⟨p,hp,h⟩ := Finset.mem_biUnion.mp hD
      have hp' := (Finset.mem_filter.mp hp).1
      by_cases hi : canInsert R C p = true
      · exact ih _ _ (Finset.insert_subset (hr hp') hC)
          ((cliqueFinite_insert_iff R C p).mpr ⟨hc,hi⟩)
          (fun q hq => hr (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1))
          (by simpa [hi] using h)
      · simp [hi] at h

theorem pivotCliques_complete (U : Finset (Pair X)) (R : FiniteFamily X)
    (k : ℕ) (C rest : Finset (Pair X)) (hk : rest.card ≤ k) (hU : rest ⊆ U)
    {D : Finset (Pair X)} (hD : IsMaximalClique U R D) (hCD : C ⊆ D)
    (hDR : D ⊆ C ∪ rest)
    (hpicked : ∀ a ∈ rest, a ∉ C ∧ canInsert R C a = true) :
    D ∈ pivotCliques U R k C rest := by
  have leaf (hCD : C ⊆ D) (h : D ⊆ C) :
      D ∈ (if maximalCheck U R C then ({C} : Finset _) else ∅) := by
    have he := Finset.Subset.antisymm h hCD
    subst D
    rw [if_pos ((maximalCheck_iff U R C hD.1 hD.2.1).mpr hD)]
    exact Finset.mem_singleton_self _
  induction k generalizing C rest with
  | zero =>
    have he : rest = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    exact leaf hCD (by simpa [he] using hDR)
  | succ k ih =>
    rw [pivotCliques]
    cases ha : rest.toList.head? with
    | none =>
      exact leaf hCD (by simpa [pivot_head_none ha] using hDR)
    | some a =>
      have har := pivot_head_mem ha
      have hChoice : ∃ p ∈ pivotChoices R rest a, p ∈ D := by
        by_cases had : a ∈ D
        · exact ⟨a,Finset.mem_filter.mpr ⟨har,Or.inl rfl⟩,had⟩
        · by_contra! hn
          have hCi := (hpicked a har).2
          have hCompat : canInsert R D a = true := by
            rw [canInsert,Bool.and_eq_true]
            refine ⟨(Bool.and_eq_true.mp hCi).1,?_⟩
            apply List.all_eq_true.mpr
            intro p hp
            apply Bool.eq_true_of_not_eq_false
            intro he
            have hpd := Finset.mem_toList.mp hp
            rcases Finset.mem_union.mp (hDR hpd) with hc | hpr
            · have haC := (List.all_eq_true.mp (Bool.and_eq_true.mp hCi).2) p
                (Finset.mem_toList.mpr hc)
              rw [he] at haC
              contradiction
            · exact hn p (Finset.mem_filter.mpr ⟨hpr,Or.inr he⟩) hpd
          have hsub : insert a D ⊆ U := Finset.insert_subset (hU har) hD.1
          have he := hD.2.2 (insert a D) hsub
            ((cliqueFinite_insert_iff R D a).mpr ⟨hD.2.1,hCompat⟩)
            (Finset.subset_insert _ _)
          exact had (he ▸ Finset.mem_insert_self _ _)
      obtain ⟨p,hp,hpD⟩ := hChoice
      have hpR := (Finset.mem_filter.mp hp).1
      have hpC := (hpicked p hpR).2
      apply Finset.mem_biUnion.mpr
      refine ⟨p,hp,?_⟩
      rw [if_pos hpC]
      apply ih _ _ ?_ ?_ (Finset.insert_subset hpD hCD)
      · have hcard := Finset.card_erase_of_mem hpR
        have hle := Finset.card_filter_le (s := rest.erase p) (p := fun q => adjacent R p q = true)
        change (nextCandidates R rest p).card ≤ k
        unfold nextCandidates
        omega
      · intro q hq
        exact hU (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
      · intro q hq
        rcases Finset.mem_union.mp (hDR hq) with hc | hr
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hc)
        · by_cases he : q = p
          · subst q
            exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨he,hr⟩,decide_eq_true_eq.mpr (hD.2.1 p hpD q hq)⟩)
      · intro q hq
        obtain ⟨he,hR⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hq).1
        have hN := (Finset.mem_filter.mp hq).2
        have ⟨hn,hqC⟩ := hpicked q hR
        refine ⟨fun h => (Finset.mem_insert.mp h).elim he hn,?_⟩
        unfold canInsert
        rw [Bool.and_eq_true]
        refine ⟨(Bool.and_eq_true.mp hqC).1,?_⟩
        apply List.all_eq_true.mpr
        intro z hz
        rcases Finset.mem_insert.mp (Finset.mem_toList.mp hz) with rfl | hz
        · unfold adjacent at hN ⊢
          have heq : insert q {p} = (insert p {q} : Finset (Pair X)) := by
            ext w
            simp [or_comm]
          rwa [heq]
        · exact (List.all_eq_true.mp (Bool.and_eq_true.mp hqC).2) z (Finset.mem_toList.mpr hz)

end BasisExchange.P1.BinaryTypes
