import RB_RandomBases.Proofs.ReleaseBridge

namespace BasisExchange.RB

open Set
open scoped BigOperators Classical
noncomputable section

variable {K C : Type} [Field K] [Fintype K] [Fintype C] {n k : ℕ}

structure ActualReserve (P : Sample n K) (hk : k ≤ n) (C : Type) [Fintype C] where
  labels : C ↪ Fin n
  code : C → Rows (Fin k) K
  equalLeft : ∀ j z, P.val.1 (lastRows hk z) (labels j) = code j z
  equalRight : ∀ j z, P.val.2 (lastRows hk z) (labels j) = code j z
  intersecting : Intersecting (synthRows code)

def unusedColumns (c : List (Fin n)) := {j : Fin n // j ∉ c.toFinset}

def splitColumnsNoReserve (c : List (Fin n)) (hn : c.Nodup) :
    Fin c.length ⊕ unusedColumns c ≃ Fin n where
  toFun := Sum.elim (pickedColumns c hn) Subtype.val
  invFun j :=
    if h : j ∈ c.toFinset then .inl (positionIn j c (List.mem_toFinset.mp h))
    else .inr ⟨j,h⟩
  left_inv x := by
    rcases x with i | j
    · change (if h : c.get i ∈ c.toFinset then
        Sum.inl (positionIn (c.get i) c (List.mem_toFinset.mp h)) else Sum.inr ⟨c.get i,h⟩) =
        Sum.inl i
      rw [dif_pos (List.mem_toFinset.mpr (List.get_mem c i))]
      exact congrArg Sum.inl ((List.nodup_iff_injective_get.mp hn) (get_positionIn _ _ _))
    · simp [j.property]
  right_inv j := by
    split_ifs
    · exact get_positionIn _ _ _
    · rfl

def unusedList (c : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun j => decide (j ∉ c.toFinset))

theorem mem_unusedList {c : List (Fin n)} {j : Fin n} : j ∈ unusedList c ↔ j ∉ c.toFinset := by
  simp [unusedList]

def unusedListEquiv (c : List (Fin n)) : Fin (unusedList c).length ≃ unusedColumns c where
  toFun i := ⟨(unusedList c).get i,mem_unusedList.mp (List.get_mem _ _)⟩
  invFun j := positionIn j.val (unusedList c) (mem_unusedList.mpr j.property)
  left_inv i := by
    have h : (unusedList c).Nodup := List.Nodup.filter _ (List.nodup_finRange _)
    exact (List.nodup_iff_injective_get.mp h) (get_positionIn _ _ _)
  right_inv j := Subtype.ext (get_positionIn _ _ _)

theorem unusedList_length (c : List (Fin n)) (hc : c.Nodup) :
    (unusedList c).length = n-c.length := by
  have h := Fintype.card_congr
    ((Equiv.sumCongr (Equiv.refl (Fin c.length)) (unusedListEquiv c)).trans
      (splitColumnsNoReserve c hc))
  simp only [Fintype.card_sum,Fintype.card_fin] at h
  omega

private def splitReleaseColumns (c : List (Fin n)) (hn : c.Nodup) (ht : c.length+k ≤ n) :
    Fin c.length ⊕ (Fin (n-c.length-k) ⊕ Fin k) ≃ Fin n := by
  have hr := Fintype.card_congr (splitColumnsNoReserve c hn)
  simp only [Fintype.card_sum,Fintype.card_fin] at hr
  have he : Fintype.card (unusedColumns c) = n-c.length := by omega
  let E := Fintype.equivFinOfCardEq he
  exact (Equiv.sumCongr (Equiv.refl _)
    (finSumFinEquiv.trans ((finCongr (by omega)).trans E.symm))).trans (splitColumnsNoReserve c hn)

private theorem releaseColumn_unused (c : List (Fin n)) (hn : c.Nodup)
    (ht : c.length+k ≤ n) (j : Fin (n-c.length-k) ⊕ Fin k) :
    splitReleaseColumns c hn ht (.inr j) ∉ c.toFinset := by
  change (splitColumnsNoReserve c hn _ : Fin n) ∉ _
  exact Subtype.property _

private def coordinateLift {J C : Type} [Fintype J] (j : J ↪ C) : Rows J K →ₗ[K] Rows C K := by
  let v (a : Rows J K) (i : C) := if h : i ∈ range j then a h.choose else 0
  refine {toFun := v,map_add' := ?_,map_smul' := ?_}
  · intro a b
    funext i
    by_cases h : i ∈ range j <;> simp [v,h]
  · intro c a
    funext i
    by_cases h : i ∈ range j <;> simp [v,h]

private theorem coordinateLift_at {J C : Type} [Fintype J] (j : J ↪ C) (a : Rows J K) (i : J) :
    coordinateLift j a (j i) = a i := by
  have h : j i ∈ range j := mem_range_self i
  simp only [coordinateLift,LinearMap.coe_mk,dif_pos h]
  rw [j.injective h.choose_spec]

private theorem coordinateLift_outside {J C : Type} [Fintype J] (j : J ↪ C) (a : Rows J K)
    (i : C) (hi : i ∉ range j) : coordinateLift j a i = 0 := by simp [coordinateLift,hi]

/-- With only labels in the copy remaining, the step-2 residuals
are constrained by a restriction of the one intersecting code. -/
theorem actual_release_step (P : Sample n K) (hk : k ≤ n)
    (copy : ActualReserve P hk C)
    (c : List (Fin n)) (hc : LegalMatrixPrefix P c) (ht : c.length+k < n)
    (hRemaining : ∀ j ∉ c.toFinset, j ∈ range copy.labels)
    (hCutP : Function.Bijective (selectedRowMap P.val.1 c (by omega)))
    (hCutQ : Function.Bijective (selectedRowMap P.val.2 c (by omega))) :
    ∃ j, matrixReleaseTurn P c = some j := by
  let I := Fin (n-c.length-k)
  let i : I := ⟨0,by omega⟩
  let rows := revBottomIndex (show c.length+k ≤ n by omega)
  let cols := splitReleaseColumns c hc.1 (show c.length+k ≤ n by omega)
  let F := exposeMatrix rows cols P
  let A₁ := LinearEquiv.ofBijective (selectedRowMap P.val.1 c (by omega)) hCutP
  let A₂ := LinearEquiv.ofBijective (selectedRowMap P.val.2 c (by omega)) hCutQ
  have hRows j := revBottomIndex_top (show c.length+k ≤ n by omega) j
  have hCols (j : Fin c.length) : cols (.inl j) = c.get j := rfl
  have hi : rows (.inr (.inl i)) = stepRow c (by omega) :=
    revBottomIndex_next (show c.length+k ≤ n by omega) i.isLt
  have hl u : (F.left (u,0,0)).1 = A₁ u := (exposed_selected_maps P c _ rows cols hRows hCols u).1
  have hr u : (F.right (u,0,0)).1 = A₂ u := (exposed_selected_maps P c _ rows cols hRows hCols u).2
  have hex (j : I ⊕ Fin k) : ∃ a : C, copy.labels a = cols (.inr j) :=
    hRemaining _ (releaseColumn_unused c hc.1 _ j)
  let jMap : (I ⊕ Fin k) ↪ C :=
    ⟨fun j => (hex j).choose,fun j j' h =>
      Sum.inr.inj (cols.injective ((hex j).choose_spec.symm.trans
        ((congrArg copy.labels h).trans (hex j').choose_spec)))⟩
  have hmap (j : I ⊕ Fin k) : copy.labels (jMap j) = cols (.inr j) := (hex j).choose_spec
  have hQ (z : Fin k) (j : I ⊕ Fin k) :
      joinRemaining (F.right (0,0,unitRow z)).2 j = copy.code (jMap j) z := by
    have he := congrArg (splitRows cols) (expose_right_bottom_eval rows cols P (unitRow z))
    rw [LinearEquiv.apply_symm_apply] at he
    have hz : (∑ i : Fin k, (unitRow z) i • P.val.2 (rows (.inr (.inr i)))) =
        P.val.2 (rows (.inr (.inr z))) := by
      simp [unitRow,ite_smul]
    rw [hz] at he
    change F.right (0,0,unitRow z) = _ at he
    rw [he]
    have h' := copy.equalRight (jMap j) z
    rw [hmap] at h'
    cases j <;> simpa [joinRemaining,splitRows,rows,revBottomIndex_last] using h'
  have hP (z : Fin k) (j : I ⊕ Fin k) :
      joinRemaining (F.left (0,0,unitRow z)).2 j = copy.code (jMap j) z := by
    have he := congrArg (splitRows cols) (expose_left_bottom_eval rows cols P (unitRow z))
    rw [LinearEquiv.apply_symm_apply] at he
    have hz : (∑ i : Fin k, (unitRow z) i • P.val.1 (rows (.inr (.inr i)))) =
        P.val.1 (rows (.inr (.inr z))) := by
      simp [unitRow,ite_smul]
    rw [hz] at he
    change F.left (0,0,unitRow z) = _ at he
    rw [he]
    have h' := copy.equalLeft (jMap j) z
    rw [hmap] at h'
    cases j <;> simpa [joinRemaining,splitRows,rows,revBottomIndex_last] using h'
  have hBot (z : Fin k) : (F.left (0,0,unitRow z)).2 = (F.right (0,0,unitRow z)).2 := by
    apply Prod.ext
    · funext j
      exact (hP z (.inl j)).trans (hQ z (.inl j)).symm
    · funext j
      exact (hP z (.inr j)).trans (hQ z (.inr j)).symm
  let lift := coordinateLift jMap
  have hh : remainingBottom F = (synthRows copy.code).comp lift := by
    apply LinearMap.ext
    intro v
    funext z
    simp only [remainingBottom,rowFunctional_apply,LinearMap.pi_apply,LinearMap.comp_apply,
      synthRows_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hQ]
    calc
      _ = ∑ j : I ⊕ Fin k, lift v (jMap j)*copy.code (jMap j) z := by
        apply Finset.sum_congr rfl
        intro a _
        rw [coordinateLift_at jMap v a,mul_comm]
      _ = _ := by
        rw [← Finset.sum_map]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro a _ ha
        have hn : a ∉ range jMap := fun ⟨j,hj⟩ =>
          ha (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hj⟩)
        simp [lift,coordinateLift_outside jMap v a hn]
  have hCode : Intersecting (remainingBottom F) := by
    rw [hh]
    exact copy.intersecting.restrict jMap lift (coordinateLift_at jMap) (coordinateLift_outside jMap)
  exact releaseTurn_succeeds P c (by omega) rows cols hRows hCols i hi A₁ A₂ hl hr hBot hCode

theorem actual_release_completes (P : Sample n K) (hk : k ≤ n)
    (copy : ActualReserve P hk C)
    (c : List (Fin n)) (hc : LegalMatrixPrefix P c) (ht : c.length+k ≤ n)
    (hRemaining : ∀ j ∉ c.toFinset, j ∈ range copy.labels)
    (hCutP : Function.Bijective (selectedRowMap P.val.1 c (by omega)))
    (hCutQ : Function.Bijective (selectedRowMap P.val.2 c (by omega))) :
    ∃ full, matrixReleasePhase P (n-k-c.length) c = some full ∧
      full.length = n-k ∧ LegalMatrixPrefix P full ∧
      ∀ j ∉ full.toFinset, j ∈ range copy.labels := by
  induction h : n-k-c.length using Nat.strong_induction_on generalizing c with
  | h m ih =>
    cases m with
    | zero =>
      exact ⟨c,by rw [h,matrixReleasePhase],by omega,hc,hRemaining⟩
    | succ m =>
      have ht' : c.length+k < n := by omega
      obtain ⟨j,hj⟩ := actual_release_step P hk copy c hc ht' hRemaining hCutP hCutQ
      have hm := Finset.mem_filter.mp (firstLabel_mem hj)
      have hnew := legalMatrixPrefix_append hc (Finset.mem_sdiff.mp hm.1).2 hm.2
      obtain ⟨hl,hr⟩ := (matrixEligible_iff_selected P c j (by omega)).mp hm.2
      have he : n-k-(c++[j]).length = m := by simp; omega
      have hn : (c++[j]).length+k ≤ n := by simp; omega
      obtain ⟨full,hfull,hfl,hlegal,hrest⟩ := ih m (by omega) (c++[j]) hnew hn
        (fun j hj => hRemaining j (fun h => hj (by simp [h]))) hl hr he
      refine ⟨full,?_ ,hfl,hlegal,hrest⟩
      rw [h,matrixReleasePhase,hj]
      simpa only [Option.some_bind,he] using hfull

end
end BasisExchange.RB
