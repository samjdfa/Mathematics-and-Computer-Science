import RB_RandomBases.Proofs.FinishCuts

namespace BasisExchange.RB

open Set
open scoped BigOperators Classical
noncomputable section

variable {K C : Type} [Field K] [Fintype K] [Fintype C] {n k : ℕ}

private theorem take_succ_partner {T : Type} (c : List T) (t : ℕ) (ht : t < c.length) :
    c.take (t+1) = c.take t ++ [c[t]] := by
  induction c generalizing t with
  | nil => simp at ht
  | cons a c ih =>
    cases t with
    | zero => simp
    | succ t =>
        simp [List.take_succ_cons,ih t (by simpa using ht),List.getElem_cons_succ]

theorem legalPrefix_selected_cuts {P : Sample n K} {c : List (Fin n)}
    (hc : LegalMatrixPrefix P c) (t : ℕ) (ht : t ≤ c.length) (hn : t ≤ n) :
    Function.Bijective (selectedRowMap P.val.1 (c.take t) (by simp [List.length_take,ht,hn])) ∧
    Function.Bijective (selectedRowMap P.val.2 (c.take t) (by simp [List.length_take,ht,hn])) := by
  cases t with
  | zero =>
    simp only [List.take_zero]
    exact ⟨Function.bijective_of_subsingleton_to_self _,Function.bijective_of_subsingleton_to_self _⟩
  | succ t =>
    have h₁ : t < c.length := by omega
    have helig := hc.2 t h₁
    rw [take_succ_partner c t h₁]
    exact (matrixEligible_iff_selected P (c.take t) c[t] (by
      rw [List.length_take,min_eq_left h₁.le]; omega)).mp helig

/-- Before the bottom suffix the forward cuts are exactly the cuts
already checked by the legal exchange prefix. -/
theorem orderCut_of_prefix {P : Sample n K} {c : List (Fin n)} (hc : LegalMatrixPrefix P c)
    (order : Equiv.Perm (Fin n)) (horder : ∀ i : Fin c.length, order ⟨i.val,by
      have := Fintype.card_le_of_injective (pickedColumns c hc.1) (pickedColumns c hc.1).injective
      simpa using (show i.val < n by simp at this; omega)⟩ = c.get i)
    (t : ℕ) (ht : t ≤ c.length) (hn : t ≤ n) : orderCut P order t hn := by
  let d := c.take t
  have hd : d.length = t := by simp [d,List.length_take,ht]
  have hD := legalPrefix_selected_cuts hc t ht hn
  let r := backwardRows (show d.length ≤ n by rwa [hd])
  let cols := r.trans order
  have hr i := backwardRows_top (show d.length ≤ n by rwa [hd]) i
  have hCols (i : Fin d.length) : cols (.inl i) = d.get i := by
    have hi : i.val < c.length := i.isLt.trans_le (by rw [hd]; exact ht)
    have he := horder ⟨i.val,hi⟩
    change order (r (.inl i)) = (c.take t).get i
    rw [hr]
    simpa [rowPrefix_left,List.getElem_take] using he
  have hmLeft : leadingMinor (exposeMatrix r cols P) =
      selectedRowMap P.val.1 d (by rwa [hd]) := by
    apply LinearMap.ext
    intro u
    exact (exposed_selected_maps P d _ r cols hr hCols u).1
  have hmRight : leadingMinor (swapFrame (exposeMatrix r cols P)) =
      selectedRowMap P.val.2 d (by rwa [hd]) := by
    apply LinearMap.ext
    intro u
    exact (exposed_selected_maps P d _ r cols hr hCols u).2
  have h : orderCut P order d.length (by rwa [hd]) := by
    change Function.Bijective (leadingMinor (exposeMatrix r cols P)) ∧
      Function.Bijective (leadingMinor (swapFrame (exposeMatrix r cols P)))
    rw [hmLeft,hmRight]
    exact hD
  exact hd ▸ h

theorem matrixOrdinaryPhase_prefix {P : Sample n K} (ordinary spare : Finset (Fin n))
    (fuel : ℕ) {c d : List (Fin n)} (hc : ActualPrefix P ordinary spare c)
    (h : matrixOrdinaryPhase P ordinary spare fuel c = some d) :
    ActualPrefix P ordinary spare d ∧ ordinary ⊆ d.toFinset := by
  induction fuel generalizing c with
  | zero =>
    by_cases hsub : ordinary ⊆ c.toFinset
    · simp only [matrixOrdinaryPhase,if_pos hsub,Option.some.injEq] at h
      exact ⟨h ▸ hc,h ▸ hsub⟩
    · simp [matrixOrdinaryPhase,hsub] at h
  | succ fuel ih =>
    rw [matrixOrdinaryPhase] at h
    cases ht : matrixOrdinaryTurn P c ordinary spare with
    | done =>
      simp only [ht,Option.some.injEq] at h
      have he : ordinary \ c.toFinset = ∅ := by
        by_contra hn
        exact ordinaryTurn_not_done _ _ _ (Finset.nonempty_iff_ne_empty.mpr hn) ht
      exact ⟨h ▸ hc,h ▸ Finset.sdiff_eq_empty_iff_subset.mp he⟩
    | failed => simp [ht] at h
    | useOrdinary j => exact ih (hc.ordinary ht) (by simpa only [ht] using h)
    | useSpare j => exact ih (hc.spare ht) (by simpa only [ht] using h)

theorem forward_after_ordinary (P : Sample n K) (L : ReserveLayout n k) (hk : k ≤ n)
    (copy : ActualReserve P hk C)
    (hcopy : ∀ j ∈ L.spare ∪ (Finset.univ.map L.protected), j ∈ range copy.labels)
    {c : List (Fin n)}
    (hOrd : matrixOrdinaryPhase P L.ordinary L.spare (L.ordinary.card+L.spare.card) [] = some c) :
    ∃ d, matrixReleasePhase P (n-k-c.length) c = some d ∧ d.length = n-k ∧
      LegalMatrixPrefix P d ∧ ∀ j ∉ d.toFinset, j ∈ range copy.labels := by
  obtain ⟨hp,ho⟩ := matrixOrdinaryPhase_prefix L.ordinary L.spare _ ActualPrefix.start hOrd
  have hc := hp.legal
  have ht := hp.within_middle L
  have hRem (j : Fin n) (hj : j ∉ c.toFinset) : j ∈ range copy.labels := by
    by_cases h : j ∈ range L.protected
    · obtain ⟨i,rfl⟩ := h
      exact hcopy _ (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    · have he := Finset.mem_union.mp (L.coversFree _ h)
      exact hcopy _ (Finset.mem_union_left _ (he.resolve_left (fun hn => hj (ho hn))))
  obtain ⟨ha,hb⟩ := hp.leading_invertible (by omega)

  exact actual_release_completes P hk copy c hc ht hRem ha hb

def releasedColumns (d : List (Fin n)) (hD : d.Nodup) (hN : d.length ≤ n) :
    Fin d.length ⊕ (Fin 0 ⊕ Fin (n-d.length)) ≃ Fin n :=
  let t := d.length
  let tail : Fin (n-t) ≃ unusedColumns d :=
    (finCongr (unusedList_length d hD).symm).trans (unusedListEquiv d)
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.emptySum _).trans tail)).trans (splitColumnsNoReserve d hD)

def finishReleased [DecidableEq K] (P : Sample n K) (d : List (Fin n)) :
    Option (Equiv.Perm (Fin n) × ℕ) :=
  if h : d.Nodup ∧ d.length ≤ n then finishSuffix P h.2 (releasedColumns d h.1 h.2) else none

theorem finishReleased_computes [DecidableEq K] (P : Sample n K) (hk : k ≤ n)
    (copy : ActualReserve P hk C) (d : List (Fin n)) (hd : d.length = n-k)
    (hld : LegalMatrixPrefix P d) (hrest : ∀ j ∉ d.toFinset, j ∈ range copy.labels) :
    ∃ (order : Equiv.Perm (Fin n)) (work : ℕ),
      finishReleased P d = some (order,work) ∧ FullSerialCuts P order ∧ work ≤ k^2+2*k^3 := by
  let t := d.length
  have htn : t ≤ n := by dsimp [t]; omega
  let r := backwardRows htn
  let cols := releasedColumns d hld.1 htn
  let F := exposeMatrix r cols P
  have hCols (i : Fin t) : cols (.inl i) = d.get i := rfl
  have hUnused (z : Fin (n-t)) : cols (.inr (.inr z)) ∉ d.toFinset := Subtype.property _
  have hcommon (u : Rows (Fin (n-t)) K) : (F.left (0,0,u)).2.2 = (F.right (0,0,u)).2.2 := by
    have he (i j : Fin (n-t)) : P.val.1 (r (.inr (.inr i))) (cols (.inr (.inr j))) =
        P.val.2 (r (.inr (.inr i))) (cols (.inr (.inr j))) := by
      obtain ⟨x,hx⟩ := hrest _ (hUnused j)
      let z : Fin k := ⟨k-1-i.val,by have := i.isLt; dsimp [t] at this; omega⟩
      have hz : r (.inr (.inr i)) = lastRows hk z := by
        apply Fin.ext
        rw [backwardRows_bottom]
        change n-1-i.val = n-k+(k-1-i.val)
        have := i.isLt
        dsimp [t] at this
        omega
      rw [hz,← hx,copy.equalLeft,copy.equalRight]
    have hl := congrArg (splitRows cols) (expose_left_bottom_eval r cols P u)
    have hr := congrArg (splitRows cols) (expose_right_bottom_eval r cols P u)
    rw [LinearEquiv.apply_symm_apply,map_sum] at hl hr
    simp only [map_smul] at hl hr
    funext j
    have h₁ := congrFun (congrArg (fun z : ExposureRows (Fin t) (Fin 0) (Fin (n-t)) K => z.2.2) hl) j
    have h₂ := congrFun (congrArg (fun z : ExposureRows (Fin t) (Fin 0) (Fin (n-t)) K => z.2.2) hr) j
    rw [h₁,h₂]
    simp [Finset.sum_apply,Pi.smul_apply,splitRows,he]
  have hCut : Function.Bijective (leadingMinor (swapFrame F)) := by
    have hh : leadingMinor (swapFrame F) = selectedRowMap P.val.2 d htn := by
      apply LinearMap.ext
      intro u
      exact (exposed_selected_maps P d htn r cols (backwardRows_top htn) hCols u).2
    rw [hh]
    have hn := (legalPrefix_selected_cuts hld d.length le_rfl htn).2
    simpa using hn

  obtain ⟨order,work,hfinishCode,hWork,hw,hfinish⟩ := finish_serial_suffix_computes P htn cols hCut hcommon
  have hK : n-t = k := by dsimp [t]; omega
  refine ⟨order,work,by simpa [finishReleased,show d.Nodup ∧ d.length ≤ n from ⟨hld.1,htn⟩,cols]
    using hfinishCode,?_,by simpa only [hK] using hWork⟩
  intro u hu
  by_cases hh : t ≤ u
  · exact hfinish u hu hh
  · apply orderCut_of_prefix hld order _ u (by dsimp [t] at hh; omega) hu
    intro i
    simpa [backwardRows_top,rowPrefix_left,hCols] using hw i

/-- An ordinary-phase success for a correctly reserved copy extends
to a full serial cut sequence on the original matrices. -/
theorem complete_after_ordinary (P : Sample n K) (L : ReserveLayout n k) (hk : k ≤ n)
    (copy : ActualReserve P hk C)
    (hcopy : ∀ j ∈ L.spare ∪ (Finset.univ.map L.protected), j ∈ range copy.labels)
    {c : List (Fin n)}
    (hOrd : matrixOrdinaryPhase P L.ordinary L.spare (L.ordinary.card+L.spare.card) [] = some c) :
    ∃ order : Equiv.Perm (Fin n), FullSerialCuts P order := by

  classical
  obtain ⟨d,_,hd,hld,hrest⟩ := forward_after_ordinary P L hk copy hcopy hOrd
  obtain ⟨order,_,_,ho,_⟩ := finishReleased_computes P hk copy d hd hld hrest
  exact ⟨order,ho⟩

end
end BasisExchange.RB
