import RB_RandomBases.Proofs.OrdinaryExecution

namespace BasisExchange.RB

open Set
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [Fintype K] {n k : ℕ}

structure ReserveLayout (n k : ℕ) where
  protected : Fin k ↪ Fin n
  ordinary : Finset (Fin n)
  spare : Finset (Fin n)
  disjoint : Disjoint ordinary spare
  excludesProtected : ∀ i ∈ ordinary ∪ spare, i ∉ range protected
  coversFree : ∀ i ∉ range protected, i ∈ ordinary ∪ spare

def lastRows (hk : k ≤ n) : Fin k ↪ Fin n :=
  ⟨fun z => ⟨n-k+z.val,by have := z.isLt; omega⟩,
    fun a b he => Fin.ext (by have := congrArg Fin.val he; dsimp at this; omega)⟩

def lastRowSet (hk : k ≤ n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin k)).map (lastRows hk)

theorem mem_lastRowSet (hk : k ≤ n) (i : Fin n) :
    i ∈ lastRowSet hk ↔ n-k ≤ i.val := by
  constructor
  · intro hi
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hi
    change n-k ≤ n-k+z.val
    omega
  · intro hi
    let z : Fin k := ⟨i.val-(n-k),by have := i.isLt; omega⟩
    exact Finset.mem_map.mpr ⟨z,Finset.mem_univ _,Fin.ext (by dsimp [lastRows,z]; omega)⟩

def revBottomIndex {t : ℕ} (ht : t+k ≤ n) :
    Fin t ⊕ (Fin (n-t-k) ⊕ Fin k) ≃ Fin n :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

theorem revBottomIndex_top {t : ℕ} (ht : t+k ≤ n) (i : Fin t) :
    revBottomIndex ht (.inl i) = rowPrefixEquiv (by omega : t ≤ n) (.inl i) := Fin.ext rfl

theorem revBottomIndex_last {t : ℕ} (ht : t+k ≤ n) (z : Fin k) :
    revBottomIndex ht (.inr (.inr z)) = lastRows (by omega : k ≤ n) z := by
  apply Fin.ext
  change t+(n-t-k+z.val) = n-k+z.val
  omega

theorem revBottomIndex_next {t : ℕ} (ht : t+k ≤ n) (h : 0 < n-t-k) :
    revBottomIndex ht (.inr (.inl (⟨0,h⟩ : Fin (n-t-k)))) = ⟨t,by omega⟩ := by
  apply Fin.ext
  change t+0 = t
  omega

/-- Protected columns are disjoint from every successful ordinary
prefix. Enumerating their complement gives the concrete frame
coordinates, in the same first-block order as the algorithm. -/
def actualColumnPartition (L : ReserveLayout n k) {P : Sample n K} {c : List (Fin n)}
    (h : ActualPrefix P L.ordinary L.spare c) :
    Fin c.length ⊕ (Fin (n-c.length-k) ⊕ Fin k) ≃ Fin n := by
  let picked := pickedColumns c h.legal.1
  have hd : Disjoint (range picked) (range L.protected) := by
    rw [pickedColumns_range c h.legal.1]
    exact Set.disjoint_left.mpr (fun i hi hp => L.excludesProtected i (h.uses_allowed hi) hp)
  have hc := freeLabels_card picked L.protected hd
  simp only [Fintype.card_fin] at hc
  let e : Fin (n-c.length-k) ≃ FreeLabels picked L.protected :=
    (Fintype.equivFinOfCardEq hc).symm
  exact (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr e (Equiv.refl _))).trans
    (partitionLabels picked L.protected hd)

theorem actualColumnPartition_top (L : ReserveLayout n k) {P : Sample n K} {c : List (Fin n)}
    (h : ActualPrefix P L.ordinary L.spare c) (i : Fin c.length) :
    actualColumnPartition L h (.inl i) = c.get i := rfl

theorem actualColumnPartition_protected (L : ReserveLayout n k) {P : Sample n K} {c : List (Fin n)}
    (h : ActualPrefix P L.ordinary L.spare c) (i : Fin k) :
    actualColumnPartition L h (.inr (.inr i)) = L.protected i := rfl

theorem actualColumnPartition_free (L : ReserveLayout n k) {P : Sample n K} {c : List (Fin n)}
    (h : ActualPrefix P L.ordinary L.spare c) :
    range (fun i : Fin (n-c.length-k) => actualColumnPartition L h (.inr (.inl i))) =
      ↑(remainingLabels L.ordinary c ∪ remainingLabels L.spare c) := by
  let C := actualColumnPartition L h
  ext a
  constructor
  · rintro ⟨i,rfl⟩
    have hfree : C (.inr (.inl i)) ∉ range L.protected := by
      rintro ⟨j,hj⟩
      have he := C.injective ((actualColumnPartition_protected L h j).trans hj)
      contradiction
    have hnew : C (.inr (.inl i)) ∉ c.toFinset := by
      intro he
      rw [← pickedColumns_range c h.legal.1] at he
      obtain ⟨j,hj⟩ := he
      have hh := C.injective ((actualColumnPartition_top L h j).trans hj)
      contradiction
    rcases Finset.mem_union.mp (L.coversFree _ hfree) with he | he
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,hnew⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he,hnew⟩)
  · intro ha
    obtain ⟨b,rfl⟩ := C.surjective a
    have hm : C b ∈ L.ordinary ∪ L.spare ∧ C b ∉ c.toFinset := by
      rcases Finset.mem_union.mp ha with h' | h'
      · exact ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp h').1,(Finset.mem_sdiff.mp h').2⟩
      · exact ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp h').1,(Finset.mem_sdiff.mp h').2⟩
    rcases b with j | (i | z)
    · exact (hm.2 (by rw [actualColumnPartition_top]; exact List.mem_toFinset.mpr (List.get_mem _ _))).elim
    · exact ⟨i,rfl⟩
    · exact (L.excludesProtected _ hm.1 ⟨z,(actualColumnPartition_protected L h z).symm⟩).elim

theorem ActualPrefix.within_middle (L : ReserveLayout n k) {P : Sample n K} {c : List (Fin n)}
    (h : ActualPrefix P L.ordinary L.spare c) : c.length+k ≤ n := by
  have he := Fintype.card_congr (actualColumnPartition L h)
  simp only [Fintype.card_sum,Fintype.card_fin] at he
  omega

theorem ActualPrefix.leading_invertible {P : Sample n K}
    {ordinary spare : Finset (Fin n)} {c : List (Fin n)}
    (h : ActualPrefix P ordinary spare c) (hn : c.length ≤ n) :
    Function.Bijective (selectedRowMap P.val.1 c hn) ∧ Function.Bijective (selectedRowMap P.val.2 c hn) := by
  cases h with
  | start => exact ⟨Function.bijective_of_subsingleton_to_self _,Function.bijective_of_subsingleton_to_self _⟩
  | @ordinary c j hp hj =>
      have helig := (matrixOrdinaryTurn_uses_eligible P ordinary spare c j (Or.inl hj)).2
      exact (matrixEligible_iff_selected P c j (by simpa using hn)).mp helig
  | @spare c j hp hj =>
      have helig := (matrixOrdinaryTurn_uses_eligible P ordinary spare c j (Or.inr hj)).2
      exact (matrixEligible_iff_selected P c j (by simpa using hn)).mp helig

/-- The actual read-row event at every prefix is the exposed-block
fiber after partitioning the original row and column labels. -/
theorem actual_history_fiber (L : ReserveLayout n k) {P Q : Sample n K}
    {c : List (Fin n)} (h : ActualPrefix P L.ordinary L.spare c) :
    let ht := h.within_middle L
    let rows := revBottomIndex ht
    let cols := actualColumnPartition L h
    SameHistory (exposeMatrix rows cols P) (exposeMatrix rows cols Q) ↔
      RowsSeen (lastRowSet (by omega : k ≤ n)) c.length P Q := by
  dsimp only
  rw [sameHistory_iff_read_rows]
  constructor
  · rintro ⟨h₁,h₂⟩ i (hBottom | hPrefix)
    · let z : Fin k := ⟨i.val-(n-k),by have := i.isLt; have := (mem_lastRowSet _ _).mp hBottom; omega⟩
      have he : revBottomIndex (h.within_middle L) (.inr (.inr z)) = i := by
        rw [revBottomIndex_last]
        apply Fin.ext
        change n-k+(i.val-(n-k)) = i.val
        have := (mem_lastRowSet _ _).mp hBottom
        omega
      exact Prod.ext (he ▸ (h₂ z).1) (he ▸ (h₂ z).2)
    · let j : Fin c.length := ⟨i.val,hPrefix⟩
      have he : revBottomIndex (h.within_middle L) (.inl j) = i := by
        rw [revBottomIndex_top]; exact Fin.ext rfl
      exact Prod.ext (he ▸ (h₁ j).1) (he ▸ (h₁ j).2)
  · intro hread
    constructor
    · intro j
      have he := hread (revBottomIndex (h.within_middle L) (.inl j)) (Or.inr (by
        rw [revBottomIndex_top]
        exact j.isLt))
      exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
    · intro z
      have he := hread (revBottomIndex (h.within_middle L) (.inr (.inr z))) (Or.inl (by
        rw [revBottomIndex_last,mem_lastRowSet]
        change n-k ≤ n-k+z.val
        omega))
      exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

end
end BasisExchange.RB
