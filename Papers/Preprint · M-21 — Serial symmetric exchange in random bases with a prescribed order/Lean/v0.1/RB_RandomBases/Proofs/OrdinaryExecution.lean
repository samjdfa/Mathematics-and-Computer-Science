import RB_RandomBases.Proofs.ExecutionHistories
import RB_RandomBases.Proofs.ConcreteCopySearch

namespace BasisExchange.RB

open scoped Classical

noncomputable section

variable {K : Type} [Field K] [Fintype K] {n : ℕ}

def remainingLabels (S : Finset (Fin n)) (c : List (Fin n)) : Finset (Fin n) := S \ c.toFinset

private theorem remaining_append_mem (S : Finset (Fin n)) (c : List (Fin n)) (j : Fin n) :
    remainingLabels S (c ++ [j]) = (remainingLabels S c).erase j := by
  ext a
  simp only [remainingLabels,List.toFinset_append,List.toFinset_singleton,Finset.mem_sdiff,
    Finset.mem_union,Finset.mem_singleton,Finset.mem_erase,not_or]
  tauto

private theorem remaining_ordinary_update {P : Sample n K}
    {ordinary spare : Finset (Fin n)} (hd : Disjoint ordinary spare)
    {c : List (Fin n)} {j : Fin n}
    (h : matrixOrdinaryTurn P c ordinary spare = .useOrdinary j) :
    (remainingLabels ordinary (c ++ [j])).card+1 = (remainingLabels ordinary c).card ∧
      remainingLabels spare (c ++ [j]) = remainingLabels spare c := by
  have hj : j ∈ remainingLabels ordinary c := (ordinaryTurn_ordinary h).1
  have hns : j ∉ spare := fun hs => Finset.disjoint_left.mp hd (Finset.mem_sdiff.mp hj).1 hs
  have hs : j ∉ remainingLabels spare c := fun h => hns (Finset.mem_sdiff.mp h).1
  rw [remaining_append_mem,remaining_append_mem,Finset.erase_eq_of_not_mem hs,
    Finset.card_erase_of_mem hj]
  have hp := Finset.card_pos.mpr ⟨j,hj⟩
  exact ⟨by omega,rfl⟩

private theorem remaining_spare_update {P : Sample n K}
    {ordinary spare : Finset (Fin n)} (hd : Disjoint ordinary spare)
    {c : List (Fin n)} {j : Fin n}
    (h : matrixOrdinaryTurn P c ordinary spare = .useSpare j) :
    remainingLabels ordinary (c ++ [j]) = remainingLabels ordinary c ∧
      (remainingLabels spare (c ++ [j])).card+1 = (remainingLabels spare c).card := by
  have hj : j ∈ remainingLabels spare c := (ordinaryTurn_spare h).1
  have hns : j ∉ ordinary := fun ho => Finset.disjoint_left.mp hd ho (Finset.mem_sdiff.mp hj).1
  have hs : j ∉ remainingLabels ordinary c := fun h => hns (Finset.mem_sdiff.mp h).1
  rw [remaining_append_mem,remaining_append_mem,Finset.erase_eq_of_not_mem hs,
    Finset.card_erase_of_mem hj]
  have hp := Finset.card_pos.mpr ⟨j,hj⟩
  exact ⟨rfl,by omega⟩

theorem ActualPrefix.remaining_sum {P : Sample n K}
    {ordinary spare : Finset (Fin n)} (hd : Disjoint ordinary spare)
    {c : List (Fin n)} (h : ActualPrefix P ordinary spare c) :
    c.length+(remainingLabels ordinary c).card+(remainingLabels spare c).card =
      ordinary.card+spare.card := by
  induction h with
  | start => simp [remainingLabels]
  | @ordinary c j h ht ih =>
      obtain ⟨ho,hs⟩ := remaining_ordinary_update hd ht
      rw [hs,List.length_append,List.length_singleton]
      omega
  | @spare c j h ht ih =>
      obtain ⟨ho,hs⟩ := remaining_spare_update hd ht
      rw [ho,List.length_append,List.length_singleton]
      omega

theorem ActualPrefix.continuation {P : Sample n K}
    {ordinary spare : Finset (Fin n)} {c : List (Fin n)}
    (h : ActualPrefix P ordinary spare c) (k : ℕ) :
    matrixOrdinaryPhase P ordinary spare (c.length+k) [] =
      matrixOrdinaryPhase P ordinary spare k c := by
  induction h generalizing k with
  | start => rfl
  | @ordinary c j h ht ih =>
      rw [List.length_append,List.length_singleton,Nat.add_assoc,show 1+k = k+1 by omega,
        ih, matrixOrdinaryPhase,ht]
  | @spare c j h ht ih =>
      rw [List.length_append,List.length_singleton,Nat.add_assoc,show 1+k = k+1 by omega,
        ih, matrixOrdinaryPhase,ht]

structure ActualHistory (ordinary spare : Finset (Fin n))
    (allowed : Sample n K → Prop) (s r : ℕ) where
  sample : Sample n K
  permitted : allowed sample
  chosen : List (Fin n)
  prefix : ActualPrefix sample ordinary spare chosen
  ordinaryCount : (remainingLabels ordinary chosen).card = s
  spareCount : (remainingLabels spare chosen).card = r

variable (ordinary spare bottom : Finset (Fin n))
variable (hd : Disjoint ordinary spare)
variable {allowed : Sample n K → Prop}
variable (hkeep : ∀ P Q : Sample n K, allowed P → RowsSeen bottom 0 P Q → allowed Q)

private theorem history_next_row {s r : ℕ} (h : ActualHistory ordinary spare allowed (s+1) r) :
    h.chosen.length < n := by
  have hleft := h.prefix.remaining_sum hd
  have hc := Finset.card_le_univ (ordinary ∪ spare)
  rw [Finset.card_union_of_disjoint hd,Fintype.card_fin] at hc
  rw [h.ordinaryCount,h.spareCount] at hleft
  omega

def executionFails : Finset (Sample n K) :=
  Finset.univ.filter (fun P =>
    matrixOrdinaryPhase P ordinary spare (ordinary.card+spare.card) [] = none)

private theorem failure_at_history {s r : ℕ} (h : ActualHistory ordinary spare allowed s r)
    (P : Sample n K) (hP : P ∈ executionFiber bottom h.chosen.length h.sample) :
    P ∈ executionFails (K := K) ordinary spare ↔
      matrixOrdinaryPhase P ordinary spare (s+r) h.chosen = none := by
  have hp := h.prefix.stable (Finset.mem_filter.mp hP).2
  have hc := hp.remaining_sum hd
  rw [h.ordinaryCount,h.spareCount,add_assoc] at hc
  simp [executionFails,← hc,hp.continuation (s+r)]

def historySplit {s r : ℕ} (h : ActualHistory ordinary spare allowed (s+1) r) :
    ExecutionSplit (Sample n K) (Rows (Fin n) K × Rows (Fin n) K) := by
  let fiber := executionFiber bottom h.chosen.length h.sample
  let turn (P : Sample n K) := matrixOrdinaryTurn P h.chosen ordinary spare
  have hO : (remainingLabels ordinary h.chosen).Nonempty :=
    Finset.card_pos.mp (by rw [h.ordinaryCount]; omega)
  have hn (P : Sample n K) : turn P ≠ .done :=
    ordinaryTurn_not_done _ _ _ hO
  refine ⟨fiber,ordinaryEvent fiber turn,spareEvent fiber turn,abortEvent fiber turn,
    fun P => actualRead P ⟨h.chosen.length,history_next_row ordinary spare hd h⟩,
    executionFiber_nonempty _ _ _,?_ ,?_ ,?_⟩
  · ext P
    simp only [ordinaryEvent,spareEvent,abortEvent,Finset.mem_union,Finset.mem_filter]
    by_cases hP : P ∈ fiber
    · simp only [hP,true_and,iff_true]
      have he := hn P
      cases ht : turn P <;> simp_all [TurnOrdinary,TurnSpare]
    · simp [hP]
  · apply Finset.disjoint_left.mpr
    intro P h₁ h₂
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp h₁).2
    obtain ⟨k,hk⟩ := (Finset.mem_filter.mp h₂).2
    rw [hj] at hk
    contradiction
  · apply Finset.disjoint_left.mpr
    intro P h₁ h₂
    have hf := (Finset.mem_filter.mp h₂).2
    rcases Finset.mem_union.mp h₁ with h₁' | h₁'
    · obtain ⟨j,hj⟩ := (Finset.mem_filter.mp h₁').2
      rw [hf] at hj
      contradiction
    · obtain ⟨j,hj⟩ := (Finset.mem_filter.mp h₁').2
      rw [hf] at hj
      contradiction

private def ordinaryChildData {s r : ℕ} (h : ActualHistory ordinary spare allowed (s+1) r)
    (o : ((historySplit ordinary spare bottom hd h).ordinary.image
      (historySplit ordinary spare bottom hd h).observe : Finset _)) :
    ActualHistory ordinary spare allowed s r := by
  let S := historySplit ordinary spare bottom hd h
  let P := (Finset.mem_image.mp o.property).choose
  have hp := (Finset.mem_image.mp o.property).choose_spec.1
  have hp₁ : P ∈ executionFiber bottom h.chosen.length h.sample := (Finset.mem_filter.mp hp).1
  let hp₂ := (Finset.mem_filter.mp hp).2
  let j := hp₂.choose
  have hj : matrixOrdinaryTurn P h.chosen ordinary spare = .useOrdinary j := hp₂.choose_spec
  obtain ⟨ho,hs⟩ := remaining_ordinary_update hd hj
  have hz : RowsSeen bottom 0 h.sample P := fun i hi =>
    (Finset.mem_filter.mp hp₁).2 i (hi.imp_right (fun he => by omega))
  exact ⟨P,hkeep _ _ h.permitted hz,h.chosen ++ [j],
    (h.prefix.stable ((Finset.mem_filter.mp hp₁).2)).ordinary hj,
    by have := h.ordinaryCount; omega,by rw [hs,h.spareCount]⟩

private def spareChildData {s r : ℕ} (h : ActualHistory ordinary spare allowed (s+1) (r+1))
    (o : ((historySplit ordinary spare bottom hd h).spare.image
      (historySplit ordinary spare bottom hd h).observe : Finset _)) :
    ActualHistory ordinary spare allowed (s+1) r := by
  let P := (Finset.mem_image.mp o.property).choose
  have hp := (Finset.mem_image.mp o.property).choose_spec.1
  have hp₁ : P ∈ executionFiber bottom h.chosen.length h.sample := (Finset.mem_filter.mp hp).1
  let hp₂ := (Finset.mem_filter.mp hp).2
  let j := hp₂.choose
  have hj : matrixOrdinaryTurn P h.chosen ordinary spare = .useSpare j := hp₂.choose_spec
  obtain ⟨ho,hs⟩ := remaining_spare_update hd hj
  have hz : RowsSeen bottom 0 h.sample P := fun i hi =>
    (Finset.mem_filter.mp hp₁).2 i (hi.imp_right (fun he => by omega))
  exact ⟨P,hkeep _ _ h.permitted hz,h.chosen ++ [j],
    (h.prefix.stable ((Finset.mem_filter.mp hp₁).2)).spare hj,
    by rw [ho,h.ordinaryCount],by have := h.spareCount; omega⟩

/-- The ordinary execution induces the counted stopping process.
The only local inputs are the two concrete miss bounds for each
current matrix history, one on the ordinary labels and one on all
unprotected labels. -/
def concreteCountedExecution (ρ : ℝ)
    (hmiss : ∀ s r (h : ActualHistory ordinary spare allowed (s+1) r),
      let F := executionFiber bottom h.chosen.length h.sample
      let elig (P : Sample n K) := matrixEligible P h.chosen
      (((F.filter (fun P => ∀ j ∈ remainingLabels ordinary h.chosen, elig P j = false)).card : ℝ) /
        F.card ≤ ρ^(s+1)) ∧
      (((F.filter (fun P => ∀ j ∈ remainingLabels ordinary h.chosen ∪ remainingLabels spare h.chosen,
        elig P j = false)).card : ℝ) / F.card ≤ ρ^((s+1)+r))) :
    CountedExecution ρ (Sample n K) (Rows (Fin n) K × Rows (Fin n) K)
      (ActualHistory ordinary spare allowed) := by
  let S := historySplit ordinary spare bottom hd
  have abortSubset (s r : ℕ) (h : ActualHistory ordinary spare allowed (s+1) r) :
      (S h).abort ⊆ executionFails (K := K) ordinary spare := by
    intro P hP
    obtain ⟨hF,hAbort⟩ := Finset.mem_filter.mp hP
    apply (failure_at_history ordinary spare bottom hd h P hF).mpr
    rw [show s+1+r = (s+r)+1 by omega,matrixOrdinaryPhase]
    exact congrArg (fun t => match t with
      | .done => some h.chosen
      | .failed => none
      | .useOrdinary j | .useSpare j =>
          matrixOrdinaryPhase P ordinary spare (s+r) (h.chosen ++ [j])) hAbort
  have hm₁ (s r : ℕ) (h : ActualHistory ordinary spare allowed (s+1) r) :
      ((S h).spare.card : ℝ)/(S h).parent.card+
        ((S h).abort.card : ℝ)/(S h).parent.card ≤ ρ^(s+1) := by
    have hd' : Disjoint (S h).spare (S h).abort :=
      (S h).disjointAbort.mono_left Finset.subset_union_right
    rw [← add_div,← Nat.cast_add,← Finset.card_union_of_disjoint hd']
    have ho : (remainingLabels ordinary h.chosen).Nonempty :=
      Finset.card_pos.mp (by rw [h.ordinaryCount]; omega)
    have he : (S h).spare ∪ (S h).abort = (S h).parent.filter
        (fun P => ∀ j ∈ remainingLabels ordinary h.chosen, matrixEligible P h.chosen j = false) := by
      ext P
      simp [S,historySplit,spareEvent,abortEvent,← and_or_left,matrixOrdinaryTurn,remainingLabels,
        ordinaryTurn_miss_iff _ _ _ ho]
    rw [he]
    exact (hmiss s r h).1
  have hm₂ (s r : ℕ) (h : ActualHistory ordinary spare allowed (s+1) r) :
      ((S h).abort.card : ℝ)/(S h).parent.card ≤ ρ^((s+1)+r) := by
    have hnon : (remainingLabels ordinary h.chosen).Nonempty :=
      Finset.card_pos.mp (by rw [h.ordinaryCount]; omega)
    simpa [S,historySplit,abortEvent,matrixOrdinaryTurn,remainingLabels,ordinaryTurn_failed_iff,
      hnon] using (hmiss s r h).2
  have hChildO {s r : ℕ} (h : ActualHistory ordinary spare allowed (s+1) r)
      (o : ((S h).ordinary.image (S h).observe : Finset _)) :
      executionFiber bottom (ordinaryChildData ordinary spare bottom hd hkeep h o).chosen.length
        (ordinaryChildData ordinary spare bottom hd hkeep h o).sample =
      revealFiber (S h).ordinary (S h).observe o.val := by
    let M := (Finset.mem_image.mp o.property).choose
    have he := (Finset.mem_image.mp o.property).choose_spec
    rw [← he.2]
    exact (executionFiber_transition_child bottom ordinary spare h.chosen
      (history_next_row ordinary spare hd h) h.sample M TurnOrdinary
      (Finset.mem_filter.mp he.1).1 (Finset.mem_filter.mp he.1).2)
  have hChildS {s r : ℕ} (h : ActualHistory ordinary spare allowed (s+1) (r+1))
      (o : ((S h).spare.image (S h).observe : Finset _)) :
      executionFiber bottom (spareChildData ordinary spare bottom hd hkeep h o).chosen.length
        (spareChildData ordinary spare bottom hd hkeep h o).sample =
      revealFiber (S h).spare (S h).observe o.val := by
    let M := (Finset.mem_image.mp o.property).choose
    have he := (Finset.mem_image.mp o.property).choose_spec
    rw [← he.2]
    exact (executionFiber_transition_child bottom ordinary spare h.chosen
      (history_next_row ordinary spare hd h) h.sample M TurnSpare
      (Finset.mem_filter.mp he.1).1 (Finset.mem_filter.mp he.1).2)
  refine
    { fiber := fun _ _ h => executionFiber bottom h.chosen.length h.sample
      fails := executionFails ordinary spare
      finished := ?_
      splitNoSpare := fun _ h => S h
      splitSpare := fun _ _ h => S h
      parentNoSpare := fun _ _ => rfl
      parentSpare := fun _ _ _ => rfl
      emptySpare := ?_
      noSpareChild := fun _ h o => ordinaryChildData ordinary spare bottom hd hkeep h o
      ordinaryChild := fun _ _ h o => ordinaryChildData ordinary spare bottom hd hkeep h o
      spareChild := fun _ _ h o => spareChildData ordinary spare bottom hd hkeep h o
      noSpareFiber := fun _ h o => hChildO h o
      ordinaryFiber := fun _ _ h o => hChildO h o
      spareFiber := fun _ _ h o => hChildS h o
      abortNoSpare := fun s h => abortSubset s 0 h
      abortWithSpare := fun s r h => abortSubset s (r+1) h
      limitNoSpare := fun s h => by simpa using hm₂ s 0 h
      limitSpare := fun s r h => hm₁ s (r+1) h
      limitAbort := fun s r h => hm₂ s (r+1) h }
  · intro r h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro P hP
    obtain ⟨hF,hfail⟩ := Finset.mem_inter.mp hP
    have hh := (failure_at_history ordinary spare bottom hd h P hF).mp hfail
    have he : remainingLabels ordinary h.chosen = ∅ := Finset.card_eq_zero.mp h.ordinaryCount
    cases r with
    | zero =>
      have hs : ordinary ⊆ h.chosen.toFinset := Finset.sdiff_eq_empty_iff_subset.mp he
      simp [matrixOrdinaryPhase,hs] at hh
    | succ r => simp [matrixOrdinaryPhase,matrixOrdinaryTurn,ordinaryTurn,← remainingLabels,he] at hh
  · intro s h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro P hP
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hP).2
    have hs := Finset.card_eq_zero.mp h.spareCount
    have hm := (ordinaryTurn_spare hj).1
    rw [← remainingLabels,hs] at hm
    exact Finset.notMem_empty _ hm

end
end BasisExchange.RB
