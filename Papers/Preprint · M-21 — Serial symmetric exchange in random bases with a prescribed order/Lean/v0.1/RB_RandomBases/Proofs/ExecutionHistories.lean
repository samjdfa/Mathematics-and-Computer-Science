import RB_RandomBases.Proofs.ConcreteMiss
import RB_RandomBases.Proofs.FiniteExecution

namespace BasisExchange.RB

open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] {n : ℕ}

abbrev Sample (n : ℕ) (K : Type) [Field K] := PairedMatrices (Fin n) K

private instance finiteSamples : Finite (Sample n K) := inferInstanceAs
  (Finite {p : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K // p.1*p.2.transpose = 1})

instance sampleFintype : Fintype (Sample n K) := Fintype.ofFinite _

def actualRead (P : Sample n K) (i : Fin n) : Rows (Fin n) K × Rows (Fin n) K :=
  (P.val.1 i,P.val.2 i)

def RowsSeen (bottom : Finset (Fin n)) (t : ℕ) (P Q : Sample n K) : Prop :=
  ∀ i : Fin n, i ∈ bottom ∨ i.val < t → actualRead P i = actualRead Q i

theorem rowsSeen_next {bottom : Finset (Fin n)} {t : ℕ} (ht : t < n)
    (P Q : Sample n K) :
    RowsSeen bottom (t+1) P Q ↔ RowsSeen bottom t P Q ∧
      actualRead P ⟨t,ht⟩ = actualRead Q ⟨t,ht⟩ := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (hi.imp_right (fun hh => by omega)),h ⟨t,ht⟩ (Or.inr (by omega))⟩
  · rintro ⟨h,he⟩ i (hi | hi)
    · exact h i (Or.inl hi)
    · by_cases hn : i.val < t
      · exact h i (Or.inr hn)
      · have hi' : i = ⟨t,ht⟩ := Fin.ext (by omega)
        exact hi'.symm ▸ he

inductive ActualPrefix (P : Sample n K) (ordinary spare : Finset (Fin n)) :
    List (Fin n) → Prop
  | start : ActualPrefix P ordinary spare []
  | ordinary {chosen j} : ActualPrefix P ordinary spare chosen →
      matrixOrdinaryTurn P chosen ordinary spare = .useOrdinary j →
      ActualPrefix P ordinary spare (chosen ++ [j])
  | spare {chosen j} : ActualPrefix P ordinary spare chosen →
      matrixOrdinaryTurn P chosen ordinary spare = .useSpare j →
      ActualPrefix P ordinary spare (chosen ++ [j])

theorem ActualPrefix.legal {P : Sample n K} {ordinary spare : Finset (Fin n)} {chosen : List (Fin n)}
    (h : ActualPrefix P ordinary spare chosen) : LegalMatrixPrefix P chosen := by
  induction h with
  | start => simp [LegalMatrixPrefix]
  | @ordinary chosen j h he ih =>
    obtain ⟨hj,hvalid⟩ := matrixOrdinaryTurn_uses_eligible P ordinary spare chosen j (Or.inl he)
    exact legalMatrixPrefix_append ih hj hvalid
  | @spare chosen j h he ih =>
    obtain ⟨hj,hvalid⟩ := matrixOrdinaryTurn_uses_eligible P ordinary spare chosen j (Or.inr he)
    exact legalMatrixPrefix_append ih hj hvalid

theorem ActualPrefix.uses_allowed {P : Sample n K} {ordinary spare : Finset (Fin n)} {chosen : List (Fin n)}
    (h : ActualPrefix P ordinary spare chosen) : chosen.toFinset ⊆ ordinary ∪ spare := by
  induction h with
  | start => simp
  | @ordinary c j h ht ih =>
    have hj := (Finset.mem_sdiff.mp (ordinaryTurn_ordinary ht).1).1
    simpa only [List.toFinset_append,List.toFinset_singleton] using
      Finset.union_subset ih (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hj))
  | @spare c j h ht ih =>
    have hj := (Finset.mem_sdiff.mp (ordinaryTurn_spare ht).1).1
    simpa only [List.toFinset_append,List.toFinset_singleton] using
      Finset.union_subset ih (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hj))

theorem ActualPrefix.stable {P Q : Sample n K} {ordinary spare bottom : Finset (Fin n)}
    {chosen : List (Fin n)} (h : ActualPrefix P ordinary spare chosen)
    (hread : RowsSeen bottom chosen.length P Q) : ActualPrefix Q ordinary spare chosen := by
  induction h with
  | start => exact ActualPrefix.start
  | @ordinary c j hp ht ih =>
    have hprev : RowsSeen bottom c.length P Q := fun i hi =>
      hread i (hi.imp_right (fun hi' => by simp; omega))
    have hc := matrixOrdinaryTurn_congr c ordinary spare (fun i hi => by
      have he := hread i (Or.inr (by simp; omega))
      exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩)
    exact (ih hprev).ordinary (hc.symm.trans ht)
  | @spare c j hp ht ih =>
    have hprev : RowsSeen bottom c.length P Q := fun i hi =>
      hread i (hi.imp_right (fun hi' => by simp; omega))
    have hc := matrixOrdinaryTurn_congr c ordinary spare (fun i hi => by
      have he := hread i (Or.inr (by simp; omega))
      exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩)
    exact (ih hprev).spare (hc.symm.trans ht)

def executionFiber (bottom : Finset (Fin n)) (t : ℕ) (P : Sample n K) : Finset (Sample n K) :=
  Finset.univ.filter (RowsSeen bottom t P)

theorem executionFiber_nonempty (bottom : Finset (Fin n)) (t : ℕ) (P : Sample n K) :
    (executionFiber bottom t P).Nonempty := ⟨P,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,fun i _ => rfl⟩⟩

theorem executionFiber_reveal (bottom : Finset (Fin n)) {t : ℕ} (ht : t < n)
    (P Q : Sample n K) (h : Q ∈ executionFiber bottom t P) :
    executionFiber bottom (t+1) Q =
      revealFiber (executionFiber bottom t P) (fun W => actualRead W ⟨t,ht⟩) (actualRead Q ⟨t,ht⟩) := by
  have hPQ := (Finset.mem_filter.mp h).2
  ext W
  simp only [executionFiber,revealFiber,Finset.mem_filter,Finset.mem_univ,true_and,rowsSeen_next ht]
  constructor
  · rintro ⟨hQW,hread⟩
    exact ⟨fun j hj => (hPQ j hj).trans (hQW j hj),hread.symm⟩
  · rintro ⟨hPW,hread⟩
    exact ⟨fun j hj => (hPQ j hj).symm.trans (hPW j hj),hread.symm⟩

/-- Restricting a reveal fiber to one transition event is redundant:
the decision is already a function of that row and the old history. -/
theorem executionFiber_transition_child
    (bottom ordinary spare : Finset (Fin n)) (chosen : List (Fin n)) (ht : chosen.length < n)
    (P Q : Sample n K) (hQ : Q ∈ executionFiber bottom chosen.length P)
    (event : OrdinaryTurn (Fin n) → Prop)
    (hEvent : event (matrixOrdinaryTurn Q chosen ordinary spare)) :
    executionFiber bottom (chosen.length+1) Q =
      revealFiber ((executionFiber bottom chosen.length P).filter
        (fun W => event (matrixOrdinaryTurn W chosen ordinary spare)))
        (fun W => actualRead W ⟨chosen.length,ht⟩) (actualRead Q ⟨chosen.length,ht⟩) := by
  rw [executionFiber_reveal bottom ht P Q hQ]
  ext W
  simp only [revealFiber,Finset.mem_filter]
  constructor
  · rintro ⟨hW,hrow⟩
    refine ⟨⟨hW,?_⟩,hrow⟩
    have hr := (rowsSeen_next ht Q W).mpr
      ⟨fun j hj => ((Finset.mem_filter.mp hQ).2 j hj).symm.trans
        ((Finset.mem_filter.mp hW).2 j hj),hrow.symm⟩
    have ht' := matrixOrdinaryTurn_congr chosen ordinary spare (fun i hi => by
      have he := hr i (Or.inr (by omega))
      exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩)
    exact ht' ▸ hEvent
  · rintro ⟨⟨hW,_⟩,hrow⟩
    exact ⟨hW,hrow⟩

end
end BasisExchange.RB
