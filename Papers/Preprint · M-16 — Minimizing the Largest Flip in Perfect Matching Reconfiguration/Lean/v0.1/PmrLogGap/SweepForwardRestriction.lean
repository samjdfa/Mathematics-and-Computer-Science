import PmrLogGap.SweepLiftTransition

open scoped BigOperators

namespace PmrLogGap.Boundary

variable {V E E' I : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
    [DecidableEq E'] [Fintype E'] [DecidableEq I] [Fintype I]

private theorem incident_split_finset {L : Type*} [DecidableEq L] [Fintype L]
    (l r : L → V) (A B : Finset L) (hD : Disjoint A B) (x : V) :
    (incident l r (A∪B) x).card=(incident l r A x).card+(incident l r B x).card := by
  classical
  have h : incident l r (A∪B) x=incident l r A x∪incident l r B x := by
    ext e
    simp [incident]
    tauto
  rw [h,Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun _ ha hb =>
    Finset.disjoint_left.mp hD (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1)

/-- Shorten a feasible old matching on the correctly guessed
suffix. At every retained vertex the exact coverage is the
same, including at crossing endpoints and deleted marks. -/
theorem restrict_feasible_suffix_matching
    (l r : E → V) (l' r' : E' → V) (f : E ↪ E') (hL : ∀ e, l' (f e)=l e)
    (hR : ∀ e, r' (f e)=r e) (kept : Finset V)
    (D : SuffixShortening (I := I) l r l' r' kept)
    (outside omitted : Finset E) (m : ∀ i, Fin (D.len i+1) → Bool)
    (hm : ∀ i, PathCover (m i))
    (hOut : ∀ i, Disjoint outside (D.original i).edges)
    (hOmit : ∀ i, Disjoint omitted (D.original i).edges)
    (hSep : Disjoint outside omitted)
    (hNew : ∀ i, Disjoint (outside.map f) (D.short i).edges)
    (hOmitKept : ∀ x∈kept, incident l r omitted x=∅)
    (d : V → Prop) [DecidablePred d]
    (hCover : CoversExactly l r d (outside∪omitted∪pathSelections l r Finset.univ D.len D.original m)) :
    ∃ m' : ∀ i, Fin (D.len i%2+1) → Bool,
      (∀ i, PathCover (m' i)) ∧
      (∀ i, m' i 0=m i 0 ∧ m' i (Fin.last (D.len i%2))=m i (Fin.last (D.len i))) ∧
      ∀ x∈kept, (incident l' r'
        (outside.map f∪pathSelections l' r' Finset.univ (fun i => D.len i%2) D.short m') x).card=
        if d x then 0 else 1 := by
  classical
  choose m' hm' h₀ h₁ using (fun i => (shortened_path_endpoints (D.len i) (m i 0)
    (m i (Fin.last (D.len i)))).mp ⟨m i,hm i,rfl,rfl⟩)
  refine ⟨m',hm',fun i => ⟨h₀ i,h₁ i⟩,?_⟩
  have hOld : Disjoint (outside∪omitted) (pathSelections l r Finset.univ D.len D.original m) := by
    apply Finset.disjoint_left.mpr
    intro e he hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    have hi' := (D.original i).chosen_subset_edges (m i) hi
    exact (Finset.mem_union.mp he).elim (fun he => Finset.disjoint_left.mp (hOut i) he hi')
      (fun he => Finset.disjoint_left.mp (hOmit i) he hi')
  have hShort : Disjoint (outside.map f) (pathSelections l' r' Finset.univ (fun i => D.len i%2) D.short m') := by
    apply Finset.disjoint_left.mpr
    intro e he hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact Finset.disjoint_left.mp (hNew i) he ((D.short i).chosen_subset_edges _ hi)
  have hDis : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint (fun i => (D.original i).edges) :=
    fun i _ j _ hij => suffix_paths_edges_disjoint l r _ _ _ _ (D.original_disjoint hij)
  have hDis' : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint (fun i => (D.short i).edges) :=
    fun i _ j _ hij => suffix_paths_edges_disjoint l' r' _ _ _ _
      ((D.original_disjoint hij).mono (fun x hx => ((D.retained i x).mp hx).2)
        (fun x hx => ((D.retained j x).mp hx).2))
  intro x hx
  rw [incident_split_finset l' r' _ _ hShort,incident_map_card l r l' r' f hL hR,
    pathSelections_incident_count l' r' _ _ D.short m' hDis']
  have hSum :
      (∑ i, (incident l' r' ((D.short i).chosen (m' i)) x).card)=
        ∑ i, (incident l r ((D.original i).chosen (m i)) x).card :=
    Finset.sum_congr rfl (fun i _ => (D.incident_eq_retained i (m i) (m' i) (hm i) (hm' i)
      (h₀ i).symm (h₁ i).symm hx).symm)
  rw [hSum,← pathSelections_incident_count l r _ _ D.original m hDis,
    ← add_zero ((incident l r outside x).card)]
  have hO := congrArg Finset.card (hOmitKept x hx)
  rw [Finset.card_empty] at hO
  rw [← hO,← incident_split_finset l r _ _ hSep,← incident_split_finset l r _ _ hOld]
  exact hCover x

/-- Edge-label transport keeps disagreement counts on every
charged vertex in the block when all its incident edges come
from the outside part. The artificial suffix labels are local
to the suffix and cannot contribute. -/
theorem disagreement_transport_no_artificial (l r : E → V) (l' r' : E' → V)
    (f : E ↪ E') (hL : ∀ e, l' (f e)=l e) (W : Finset V)
    (A B : Finset E) (M N : Finset E')
    (hM : ∀ e, l' e∈W → (e∈M ↔ e∈A.map f))
    (hN : ∀ e, l' e∈W → (e∈N ↔ e∈B.map f)) :
    disagreement l' W M N=disagreement l W A B := by
  classical
  ext x
  constructor
  · intro h
    obtain ⟨hx,e,he,hl⟩ := Finset.mem_filter.mp h
    obtain ⟨hn,hm⟩ := Finset.mem_sdiff.mp he
    have hW : l' e∈W := hl.symm ▸ hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp ((hN e hW).mp hn)
    have hOld : a∉A := fun ha => hm ((hM (f a) hW).mpr (Finset.mem_map.mpr ⟨a,ha,rfl⟩))
    exact Finset.mem_filter.mpr ⟨hx,a,Finset.mem_sdiff.mpr ⟨ha,hOld⟩,(hL a).symm.trans hl⟩
  · intro h
    obtain ⟨hx,a,ha,hl⟩ := Finset.mem_filter.mp h
    obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp ha
    have hEq : l' (f a)=x := (hL a).trans hl
    have hW : l' (f a)∈W := hEq.symm ▸ hx
    refine Finset.mem_filter.mpr ⟨hx,f a,Finset.mem_sdiff.mpr
      ⟨(hN (f a) hW).mpr (Finset.mem_map.mpr ⟨a,hb,rfl⟩),?_⟩,hEq⟩
    intro he
    obtain ⟨b,hb,he⟩ := Finset.mem_map.mp ((hM (f a) hW).mp he)
    exact hn (f.injective he ▸ hb)

end PmrLogGap.Boundary
