import PmrLogGap.SweepOmittedCoverage

namespace PmrLogGap.Boundary

variable {V E E' I : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
    [DecidableEq E'] [Fintype E'] [DecidableEq I] [Fintype I]

theorem incident_map_card (l r : E → V) (l' r' : E' → V) (f : E ↪ E')
    (hL : ∀ e, l' (f e)=l e) (hR : ∀ e, r' (f e)=r e) (A : Finset E) (x : V) :
    (incident l' r' (A.map f) x).card=(incident l r A x).card := by
  classical
  have h : incident l' r' (A.map f) x=(incident l r A x).map f := by
    ext e
    constructor
    · intro he
      obtain ⟨hm,ht⟩ := Finset.mem_filter.mp he
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hm
      exact Finset.mem_map.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,by simpa [Touches,hL,hR] using ht⟩,rfl⟩
    · intro he
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
      obtain ⟨ha,ht⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨a,ha,rfl⟩,by simpa [Touches,hL,hR] using ht⟩
  rw [h,Finset.card_map]

theorem incident_map_empty_iff (l r : E → V) (l' r' : E' → V) (f : E ↪ E')
    (hL : ∀ e, l' (f e)=l e) (hR : ∀ e, r' (f e)=r e) (A : Finset E) (x : V) :
    incident l' r' (A.map f) x=∅ ↔ incident l r A x=∅ := by
  rw [← Finset.card_eq_zero,← Finset.card_eq_zero,incident_map_card l r l' r' f hL hR]

/-- Extract the path masks from a recursive answer represented
by its original outside edges and the artificial edges it
picked. The original outside matching is embedded without
changing incidences at any kept vertex. -/
theorem lift_recursive_suffix_matching
    (l r : E → V) (l' r' : E' → V) (f : E ↪ E') (hL : ∀ e, l' (f e)=l e)
    (hR : ∀ e, r' (f e)=r e) (kept : Finset V)
    (D : SuffixShortening (I := I) l r l' r' kept)
    (returned : Finset E') (outside omitted : Finset E)
    (hOutside : returned∩Finset.univ.map f=outside.map f)
    (hAllowed : returned⊆Finset.univ.map f∪Finset.univ.biUnion (fun i => (D.short i).edges))
    (hNew : ∀ i, Disjoint (Finset.univ.map f) (D.short i).edges)
    (d : V → Prop) [DecidablePred d]
    (hMatch : ∀ x∈kept, (incident l' r' returned x).card=if d x then 0 else 1)
    (hInterior : ∀ i x, (D.short i).Interior x → ¬d x ∧ incident l r outside x=∅)
    (hOut : ∀ i, Disjoint outside (D.original i).edges)
    (hOmit : ∀ i, Disjoint omitted (D.original i).edges)
    (hSep : Disjoint outside omitted)
    (hGone : ∀ x∉kept, incident l r outside x=∅)
    (hOmittedKept : ∀ x∈kept, incident l r omitted x=∅)
    (hInside : ∀ x∉kept, (∃ i, (D.original i).Interior x) → ¬d x ∧ incident l r omitted x=∅)
    (hOther : ∀ x∉kept, (¬∃ i, (D.original i).Interior x) →
      (incident l r omitted x).card=if d x then 0 else 1) :
    ∃ m : ∀ i, Fin (D.len i+1) → Bool,
      (∀ i, PathCover (m i)) ∧
      CoversExactly l r d (outside∪omitted∪pathSelections l r Finset.univ D.len D.original m) := by
  classical
  have hD : Pairwise (fun i j => Disjoint (Set.range (D.short i).vertex) (Set.range (D.short j).vertex)) :=
    fun i j h => (D.original_disjoint h).mono (fun x hx => ((D.retained i x).mp hx).2)
      (fun x hx => ((D.retained j x).mp hx).2)
  have hSub : returned⊆outside.map f∪Finset.univ.biUnion (fun i => (D.short i).edges) := by
    intro e he
    rcases Finset.mem_union.mp (hAllowed he) with hl|hr
    · exact Finset.mem_union_left _ (hOutside ▸ Finset.mem_inter.mpr ⟨he,hl⟩)
    · exact Finset.mem_union_right _ hr
  have hRet : ∀ i x, (D.short i).Interior x → x∈kept := by
    intro i x hi
    exact ((D.retained i x).mp (((D.short i).range_iff x).mpr (Or.inr (Or.inr hi)))).1
  obtain ⟨hPart,hMasks⟩ := extract_short_path_covers l' r' _ D.short returned (outside.map f) hSub hD
    (fun i x hi => (incident_map_empty_iff l r l' r' f hL hR outside x).mpr (hInterior i x hi).2)
    (fun i x hi => by rw [hMatch x (hRet i x hi),if_neg (hInterior i x hi).1])
  have hInc : returned∩outside.map f=outside.map f := by
    apply Finset.inter_eq_right.mpr
    intro e he
    rw [← hOutside] at he
    exact (Finset.mem_inter.mp he).1
  rw [hInc] at hPart
  have hSep' (i : I) : Disjoint (outside.map f) (D.short i).edges :=
    (hNew i).mono_left (Finset.map_subset_map.mpr (Finset.subset_univ _))
  obtain ⟨m,hm,_,hCover⟩ := D.lift_coverage outside omitted (outside.map f) d
    (fun i => (D.short i).mask returned) hMasks hOut hOmit hSep' hSep
    (fun x _ => (incident_map_card l r l' r' f hL hR outside x).symm)
    (fun x h => by rw [← hPart]; exact hMatch x h)
    hGone hOmittedKept hInside hOther
  exact ⟨m,hm,hCover⟩

/-- If the processed prefix and the final-level vertices use
only the original partners, and the extended suffix does the
same, then the recursively charged block is the only source
of additive error in the original completed pair. -/
theorem sweep_block_cost_after_lifting
    (l r : E → V) (W P Z F : Finset V)
    (M N X Y : Finset E) (dM dN : V → Prop) [DecidablePred dM] [DecidablePred dN]
    (ε : ℚ) (hM : CoversExactly l r dM M) (hN : CoversExactly l r dN N)
    (hX : CoversExactly l r dM X) (hY : CoversExactly l r dN Y)
    (hLocal : ((disagreement l (W \ (P∪F∪Z)) X Y).card:ℚ) ≤
      (disagreement l (W \ (P∪F∪Z)) M N).card+ε)
    (hKeepX : ∀ e∈X, (l e∈P ∨ l e∈F ∨ l e∈Z) → e∈M∪N)
    (hKeepY : ∀ e∈Y, (l e∈P ∨ l e∈F ∨ l e∈Z) → e∈M∪N)
    (hShore : ∀ x∈W, ∀ e, r e≠x) (hCharge : ∀ x∈W, ¬dN x) :
    ((disagreement l W X Y).card:ℚ) ≤ (disagreement l W M N).card+ε := by
  apply extended_transition_cost l r W (W \ (P∪F∪Z)) Finset.sdiff_subset M N X Y dM dN ε
    hM hN hX hY hLocal _ _ hShore hCharge
  · intro e he h
    apply hKeepX e he
    simp only [Finset.mem_sdiff,Finset.mem_union] at h
    tauto
  · intro e he h
    apply hKeepY e he
    simp only [Finset.mem_sdiff,Finset.mem_union] at h
    tauto

end PmrLogGap.Boundary
