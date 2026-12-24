import PmrLogGap.SweepCanonicalGuess
import PmrLogGap.SweepTransition

open scoped BigOperators

namespace PmrLogGap.Boundary

namespace SuffixPath

variable {E V : Type*} [DecidableEq E] [Fintype E] [DecidableEq V] {l r : E → V} {n : ℕ}

/-- An interior means an original path position strictly
between the two marked endpoints. -/
def Interior (P : SuffixPath l r n) (x : V) : Prop :=
  ∃ i : Fin (n+2), 0<i.val ∧ i.val<n+1 ∧ P.vertex i=x

theorem interior_degree (P : SuffixPath l r n) (m : Fin (n+1) → Bool) (hm : PathCover m)
    {x : V} (hx : P.Interior x) : (incident l r (P.chosen m) x).card=1 := by
  obtain ⟨j,h₀,h₁,rfl⟩ := hx
  let i : Fin n := ⟨j.val-1,by omega⟩
  have he : i.castSucc.succ=j := Fin.ext (by dsimp [i]; omega)
  rw [← he]
  exact P.incident_chosen_inside m hm i

theorem range_iff (P : SuffixPath l r n) (x : V) :
    x∈Set.range P.vertex ↔ x=P.vertex 0 ∨ x=P.vertex (Fin.last (n+1)) ∨ P.Interior x := by
  constructor
  · rintro ⟨j,rfl⟩
    by_cases h₀ : j.val=0
    · exact Or.inl (congrArg P.vertex (Fin.ext h₀))
    · by_cases h₁ : j.val=n+1
      · exact Or.inr (Or.inl (congrArg P.vertex (Fin.ext h₁)))
      · exact Or.inr (Or.inr ⟨j,by omega,by have := j.isLt; omega,rfl⟩)
  · rintro (rfl|rfl|⟨i,_,_,rfl⟩)
    all_goals exact ⟨_,rfl⟩

theorem interior_not_endpoint (P : SuffixPath l r n) {x : V} (h : P.Interior x) :
    x≠P.vertex 0 ∧ x≠P.vertex (Fin.last (n+1)) := by
  obtain ⟨i,hi,hj,rfl⟩ := h
  constructor <;> intro h
  · have he := congrArg Fin.val (P.vertex.injective h)
    change i.val=0 at he
    omega
  · have he := congrArg Fin.val (P.vertex.injective h)
    change i.val=n+1 at he
    omega

end SuffixPath

variable {E E' V I : Type*} [DecidableEq E] [Fintype E] [DecidableEq E'] [Fintype E']
    [DecidableEq V] [DecidableEq I] [Fintype I]

/-- The data of shortening each original path to one or two
edges, with genuine retained interiors. Paths are disjoint
by vertex, hence also by edge label. -/
structure SuffixShortening (l r : E → V) (l' r' : E' → V) (kept : Finset V) where
  len : I → ℕ
  original : ∀ i, SuffixPath l r (len i)
  short : ∀ i, SuffixPath l' r' (len i%2)
  first_eq : ∀ i, (original i).vertex 0=(short i).vertex 0
  last_eq : ∀ i, (original i).vertex (Fin.last (len i+1))=(short i).vertex (Fin.last (len i%2+1))
  retained : ∀ i x, x∈Set.range (short i).vertex ↔ x∈kept ∧ x∈Set.range (original i).vertex
  original_disjoint : Pairwise (fun i j => Disjoint (Set.range (original i).vertex) (Set.range (original j).vertex))

namespace SuffixShortening

variable {l r : E → V} {l' r' : E' → V} {kept : Finset V} (D : SuffixShortening (I := I) l r l' r' kept)

theorem interior_retained_iff {x : V} (hx : x∈kept) (i : I) :
    (D.original i).Interior x ↔ (D.short i).Interior x := by
  have hr := D.retained i x
  constructor
  · intro h
    have hnon := (D.original i).interior_not_endpoint h
    have hRange : x∈Set.range (D.original i).vertex := ((D.original i).range_iff x).mpr (Or.inr (Or.inr h))
    rcases ((D.short i).range_iff x).mp (hr.mpr ⟨hx,hRange⟩) with h₀|h₁|h₂
    · exact (hnon.1 (h₀.trans (D.first_eq i).symm)).elim
    · exact (hnon.2 (h₁.trans (D.last_eq i).symm)).elim
    · exact h₂
  · intro h
    have hnon := (D.short i).interior_not_endpoint h
    have hRange : x∈Set.range (D.short i).vertex := ((D.short i).range_iff x).mpr (Or.inr (Or.inr h))
    rcases ((D.original i).range_iff x).mp ((hr.mp hRange).2) with h₀|h₁|h₂
    · exact (hnon.1 (h₀.trans (D.first_eq i))).elim
    · exact (hnon.2 (h₁.trans (D.last_eq i))).elim
    · exact h₂

theorem incident_eq_retained (i : I) (m : Fin (D.len i+1) → Bool)
    (m' : Fin (D.len i%2+1) → Bool) (hm : PathCover m) (hm' : PathCover m')
    (h₀ : m 0=m' 0) (h₁ : m (Fin.last (D.len i))=m' (Fin.last (D.len i%2)))
    {x : V} (hx : x∈kept) :
    (incident l r ((D.original i).chosen m) x).card=
      (incident l' r' ((D.short i).chosen m') x).card := by
  by_cases hr : x∈Set.range (D.original i).vertex
  · rcases ((D.original i).range_iff x).mp hr with h|h|h
    · rw [h,(D.original i).incident_chosen_first,D.first_eq,(D.short i).incident_chosen_first,h₀]
    · rw [h,(D.original i).incident_chosen_last,D.last_eq,(D.short i).incident_chosen_last,h₁]
    · rw [(D.original i).interior_degree m hm h,
        (D.short i).interior_degree m' hm' ((D.interior_retained_iff hx i).mp h)]
  · have hs : x∉Set.range (D.short i).vertex := fun h => hr ((D.retained i x).mp h).2
    rw [(D.original i).incident_chosen_nonvertex m hr,(D.short i).incident_chosen_nonvertex m' hs]
    rfl

private theorem short_vertex_disjoint (i j : I) (h : i≠j) :
    Disjoint (Set.range (D.short i).vertex) (Set.range (D.short j).vertex) :=
  (D.original_disjoint h).mono (fun x hx => ((D.retained i x).mp hx).2)
    (fun x hx => ((D.retained j x).mp hx).2)

private theorem pathCount_eq_removed (m : ∀ i, Fin (D.len i+1) → Bool)
    (hm : ∀ i, PathCover (m i)) {x : V} (hx : x∉kept) :
    (∑ i, (incident l r ((D.original i).chosen (m i)) x).card)=
      if ∃ i, (D.original i).Interior x then 1 else 0 := by
  classical
  have hIf (i : I) : x∈Set.range (D.original i).vertex → (D.original i).Interior x := by
    intro hr
    rcases ((D.original i).range_iff x).mp hr with h|h|h
    · exact (hx ((D.retained i x).mp ⟨0,(D.first_eq i).symm.trans h.symm⟩).1).elim
    · exact (hx ((D.retained i x).mp ⟨_,(D.last_eq i).symm.trans h.symm⟩).1).elim
    · exact h
  by_cases h : ∃ i, (D.original i).Interior x
  · rw [if_pos h]
    obtain ⟨i,j,h₀,h₁,hj⟩ := h
    rw [Finset.sum_eq_single i]
    · exact (D.original i).interior_degree (m i) (hm i) ⟨j,h₀,h₁,hj⟩
    · intro k _ hk
      have hOff : x∉Set.range (D.original k).vertex :=
        fun h => Set.disjoint_left.mp (D.original_disjoint hk) h ⟨j,hj⟩
      rw [(D.original k).incident_chosen_nonvertex (m k) hOff,Finset.card_empty]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    rw [(D.original i).incident_chosen_nonvertex (m i) (fun hi => h ⟨i,hIf i hi⟩),Finset.card_empty]

private theorem incident_add_disjoint {A W : Type*} [DecidableEq A]
    (l r : A → W) [DecidableEq W] (a b : Finset A) (x : W) (h : Disjoint a b) :
    (incident l r (a∪b) x).card=(incident l r a x).card+(incident l r b x).card := by
  classical
  have he : incident l r (a∪b) x=incident l r a x∪incident l r b x := by
    ext e
    simp [incident]
    tauto
  rw [he,Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun _ ha hb =>
    Finset.disjoint_left.mp h (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1)

/-- Extend one shortened matching by the recovered original
masks and the omitted components. On kept vertices the degree
is unchanged. On removed vertices the restored path interiors
and the omitted components supply complementary coverage. -/
theorem lift_coverage (outside omitted : Finset E) (outside' : Finset E')
    (d : V → Prop) [DecidablePred d] (m' : ∀ i, Fin (D.len i%2+1) → Bool)
    (hm' : ∀ i, PathCover (m' i))
    (hOut : ∀ i, Disjoint outside (D.original i).edges)
    (hOmit : ∀ i, Disjoint omitted (D.original i).edges)
    (hOut' : ∀ i, Disjoint outside' (D.short i).edges)
    (hSeparate : Disjoint outside omitted)
    (hEq : ∀ x∈kept, (incident l r outside x).card=(incident l' r' outside' x).card)
    (hSmall : ∀ x∈kept,
      (incident l' r' (outside'∪pathSelections l' r' Finset.univ (fun i => D.len i%2) D.short m') x).card=
        if d x then 0 else 1)
    (hGone : ∀ x∉kept, incident l r outside x=∅)
    (hOmittedKept : ∀ x∈kept, incident l r omitted x=∅)
    (hInside : ∀ x∉kept, (∃ i, (D.original i).Interior x) →
      ¬ d x ∧ incident l r omitted x=∅)
    (hOther : ∀ x∉kept, (¬∃ i, (D.original i).Interior x) →
      (incident l r omitted x).card=if d x then 0 else 1) :
    ∃ m : ∀ i, Fin (D.len i+1) → Bool,
      (∀ i, PathCover (m i)) ∧
      (∀ i, m i 0=m' i 0 ∧ m i (Fin.last (D.len i))=m' i (Fin.last (D.len i%2))) ∧
      CoversExactly l r d (outside∪omitted∪pathSelections l r Finset.univ D.len D.original m) := by
  classical
  choose m hm h₀ h₁ using (fun i => (shortened_path_endpoints (D.len i) (m' i 0)
    (m' i (Fin.last (D.len i%2)))).mpr ⟨m' i,hm' i,rfl,rfl⟩)
  refine ⟨m,hm,fun i => ⟨h₀ i,h₁ i⟩,?_⟩
  have separated {A : Type*} [DecidableEq A] [Fintype A] (la ra : A → V)
      (n : I → ℕ) (P : ∀ i, SuffixPath la ra (n i)) (a : Finset A)
      (j : ∀ i, Fin (n i+1) → Bool) (h : ∀ i, Disjoint a (P i).edges) :
      Disjoint a (pathSelections la ra Finset.univ n P j) := by
    apply Finset.disjoint_left.mpr
    intro e ha hb
    obtain ⟨i,_,he⟩ := Finset.mem_biUnion.mp hb
    exact Finset.disjoint_left.mp (h i) ha ((P i).chosen_subset_edges _ he)
  have hFullSep := separated l r D.len D.original (outside∪omitted) m
    (fun i => Finset.disjoint_union_left.mpr ⟨hOut i,hOmit i⟩)
  have hShortSep := separated l' r' _ D.short outside' m' hOut'
  have ho : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint (fun i => (D.original i).edges) :=
    fun i _ j _ h => suffix_paths_edges_disjoint l r _ _ _ _ (D.original_disjoint h)
  have hs : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint (fun i => (D.short i).edges) :=
    fun i _ j _ h => suffix_paths_edges_disjoint l' r' _ _ _ _ (D.short_vertex_disjoint i j h)
  intro x
  rw [incident_add_disjoint l r _ _ x hFullSep,incident_add_disjoint l r _ _ x hSeparate,
    pathSelections_incident_count l r _ _ D.original m ho]
  by_cases hx : x∈kept
  · rw [hOmittedKept x hx,Finset.card_empty,add_zero,hEq x hx]
    have hDegree :
        (∑ i, (incident l r ((D.original i).chosen (m i)) x).card)=
          ∑ i, (incident l' r' ((D.short i).chosen (m' i)) x).card :=
      Finset.sum_congr rfl (fun i _ => D.incident_eq_retained i (m i) (m' i) (hm i) (hm' i)
        (h₀ i) (h₁ i) hx)
    rw [hDegree,← pathSelections_incident_count l' r' _ _ D.short m' hs,
      ← incident_add_disjoint l' r' _ _ x hShortSep]
    exact hSmall x hx
  · rw [hGone x hx,Finset.card_empty,zero_add,D.pathCount_eq_removed m hm hx]
    by_cases hi : ∃ i, (D.original i).Interior x
    · obtain ⟨hd,hO⟩ := hInside x hx hi
      simp [hd,hi,hO]
    · rw [if_neg hi,add_zero]
      exact hOther x hx hi

end SuffixShortening
end PmrLogGap.Boundary
