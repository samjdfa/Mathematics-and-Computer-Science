import PmrLogGap.SweepPathPatch

open scoped BigOperators

namespace PmrLogGap.Boundary

variable {E V I : Type*} [DecidableEq E] [Fintype E] [DecidableEq V] [DecidableEq I]

noncomputable def pathSelections (l r : E → V) (S : Finset I) (n : I → ℕ)
    (P : ∀ i, SuffixPath l r (n i)) (m : ∀ i, Fin (n i+1) → Bool) : Finset E :=
  S.biUnion (fun i => (P i).chosen (m i))

private theorem incident_pathSelections (l r : E → V) (S : Finset I) (n : I → ℕ)
    (P : ∀ i, SuffixPath l r (n i)) (m : ∀ i, Fin (n i+1) → Bool) (x : V) :
    incident l r (pathSelections l r S n P m) x=
      S.biUnion (fun i => incident l r ((P i).chosen (m i)) x) := by
  classical
  ext e
  simp only [pathSelections,incident,Finset.mem_filter,Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨i,hi,he⟩,ht⟩
    exact ⟨i,hi,he,ht⟩
  · rintro ⟨i,hi,he,ht⟩
    exact ⟨⟨i,hi,he⟩,ht⟩

theorem pathSelections_incident_count (l r : E → V) (S : Finset I) (n : I → ℕ)
    (P : ∀ i, SuffixPath l r (n i)) (m : ∀ i, Fin (n i+1) → Bool)
    (hD : (↑S : Set I).PairwiseDisjoint (fun i => (P i).edges)) (x : V) :
    (incident l r (pathSelections l r S n P m) x).card=
      ∑ i ∈ S, (incident l r ((P i).chosen (m i)) x).card := by
  classical
  rw [incident_pathSelections,Finset.card_biUnion]
  intro i hi j hj h
  exact (hD hi hj h).mono
    (fun _ he => (P i).chosen_subset_edges (m i) (Finset.mem_filter.mp he).1)
    (fun _ he => (P j).chosen_subset_edges (m j) (Finset.mem_filter.mp he).1)

private theorem incident_union_card' (l r : E → V) (S T : Finset E) (x : V) (h : Disjoint S T) :
    (incident l r (S∪T) x).card=(incident l r S x).card+(incident l r T x).card := by
  classical
  have he : incident l r (S∪T) x=incident l r S x ∪ incident l r T x := by
    ext e
    simp [incident]
    tauto
  rw [he,Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro e hs ht
  exact (Finset.disjoint_left.mp h) (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp ht).1

/-- Simultaneously restoring any finite disjoint set of original
suffix paths preserves the exact matching counts when the endpoint
patterns are unchanged. -/
theorem patch_family_preserves (l r : E → V) (S : Finset I) (n : I → ℕ)
    (P : ∀ i, SuffixPath l r (n i)) (m m' : ∀ i, Fin (n i+1) → Bool)
    (outside : Finset E) (d : V → Prop) [DecidablePred d]
    (hD : (↑S : Set I).PairwiseDisjoint (fun i => (P i).edges))
    (hOut : ∀ i∈S, Disjoint outside (P i).edges)
    (hm : ∀ i∈S, PathCover (m i)) (hm' : ∀ i∈S, PathCover (m' i))
    (h₀ : ∀ i∈S, m i 0=m' i 0) (h₁ : ∀ i∈S, m i (Fin.last (n i))=m' i (Fin.last (n i)))
    (hCover : CoversExactly l r d (outside∪pathSelections l r S n P m)) :
    CoversExactly l r d (outside∪pathSelections l r S n P m') := by
  classical
  have hSep (o : ∀ i, Fin (n i+1) → Bool) :
      Disjoint outside (pathSelections l r S n P o) := by
    apply Finset.disjoint_left.mpr
    intro e he ho
    obtain ⟨i,hi,he'⟩ := Finset.mem_biUnion.mp ho
    exact (Finset.disjoint_left.mp (hOut i hi)) he ((P i).chosen_subset_edges (o i) he')
  intro x
  rw [incident_union_card' l r outside _ x (hSep m'),pathSelections_incident_count l r S n P m' hD]
  have hDeg : (∑ i ∈ S, (incident l r ((P i).chosen (m' i)) x).card)=
      ∑ i ∈ S, (incident l r ((P i).chosen (m i)) x).card :=
    Finset.sum_congr rfl (fun i hi => ((P i).chosen_degree_eq (m i) (m' i)
      (hm i hi) (hm' i hi) (h₀ i hi) (h₁ i hi) x).symm)
  rw [hDeg,← pathSelections_incident_count l r S n P m hD,
    ← incident_union_card' l r outside _ x (hSep m)]
  exact hCover x

/-- The simultaneous lifts of a shortened pair recover both
endpoint states and fill every interior in each original path.
No assumption identifies the two matchings’ endpoint demands. -/
theorem lift_shortened_suffix_masks
    (n : I → ℕ) (s t : ∀ i, Fin (n i%2+1) → Bool)
    (hs : ∀ i, PathCover (s i)) (ht : ∀ i, PathCover (t i)) :
    ∃ m n' : ∀ i, Fin (n i+1) → Bool,
      (∀ i, PathCover (m i) ∧ PathCover (n' i)) ∧
      (∀ i, m i 0=s i 0 ∧ m i (Fin.last (n i))=s i (Fin.last (n i%2))) ∧
      (∀ i, n' i 0=t i 0 ∧ n' i (Fin.last (n i))=t i (Fin.last (n i%2))) := by
  classical
  choose m n' hm hn h₀ h₁ h₂ h₃ using (fun i => lift_shortened_pair (n i) (s i) (t i) (hs i) (ht i))
  exact ⟨m,n',fun i => ⟨hm i,hn i⟩,fun i => ⟨h₀ i,h₁ i⟩,fun i => ⟨h₂ i,h₃ i⟩⟩

end PmrLogGap.Boundary
