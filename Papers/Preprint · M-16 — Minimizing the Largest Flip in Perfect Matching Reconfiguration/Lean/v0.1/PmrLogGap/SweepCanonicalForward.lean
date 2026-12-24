import PmrLogGap.SweepCanonicalPartition

namespace PmrLogGap.Boundary.CanonicalBlockGuess

variable {V : Type*} [Fintype V] [LinearOrder V] [LinearOrder (ShoreEdge V)] [LinearOrder (PrefRecord V)]
  {side : V → Bool} {H : SweepInstance side} {U F A B : Finset V} {C : ℕ}
  {q : SolvedPair H A B} (D : CanonicalBlockGuess H U F A B C q)

theorem cut_old_allowed (P : Finset V) (M : Finset H.edges)
    (hM : M=D.oldLeft ∨ M=D.oldRight) :
    (D.atCut M).map D.originalToChild⊆D.universe P (recordAt P q.pair) := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
  obtain ⟨hMemb,hTouch⟩ := Finset.mem_filter.mp ha
  have hm : a.val∈q.pair.1 ∨ a.val∈q.pair.2 := hM.elim
    (fun he => Or.inl (Finset.mem_filter.mp (he ▸ hMemb)).2)
    (fun he => Or.inr (Finset.mem_filter.mp (he ▸ hMemb)).2)
  apply Finset.mem_union_left
  apply Finset.mem_map.mpr
  refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
    ⟨a.property,hTouch,?_,?_,?_⟩⟩,rfl⟩
  · intro h
    exact hm.elim (fun hm => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,h⟩))
      (fun hm => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm,h⟩))
  · intro h
    rw [D.cross_exact]
    exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr hm,h⟩
  · intro x hx
    rw [D.final_exact x]
    exact hm.elim (fun hm => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,Or.inl hx⟩))
      (fun hm => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm,Or.inl hx⟩))

theorem feasible_of_child_labels (P : Finset V) (rec : PrefRecord V) (S : Finset V)
    (L : Finset D.Label) (hL : L⊆D.universe P rec) (hU : U⊆H.vertices)
    (hCover : ∀ x∈D.kept, (incident D.shortLeft D.shortRight L x).card=
      if H.absent S x then 0 else 1) :
    (D.child P rec).feasible S (L.image (endpointLabel D.shortLeft D.shortRight)) := by
  classical
  let M := L.image (endpointLabel D.shortLeft D.shortRight)
  let child := D.child P rec
  have hM : M⊆child.edges := D.universe_image P rec ▸ Finset.image_subset_image hL
  refine ⟨hM,fun x => ?_⟩
  by_cases hx : x∈child.vertices
  · have hB := shortened_vertices_subset H P U F (A∪B) C rec D.guess hU hx
    rw [image_incident_card D.shortLeft D.shortRight L x ((D.universe_inj P rec).mono hL),
      hCover x (Finset.mem_union_left _ hx)]
    simp [SweepInstance.absent,show x∈(D.child P rec).vertices from hx,hB]
  · have he : incident Prod.fst Prod.snd M x=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨hm,ht⟩ := Finset.mem_filter.mp he
      have hh := child.ends e (hM hm)
      exact ht.elim (fun h => hx (h ▸ hh.1)) (fun h => hx (h ▸ hh.2))
    rw [he,Finset.card_empty]
    simp [SweepInstance.absent,show x∉(D.child P rec).vertices from hx]

theorem forward_one_cover (P S : Finset V) (M : Finset H.edges)
    (hM : M=D.oldLeft ∨ M=D.oldRight)
    (hCov : CoversExactly l r (H.absent S) M)
    (hd : ∀ x, H.absent S x → H.absent A x ∨ H.absent B x)
    (m : ∀ s, Fin (D.len s+1) → Bool) (hm : ∀ s, PathCover (m s))
    (hmOld : ∀ s, (D.path s).chosen (m s)=M∩(D.path s).edges)
    (hU : U⊆H.vertices) :
    ∃ L : Finset D.Label, L⊆D.universe P (recordAt P q.pair) ∧
      (D.child P (recordAt P q.pair)).feasible S (L.image (endpointLabel D.shortLeft D.shortRight)) ∧
      ∀ e, D.shortLeft e∈U → (e∈L ↔ e∈(D.atCut M).map D.originalToChild) := by
  classical
  have hc : M⊆D.oldLeft∪D.oldRight :=
    hM.elim (fun h => h ▸ Finset.subset_union_left) (fun h => h ▸ Finset.subset_union_right)
  obtain ⟨m',_,_,h⟩ := restrict_feasible_suffix_matching l r D.shortLeft D.shortRight D.originalToChild
    (fun _ => rfl) (fun _ => rfl) D.kept D.shortening (D.atCut M) (D.omitted M) m hm
    (D.outside_disjoint_path _ (fun _ he => (Finset.mem_filter.mp he).2))
    (D.omitted_disjoint_path M) (D.outside_disjoint_omitted _ M (fun _ he => (Finset.mem_filter.mp he).2))
    (fun s => D.original_artificial_disjoint.mono
      (Finset.map_subset_map.mpr (Finset.subset_univ _))
      (fun _ he => Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,he⟩))
    (D.omitted_degrees M _ hc hd hCov).1 (H.absent S)
    (by rw [D.old_partition M m hmOld]; exact hCov)
  let L := (D.atCut M).map D.originalToChild ∪
    pathSelections D.shortLeft D.shortRight Finset.univ (fun s => D.len s%2) D.shortPath m'
  have hL : L⊆D.universe P (recordAt P q.pair) := by
    intro e he
    rcases Finset.mem_union.mp he with he|he
    · exact D.cut_old_allowed P M hM he
    · obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp he
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨s,Finset.mem_univ _,(D.shortPath s).chosen_subset_edges _ hs⟩)
  refine ⟨L,hL,D.feasible_of_child_labels P (recordAt P q.pair) S L hL hU h,?_⟩
  intro e he
  refine ⟨fun hm => (Finset.mem_union.mp hm).resolve_right (fun hs => ?_),Finset.mem_union_left _⟩
  obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp hs
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ((D.shortPath s).chosen_subset_edges _ hs)
  exact (Finset.mem_sdiff.mp (D.shortPath_in_suffix s i).1).2 he

theorem atCut_disagreement (W : Finset V) (hW : W⊆U) (M N : Finset H.edges) :
    disagreement l W (D.atCut M) (D.atCut N)=disagreement l W M N := by
  ext x
  simp only [disagreement,Finset.mem_filter,Finset.mem_sdiff]
  apply and_congr_right
  intro hx
  constructor
  · rintro ⟨e,⟨hN,hM⟩,he⟩
    exact ⟨e,⟨(Finset.mem_filter.mp hN).1,fun hm => hM (Finset.mem_filter.mpr
      ⟨hm,Or.inl (he.symm ▸ hW hx)⟩)⟩,he⟩
  · rintro ⟨e,⟨hN,hM⟩,he⟩
    exact ⟨e,⟨Finset.mem_filter.mpr ⟨hN,Or.inl (he.symm ▸ hW hx)⟩,
      fun h => hM (Finset.mem_filter.mp h).1⟩,he⟩

theorem edgeImage_original (M : Finset H.edges) :
    M.image (endpointLabel (l (H := H)) (r (H := H)))=M.map (originalEdgeEmbedding H) := by
  ext e
  simp [endpointLabel,originalEdgeEmbedding,Finset.mem_map]

theorem forward_pair (P W : Finset V) (hU : U⊆H.vertices) (hW : W⊆U) :
    ∃ b : SolvedPair (D.child P (recordAt P q.pair)) A B,
      disagreement Prod.fst W b.pair.1 b.pair.2=disagreement Prod.fst W q.pair.1 q.pair.2 := by
  classical
  choose m n' hm hn hLeft hRight using D.old_masks
  obtain ⟨L,hL,hCovL,hO⟩ := D.forward_one_cover P A D.oldLeft (Or.inl rfl)
    (restrictedLabels_cover H A _ q.leftCover) (fun _ hx => Or.inl hx) m hm hLeft hU
  obtain ⟨R,hR,hCovR,hO'⟩ := D.forward_one_cover P B D.oldRight (Or.inr rfl)
    (restrictedLabels_cover H B _ q.rightCover) (fun _ hx => Or.inr hx) n' hn hRight hU
  refine ⟨⟨(L.image _,R.image _),hCovL,hCovR⟩,?_⟩
  rw [image_disagreement_eq D.shortLeft D.shortRight L R W
    ((D.universe_inj P (recordAt P q.pair)).mono (Finset.union_subset hL hR)),
    disagreement_transport_no_artificial l r D.shortLeft D.shortRight D.originalToChild
      (fun _ => rfl) W (D.atCut D.oldLeft) (D.atCut D.oldRight) L R
      (fun e he => hO e (hW he)) (fun e he => hO' e (hW he)),
    D.atCut_disagreement W hW]
  have hOriginal : Function.Injective (endpointLabel (l (H := H)) (r (H := H))) :=
    (originalEdgeEmbedding H).injective
  rw [← image_disagreement_eq l r D.oldLeft D.oldRight W hOriginal.injOn,
    D.edgeImage_original,D.edgeImage_original,restrictedLabels_exact,restrictedLabels_exact,
    Finset.inter_eq_left.mpr q.leftCover.1,Finset.inter_eq_left.mpr q.rightCover.1]

end PmrLogGap.Boundary.CanonicalBlockGuess
