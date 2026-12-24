import PmrLogGap.SweepCoverRelabel

namespace PmrLogGap.Boundary

variable {V : Type*} [Fintype V] [LinearOrder V] [LinearOrder (ShoreEdge V)] [LinearOrder (PrefRecord V)]
  {side : V → Bool} {H : SweepInstance side}

theorem crossing_complement_relative (U : Finset V) (M : Finset (ShoreEdge V))
    (hM : M⊆H.edges) :
    crossingEdges Prod.fst Prod.snd (H.vertices \ U) M=crossingEdges Prod.fst Prod.snd U M := by
  ext e
  simp only [crossingEdges,Finset.mem_filter]
  apply and_congr_right
  intro h
  obtain ⟨hL,hR⟩ := H.ends e (hM h)
  simp only [Finset.mem_sdiff,hL,hR,true_and]
  tauto

theorem crossing_union_eq (U : Finset V) (M N : Finset (ShoreEdge V)) :
    crossingEdges Prod.fst Prod.snd U (M∪N)=
      crossingEdges Prod.fst Prod.snd U M ∪ crossingEdges Prod.fst Prod.snd U N := by
  ext e
  simp only [crossingEdges,Finset.mem_filter,Finset.mem_union]
  tauto

theorem restricted_crossing_exact (Z : Finset V) (M : Finset (ShoreEdge V)) (hM : M⊆H.edges) :
    (crossingEdges (Prod.fst ∘ originalEdgeEmbedding H) (Prod.snd ∘ originalEdgeEmbedding H) Z
      (restrictedLabels H M)).map (originalEdgeEmbedding H)=crossingEdges Prod.fst Prod.snd Z M := by
  ext e
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨ha,hc⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2,hc⟩
  · intro h
    obtain ⟨hm,hCross⟩ := Finset.mem_filter.mp h
    exact Finset.mem_map.mpr ⟨⟨e,hM hm⟩,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩,hCross⟩,rfl⟩

theorem restricted_labels_union (M N : Finset (ShoreEdge V)) :
    restrictedLabels H (M∪N)=restrictedLabels H M∪restrictedLabels H N := by
  ext e
  simp [restrictedLabels]

private theorem marks_under_label_map (Z del : Finset V) (C : Finset H.edges) :
    suffixMarks (Prod.fst ∘ originalEdgeEmbedding H) (Prod.snd ∘ originalEdgeEmbedding H) Z C del=
      suffixMarks Prod.fst Prod.snd Z (C.map (originalEdgeEmbedding H)) del := by
  unfold suffixMarks
  congr 1
  ext x
  constructor
  · rintro hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨(originalEdgeEmbedding H) e,Finset.mem_map.mpr ⟨e,he,rfl⟩,rfl⟩
  · rintro hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    exact Finset.mem_image.mpr ⟨a,ha,rfl⟩

abbrev SourceFor (H : SweepInstance side) (Z A B : Finset V) (q : SolvedPair H A B) :=
  MarkedPathInventory.Source
    (SuffixArc (Prod.fst ∘ originalEdgeEmbedding H) (Prod.snd ∘ originalEdgeEmbedding H) Z
      (restrictedLabels H q.pair.1) (restrictedLabels H q.pair.2))
    (SuffixMarked (Prod.fst ∘ originalEdgeEmbedding H) (Prod.snd ∘ originalEdgeEmbedding H) Z
      (restrictedLabels H q.pair.1) (restrictedLabels H q.pair.2) (H.absent A) (H.absent B))

structure CanonicalBlockGuess (H : SweepInstance side) (U F A B : Finset V) (C : ℕ)
    (q : SolvedPair H A B) where
  guess : BlockGuess (E := ShoreEdge V) Prod.fst Prod.snd (H.vertices \ U) F (A∪B) side C
  cross_exact : guess.cross.val=crossingEdges Prod.fst Prod.snd (H.vertices \ U) (q.pair.1∪q.pair.2)
  final_exact : ∀ x : F, (guess.finalPartners x).val=
    incident Prod.fst Prod.snd q.pair.1 x.val∪incident Prod.fst Prod.snd q.pair.2 x.val
  inventory :
    MarkedPathInventory
      (SuffixArc (Prod.fst ∘ originalEdgeEmbedding H) (Prod.snd ∘ originalEdgeEmbedding H) (H.vertices \ U)
        (restrictedLabels H q.pair.1) (restrictedLabels H q.pair.2))
      (SuffixMarked (Prod.fst ∘ originalEdgeEmbedding H) (Prod.snd ∘ originalEdgeEmbedding H) (H.vertices \ U)
        (restrictedLabels H q.pair.1) (restrictedLabels H q.pair.2) (H.absent A) (H.absent B))
  mark_exact : ∀ x : (H.vertices \ U),
    x.val∈suffixMarks Prod.fst Prod.snd (H.vertices \ U) guess.cross.val (A∪B) ↔
      SuffixMarked (Prod.fst ∘ originalEdgeEmbedding H) (Prod.snd ∘ originalEdgeEmbedding H) (H.vertices \ U)
        (restrictedLabels H q.pair.1) (restrictedLabels H q.pair.2) (H.absent A) (H.absent B) x
  partner_exact : ∀ x y j, guess.suffix.partner x=some (y,j) ↔
    ∃ s : SourceFor H (H.vertices \ U) A B q, j=inventory.pathMiddle s ∧
      ((x=inventory.firstMark mark_exact s ∧ y=inventory.lastMark mark_exact s) ∨
        (x=inventory.lastMark mark_exact s ∧ y=inventory.firstMark mark_exact s))
  path : ∀ s : SourceFor H (H.vertices \ U) A B q,
    SuffixPath (Prod.fst ∘ originalEdgeEmbedding H) (Prod.snd ∘ originalEdgeEmbedding H) (inventory.component s).extra
  vertices_exact : ∀ s i, (path s).vertex i=((inventory.component s).vertex i).val
  direction_exact : ∀ s i,
    ((path s).edge i∈restrictedLabels H q.pair.1 \ restrictedLabels H q.pair.2 ∧
      ((path s).edge i).val.1=(path s).vertex i.castSucc ∧ ((path s).edge i).val.2=(path s).vertex i.succ) ∨
    ((path s).edge i∈restrictedLabels H q.pair.2 \ restrictedLabels H q.pair.1 ∧
      ((path s).edge i).val.2=(path s).vertex i.castSucc ∧ ((path s).edge i).val.1=(path s).vertex i.succ)

theorem canonical_block_guess_exists (H : SweepInstance side) (U F A B : Finset V) (C : ℕ)
    (q : SolvedPair H A B)
    (hC₁ : (crossingEdges Prod.fst Prod.snd U q.pair.1).card≤C)
    (hC₂ : (crossingEdges Prod.fst Prod.snd U q.pair.2).card≤C) :
    Nonempty (CanonicalBlockGuess H U F A B C q) := by
  classical
  let Z := H.vertices \ U
  let M := restrictedLabels H q.pair.1
  let N := restrictedLabels H q.pair.2
  let l := Prod.fst ∘ originalEdgeEmbedding H
  let r := Prod.snd ∘ originalEdgeEmbedding H
  let C₀ := crossingEdges Prod.fst Prod.snd Z (q.pair.1∪q.pair.2)
  let marks := suffixMarks Prod.fst Prod.snd Z C₀ (A∪B)
  have hU : q.pair.1∪q.pair.2⊆H.edges := Finset.union_subset q.leftCover.1 q.rightCover.1
  have hCross : C₀.card≤2*C := by
    unfold C₀ Z
    rw [crossing_complement_relative U _ hU,crossing_union_eq]
    exact (Finset.card_union_le _ _).trans (by omega)
  have hMarks :
      suffixMarks l r Z (crossingEdges l r Z (M∪N)) (A∪B)=marks := by
    rw [marks_under_label_map]
    congr 1
    rw [← restricted_labels_union,restricted_crossing_exact Z (q.pair.1∪q.pair.2) hU]
  let marked := SuffixMarked l r Z M N (H.absent A) (H.absent B)
  let arc := SuffixArc l r Z M N
  have hm (x : Z) : x.val∈marks ↔ marked x := by
    rw [← hMarks]
    apply suffix_marks_iff
    intro v hv
    have hV := (Finset.mem_sdiff.mp hv).1
    simp [SweepInstance.absent,hV]
  have hL (e : H.edges) : side (l e)=true := (allowed_edge_label_shores H e).1
  have hR (e : H.edges) : side (r e)=false := (allowed_edge_label_shores H e).2
  have hM := restrictedLabels_cover H A q.pair.1 q.leftCover
  have hN := restrictedLabels_cover H B q.pair.2 q.rightCover
  obtain ⟨I⟩ := canonical_marked_suffix_paths l r Z M N side hL hR (H.absent A) (H.absent B) hM hN
  have hs (a b : Z) (h : arc a b) : side a.val≠side b.val :=
    suffix_arc_opposite_shores l r Z M N side hL hR a b h
  obtain ⟨D,hD⟩ := I.to_suffix_guess side hm hs
  have h (x : SourceFor H Z A B q) := marked_path_labelled l r Z M N marked x.val (I.component x)
  choose paths hV hFaces using h
  let g : BlockGuess (E := ShoreEdge V) Prod.fst Prod.snd Z F (A∪B) side C :=
    ⟨⟨C₀,hCross⟩,fun e he => (Finset.mem_filter.mp he).2,D,
      finalPartnerChoices Prod.fst Prod.snd F q.pair.1 q.pair.2 (H.absent A) (H.absent B)
        q.leftCover.2 q.rightCover.2⟩
  exact ⟨⟨g,rfl,fun _ => rfl,I,hm,hD,paths,hV,hFaces⟩⟩

end PmrLogGap.Boundary
