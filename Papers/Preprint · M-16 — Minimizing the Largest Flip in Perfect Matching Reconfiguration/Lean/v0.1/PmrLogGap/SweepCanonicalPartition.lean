import PmrLogGap.SweepCanonicalTransitions

namespace PmrLogGap.Boundary.CanonicalBlockGuess

variable {V : Type*} [Fintype V] [LinearOrder V] [LinearOrder (ShoreEdge V)] [LinearOrder (PrefRecord V)]
  {side : V → Bool} {H : SweepInstance side} {U F A B : Finset V} {C : ℕ}
  {q : SolvedPair H A B} (D : CanonicalBlockGuess H U F A B C q)

abbrev oldLeft := restrictedLabels H q.pair.1
abbrev oldRight := restrictedLabels H q.pair.2

def pathEdges : Finset H.edges := Finset.univ.biUnion (fun s => (D.path s).edges)

abbrev omitted (M : Finset H.edges) :=
  omittedEdges (l (H := H)) (r (H := H)) (H.vertices \ U) M D.pathEdges

abbrev atCut (M : Finset H.edges) :=
  prefixEdges (l (H := H)) (r (H := H)) U M

theorem path_endpoints_in_suffix (s : Source (q := q) (U := U)) {e : H.edges}
    (he : e∈(D.path s).edges) :
    l e∈H.vertices \ U ∧ r e∈H.vertices \ U := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
  have h (i) : (D.path s).vertex i∈H.vertices \ U := by
    rw [D.vertices_exact]
    exact ((D.inventory.component s).vertex i).property
  rcases (D.path s).endpoints i with ⟨hl,hr⟩|⟨hl,hr⟩
  · exact ⟨hl.symm ▸ h _,hr.symm ▸ h _⟩
  · exact ⟨hl.symm ▸ h _,hr.symm ▸ h _⟩

theorem path_edge_in_old_union (s : Source (q := q) (U := U)) :
    (D.path s).edges⊆restrictedLabels H q.pair.1∪restrictedLabels H q.pair.2 := by
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
  rcases D.direction_exact s i with h|h
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp h.1).1
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp h.1).1

theorem old_masks (s : Source (q := q) (U := U)) :
    ∃ a b, PathCover a ∧ PathCover b ∧
      (D.path s).chosen a=restrictedLabels H q.pair.1∩(D.path s).edges ∧
      (D.path s).chosen b=restrictedLabels H q.pair.2∩(D.path s).edges :=
  marked_path_original_masks l r _ _ side
    (fun e => (allowed_edge_label_shores H e).1) (fun e => (allowed_edge_label_shores H e).2)
    (D.len s) (D.path s) (D.direction_exact s)

theorem outside_disjoint_path (P : Finset H.edges)
    (hP : ∀ e∈P, TouchesPrefix l r U e) (s : Source (q := q) (U := U)) :
    Disjoint P (D.path s).edges :=
  Finset.disjoint_left.mpr (fun e he hp => by
    obtain ⟨hl,hr⟩ := D.path_endpoints_in_suffix s hp
    exact (hP e he).elim (Finset.mem_sdiff.mp hl).2 (Finset.mem_sdiff.mp hr).2)

theorem omitted_disjoint_path (M : Finset H.edges) (s : Source (q := q) (U := U)) :
    Disjoint (D.omitted M) (D.path s).edges :=
  Finset.disjoint_left.mpr (fun _ he hp => (Finset.mem_sdiff.mp he).2
    (Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,hp⟩))

theorem outside_disjoint_omitted (P M : Finset H.edges)
    (hP : ∀ e∈P, TouchesPrefix l r U e) : Disjoint P (D.omitted M) :=
  Finset.disjoint_left.mpr (fun e he hf => by
    obtain ⟨_,hl,hr⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1
    exact (hP e he).elim (Finset.mem_sdiff.mp hl).2 (Finset.mem_sdiff.mp hr).2)

theorem old_partition (M : Finset H.edges) (m : ∀ s, Fin (D.len s+1) → Bool)
    (hm : ∀ s, (D.path s).chosen (m s)=M∩(D.path s).edges) :
    D.atCut M∪D.omitted M∪pathSelections l r Finset.univ D.len D.path m=M := by
  classical
  ext e
  constructor
  · intro he
    rcases Finset.mem_union.mp he with he|he
    · exact (Finset.mem_union.mp he).elim (fun h => (Finset.mem_filter.mp h).1)
        (fun h => (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1)
    · obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp he
      rw [hm s] at hs
      exact (Finset.mem_inter.mp hs).1
  · intro he
    by_cases ht : TouchesPrefix l r U e
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,ht⟩))
    · by_cases hp : e∈D.pathEdges
      · obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp hp
        apply Finset.mem_union_right
        apply Finset.mem_biUnion.mpr
        exact ⟨s,Finset.mem_univ _,(hm s).symm ▸ Finset.mem_inter.mpr ⟨he,hs⟩⟩
      · have hv := H.ends e.val e.property
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨he,Finset.mem_sdiff.mpr ⟨hv.1,fun h => ht (Or.inl h)⟩,
            Finset.mem_sdiff.mpr ⟨hv.2,fun h => ht (Or.inr h)⟩⟩,hp⟩))

theorem kept_suffix_mark_or_interior (x : H.vertices \ U) (hx : x.val∈D.kept) :
    SuffixMarked l r (H.vertices \ U) D.oldLeft D.oldRight (H.absent A) (H.absent B) x ∨
      ∃ s, (D.path s).Interior x.val := by
  have hz := Finset.mem_sdiff.mp x.property
  have h : x.val∈D.guess.suffix.kept := by simpa [kept,hz.1,hz.2] using hx
  have hSh := canonical_suffix_shape D.inventory side D.mark_exact
    (suffix_arc_opposite_shores l r _ _ _ side
      (fun e => (allowed_edge_label_shores H e).1) (fun e => (allowed_edge_label_shores H e).2))
    D.guess.suffix D.partner_exact
  rw [hSh.1] at h
  rcases h with h|⟨s,y,hy,hx'⟩
  · exact Or.inl ((D.mark_exact x).mp h)
  · obtain ⟨hv,hOdd⟩ := D.canonical_middle s hy
    exact Or.inr ⟨s,1,by simp,by omega,(hx'.trans hv).symm⟩

theorem omitted_degrees (M : Finset H.edges) (d : V → Prop) [DecidablePred d]
    (hM : M⊆D.oldLeft∪D.oldRight)
    (hd : ∀ x, d x → H.absent A x ∨ H.absent B x)
    (hCover : CoversExactly l r d M) :
    (∀ x∈D.kept, incident l r (D.omitted M) x=∅) ∧
    (∀ x∉D.kept, (∃ s, (D.path s).Interior x) → ¬d x ∧ incident l r (D.omitted M) x=∅) ∧
    (∀ x∉D.kept, (¬∃ s, (D.path s).Interior x) →
      (incident l r (D.omitted M) x).card=if d x then 0 else 1) := by
  classical
  exact canonical_omitted_coverage l r (H.vertices \ U) D.oldLeft D.oldRight
    (H.absent A) (H.absent B)
    (restrictedLabels_cover H A _ q.leftCover) (restrictedLabels_cover H B _ q.rightCover)
    side (fun e => (allowed_edge_label_shores H e).1) (fun e => (allowed_edge_label_shores H e).2)
    D.inventory D.path D.vertices_exact
    (fun s i => D.path_edge_in_old_union s (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    D.old_masks D.kept
    (fun x hx => Finset.mem_sdiff.mpr ⟨by
      by_contra h
      exact hx (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)),
      fun h => hx (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩)
    (fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_left _ ((D.mark_exact x).mpr hx))))
    D.kept_suffix_mark_or_interior M d hM hd hCover

theorem short_interior_unmarked (s : Source (q := q) (U := U)) {x : V}
    (hx : (D.shortPath s).Interior x) :
    ∃ hz : x∈H.vertices \ U,
      ¬SuffixMarked l r (H.vertices \ U) D.oldLeft D.oldRight (H.absent A) (H.absent B) ⟨x,hz⟩ := by
  have hr := ((D.shortPath s).range_iff x).mpr (Or.inr (Or.inr hx))
  have hk := (D.shortening.retained s x).mp hr
  obtain ⟨i,h₀,h₁,rfl⟩ := (D.shortening.interior_retained_iff hk.1 s).mpr hx
  have hv : (D.path s).vertex i∈H.vertices \ U := by
    rw [D.vertices_exact]
    exact ((D.inventory.component s).vertex i).property
  refine ⟨hv,?_⟩
  have h : (⟨(D.path s).vertex i,hv⟩ : H.vertices \ U)=(D.inventory.component s).vertex i :=
    Subtype.ext (D.vertices_exact s i)
  rw [h]
  exact (D.inventory.component s).interior i h₀ h₁

end PmrLogGap.Boundary.CanonicalBlockGuess
