import PmrLogGap.SweepCanonicalForward

namespace PmrLogGap.Boundary.CanonicalBlockGuess

variable {V : Type*} [Fintype V] [LinearOrder V] [LinearOrder (ShoreEdge V)] [LinearOrder (PrefRecord V)]
  {side : V → Bool} {H : SweepInstance side} {U F A B : Finset V} {C : ℕ}
  {q : SolvedPair H A B} (D : CanonicalBlockGuess H U F A B C q)

def returnedOriginal (P : Finset V) (state : PrefRecord V) (L : Finset (ShoreEdge V)) : Finset H.edges :=
  Finset.univ.filter (fun e => D.originalToChild e∈D.readChild P state L)

theorem returnedOriginal_exact (P : Finset V) (state : PrefRecord V) (L : Finset (ShoreEdge V)) :
    D.readChild P state L∩Finset.univ.map D.originalToChild =
      (D.returnedOriginal P state L).map D.originalToChild := by
  ext e
  constructor
  · intro he
    obtain ⟨hL,he⟩ := Finset.mem_inter.mp he
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp he
    exact Finset.mem_map.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hL⟩,rfl⟩
  · intro he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2,
      Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩

theorem returnedOriginal_allowed (P : Finset V) (state : PrefRecord V) (L : Finset (ShoreEdge V))
    {e : H.edges} (he : e∈D.returnedOriginal P state L) :
    e.val∈allowedOriginal H P U F (A∪B) C state D.guess := by
  have h := (Finset.mem_filter.mp ((Finset.mem_filter.mp he).2)).1
  rcases Finset.mem_union.mp h with hr|hr
  · obtain ⟨a,ha,heq⟩ := Finset.mem_map.mp hr
    exact (D.originalToChild.injective heq) ▸ (Finset.mem_filter.mp ha).2
  · exact (Finset.disjoint_left.mp D.original_artificial_disjoint
      (Finset.mem_map.mpr ⟨e,Finset.mem_univ _,rfl⟩) hr).elim

theorem returnedOriginal_prefix (P : Finset V) (state : PrefRecord V) (L : Finset (ShoreEdge V))
    (hL : L⊆(D.child P state).edges) :
    (D.returnedOriginal P state L).map (originalEdgeEmbedding H)=prefixEdges Prod.fst Prod.snd U L := by
  ext e
  constructor
  · intro he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2,
      (Finset.mem_filter.mp (D.returnedOriginal_allowed P state L ha)).2.1⟩
  · intro he
    obtain ⟨hm,ht⟩ := Finset.mem_filter.mp he
    let a : H.edges := ⟨e,(Finset.mem_filter.mp (shortened_original_prefix H P U F (A∪B) C
      state D.guess (hL hm) ht)).1⟩
    have hu : D.originalToChild a∈D.universe P state := Finset.mem_union_left _
      (Finset.mem_map.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        shortened_original_prefix H P U F (A∪B) C state D.guess (hL hm) ht⟩,rfl⟩)
    exact Finset.mem_map.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hu,hm⟩⟩,rfl⟩

theorem returnedOriginal_no_incidence (P : Finset V) (state : PrefRecord V) (L : Finset (ShoreEdge V))
    {x : V} (hx : x∉D.kept) :
    incident l r (D.returnedOriginal P state L) x=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨he,ht⟩ := Finset.mem_filter.mp he
  have h := allowedOriginal_kept H P U F (A∪B) C state D.guess (D.returnedOriginal_allowed P state L he)
  exact ht.elim (fun he => hx (Finset.mem_union_left _ (he ▸ h.1)))
    (fun he => hx (Finset.mem_union_left _ (he ▸ h.2)))

theorem returnedOriginal_cross_mem_old (P : Finset V) (state : PrefRecord V) (L : Finset (ShoreEdge V))
    (e : H.edges) (he : e∈D.returnedOriginal P state L)
    (hCross : CrossesPrefix l r (H.vertices \ U) e) : e∈D.oldLeft∪D.oldRight := by
  have he' := (Finset.mem_filter.mp (D.returnedOriginal_allowed P state L he)).2.2.2.1 hCross
  rw [D.cross_exact] at he'
  change e∈restrictedLabels H q.pair.1∪restrictedLabels H q.pair.2
  rw [← restricted_labels_union]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he').1⟩

theorem returnedOriginal_at_unmarked (P : Finset V) (state : PrefRecord V) (L : Finset (ShoreEdge V))
    (x : H.vertices \ U)
    (hx : ¬ SuffixMarked l r (H.vertices \ U) D.oldLeft D.oldRight (H.absent A) (H.absent B) x) :
    incident l r (D.returnedOriginal P state L) x.val=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨hm,hx'⟩ := Finset.mem_filter.mp he
  have ht := (Finset.mem_filter.mp (D.returnedOriginal_allowed P state L hm)).2.1
  have hCross : CrossesPrefix l r (H.vertices \ U) e := by
    rcases hx' with hl|hr
    · have hL : l e∈H.vertices \ U := hl.symm ▸ x.property
      exact Or.inl ⟨hL,fun hR => ht.elim (Finset.mem_sdiff.mp hL).2 (Finset.mem_sdiff.mp hR).2⟩
    · have hR : r e∈H.vertices \ U := hr.symm ▸ x.property
      exact Or.inr ⟨fun hL => ht.elim (Finset.mem_sdiff.mp hL).2 (Finset.mem_sdiff.mp hR).2,hR⟩
  exact hx (Or.inr (Or.inr ⟨e,D.returnedOriginal_cross_mem_old P state L e hm hCross,hx',
    hCross.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)⟩))

theorem lift_one_cover (P S : Finset V) (L : Finset (ShoreEdge V)) (M : Finset H.edges)
    (hM : M=D.oldLeft ∨ M=D.oldRight)
    (hOld : CoversExactly l r (H.absent S) M)
    (hd : ∀ x, H.absent S x → H.absent A x ∨ H.absent B x)
    (hU : U⊆H.vertices)
    (hL : (D.child P (recordAt P q.pair)).feasible S L) :
    ∃ m : ∀ s, Fin (D.len s+1) → Bool, (∀ s, PathCover (m s)) ∧
      CoversExactly l r (H.absent S) (D.returnedOriginal P (recordAt P q.pair) L ∪
        D.omitted M ∪ pathSelections l r Finset.univ D.len D.path m) := by
  classical
  let state := recordAt P q.pair
  let O := D.returnedOriginal P state L
  have hc : M⊆D.oldLeft∪D.oldRight :=
    hM.elim (fun h => h ▸ Finset.subset_union_left) (fun h => h ▸ Finset.subset_union_right)
  obtain ⟨hOk,hInside,hOther⟩ := D.omitted_degrees M (H.absent S) hc hd hOld
  have hTouch (e : H.edges) (he : e∈O) : TouchesPrefix l r U e :=
    (Finset.mem_filter.mp (D.returnedOriginal_allowed P state L he)).2.1
  have hSub : D.readChild P state L⊆Finset.univ.map D.originalToChild∪D.artificial := by
    intro e he
    rcases Finset.mem_union.mp (Finset.mem_filter.mp he).1 with he|he
    · exact Finset.mem_union_left _ ((Finset.map_subset_map.mpr (Finset.subset_univ _)) he)
    · exact Finset.mem_union_right _ he
  exact lift_recursive_suffix_matching l r D.shortLeft D.shortRight D.originalToChild
    (fun _ => rfl) (fun _ => rfl) D.kept D.shortening
    (D.readChild P state L) O (D.omitted M) (D.returnedOriginal_exact P state L) hSub
    (fun s => D.original_artificial_disjoint.mono_right
      (fun _ he => Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,he⟩))
    (H.absent S) (D.readChild_match P state S L hU hL)
    (fun s x hx => by
      obtain ⟨hz,hn⟩ := D.short_interior_unmarked s hx
      exact ⟨fun hd' => hn ((hd x hd').elim Or.inl (fun h => Or.inr (Or.inl h))),
        D.returnedOriginal_at_unmarked P state L ⟨x,hz⟩ hn⟩)
    (D.outside_disjoint_path O hTouch) (D.omitted_disjoint_path M)
    (D.outside_disjoint_omitted O M hTouch)
    (fun _ h => D.returnedOriginal_no_incidence P state L h) hOk hInside hOther

theorem lifted_prefix_eq (P : Finset V) (L : Finset (ShoreEdge V)) (hL : L⊆(D.child P (recordAt P q.pair)).edges)
    (M : Finset H.edges) (m : ∀ s, Fin (D.len s+1) → Bool) :
    let X := D.returnedOriginal P (recordAt P q.pair) L ∪ D.omitted M ∪
      pathSelections l r Finset.univ D.len D.path m
    prefixEdges Prod.fst Prod.snd U (X.map (originalEdgeEmbedding H)) =
      prefixEdges Prod.fst Prod.snd U L := by
  classical
  dsimp
  rw [← D.returnedOriginal_prefix P (recordAt P q.pair) L hL]
  ext e
  constructor
  · intro he
    obtain ⟨he,ht⟩ := Finset.mem_filter.mp he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    refine Finset.mem_map.mpr ⟨a,?_,rfl⟩
    rcases Finset.mem_union.mp ha with ha|ha
    · refine (Finset.mem_union.mp ha).resolve_right (fun h => ?_)
      obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1
      exact ht.elim (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).2
    · obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨h₁,h₂⟩ := D.path_endpoints_in_suffix s ((D.path s).chosen_subset_edges _ hs)
      exact (ht.elim (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).2).elim
  · intro he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr
      ⟨a,Finset.mem_union_left _ (Finset.mem_union_left _ ha),rfl⟩,
      (Finset.mem_filter.mp (D.returnedOriginal_allowed P (recordAt P q.pair) L ha)).2.1⟩

end PmrLogGap.Boundary.CanonicalBlockGuess
