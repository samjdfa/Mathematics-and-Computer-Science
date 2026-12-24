import PmrLogGap.SweepEnumeration
import PmrLogGap.SweepBoundaryPlan

namespace PmrLogGap.Boundary

variable {V : Type*} [Fintype V] [LinearOrder V]

abbrev ShoreEdge (V : Type*) := V × V

structure SweepInstance (side : V → Bool) where
  vertices : Finset V
  edges : Finset (ShoreEdge V)
  ends : ∀ e∈edges, e.1∈vertices ∧ e.2∈vertices
  bipartite : ∀ e∈edges, side e.1=true ∧ side e.2=false

variable {side : V → Bool}

def SweepInstance.absent (H : SweepInstance side) (A : Finset V) (x : V) : Prop :=
  x∉H.vertices ∨ x∈A

instance (H : SweepInstance side) (A : Finset V) : DecidablePred (H.absent A) :=
  fun x => inferInstanceAs (Decidable (x∉H.vertices ∨ x∈A))

def SweepInstance.feasible (H : SweepInstance side) (A : Finset V)
    (M : Finset (ShoreEdge V)) : Prop :=
  M⊆H.edges ∧ CoversExactly Prod.fst Prod.snd (H.absent A) M

abbrev PrefRecord (V : Type*) := Finset (ShoreEdge V) × Finset (ShoreEdge V)

instance (P : Finset V) : DecidablePred (TouchesPrefix (E := ShoreEdge V) Prod.fst Prod.snd P) :=
  fun e => inferInstanceAs (Decidable (e.1∈P ∨ e.2∈P))

instance (P : Finset V) : DecidablePred (CrossesPrefix (E := ShoreEdge V) Prod.fst Prod.snd P) :=
  fun e => inferInstanceAs (Decidable ((e.1∈P ∧ e.2∉P) ∨ (e.1∉P ∧ e.2∈P)))

instance {Z marks : Finset V} {side : V → Bool} (D : SuffixGuess Z marks side) :
    DecidableRel D.ShortAdj := fun u v => inferInstanceAs (Decidable
      ((∃ x y : marks, D.partner x=some (y,none) ∧ u=x.val ∧ v=y.val) ∨
      (∃ x y : marks, ∃ a : Z, D.partner x=some (y,some a) ∧
        ((u=x.val ∧ v=a.val) ∨ (u=a.val ∧ v=x.val)))))

def SuffixGuess.shortEdges {Z marks : Finset V} {side : V → Bool}
    (D : SuffixGuess Z marks side) : Finset (ShoreEdge V) :=
  Finset.univ.filter (fun e => side e.1=true ∧ side e.2=false ∧ D.ShortAdj e.1 e.2)

private theorem SuffixGuess.shortAdj_kept {Z marks : Finset V} {side : V → Bool}
    (D : SuffixGuess Z marks side) {u v : V} (h : D.ShortAdj u v) : u∈D.kept ∧ v∈D.kept := by
  have hMark (x : marks) : x.val∈D.kept := Finset.mem_union_left _ x.property
  have hInner (x y : marks) (a : Z) (h : D.partner x=some (y,some a)) : a.val∈D.kept := by
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    exact ⟨x,Finset.mem_univ _,by simp [h]⟩
  rcases h with ⟨x,y,h,rfl,rfl⟩|⟨x,y,a,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨hMark x,hMark y⟩
  · exact ⟨hMark x,hInner x y a h⟩
  · exact ⟨hInner x y a h,hMark x⟩

def allowedOriginal (H : SweepInstance side) (P U F del : Finset V) (C : ℕ)
    (record : PrefRecord V) (g : BlockGuess (E := ShoreEdge V) Prod.fst Prod.snd
      (H.vertices \ U) F del side C) : Finset (ShoreEdge V) :=
  H.edges.filter (fun e =>
    TouchesPrefix Prod.fst Prod.snd U e ∧
    (TouchesPrefix Prod.fst Prod.snd P e → e∈record.1∪record.2) ∧
    (CrossesPrefix Prod.fst Prod.snd (H.vertices \ U) e → e∈g.cross.val) ∧
    (∀ x : F, e.1=x.val → e∈(g.finalPartners x).val))

theorem allowedOriginal_kept (H : SweepInstance side) (P U F del : Finset V) (C : ℕ)
    (record : PrefRecord V) (g : BlockGuess (E := ShoreEdge V) Prod.fst Prod.snd
      (H.vertices \ U) F del side C) {e : ShoreEdge V}
    (he : e∈allowedOriginal H P U F del C record g) :
    e.1∈U∪g.suffix.kept ∧ e.2∈U∪g.suffix.kept := by
  obtain ⟨hE,hTouch,_,hCross,_⟩ := Finset.mem_filter.mp he
  have hEnds := H.ends e hE
  have hKeepL (h : e.1∉U) : e.1∈g.suffix.kept := by
    have hZ : e.1∈H.vertices \ U := Finset.mem_sdiff.mpr ⟨hEnds.1,h⟩
    have hZ' : e.2∉H.vertices \ U := fun hz => (Finset.mem_sdiff.mp hz).2 (hTouch.resolve_left h)
    have hg := hCross (Or.inl ⟨hZ,hZ'⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨e,hg,by simp [hZ]⟩))
  have hKeepR (h : e.2∉U) : e.2∈g.suffix.kept := by
    have hZ : e.2∈H.vertices \ U := Finset.mem_sdiff.mpr ⟨hEnds.2,h⟩
    have hZ' : e.1∉H.vertices \ U := fun hz => (Finset.mem_sdiff.mp hz).2 (hTouch.resolve_right h)
    have hg := hCross (Or.inr ⟨hZ',hZ⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨e,hg,by simp [hZ']⟩))
  exact ⟨Finset.mem_union.mpr (or_iff_not_imp_left.mpr hKeepL),
    Finset.mem_union.mpr (or_iff_not_imp_left.mpr hKeepR)⟩

/-- The actual recursive graph. Its only artificial edges lie in
the retained suffix. Vertex labels, original retained edges and
both deletion sets are inherited from the parent. -/
def shortenedInstance (H : SweepInstance side) (P U F del : Finset V) (C : ℕ)
    (record : PrefRecord V) (g : BlockGuess (E := ShoreEdge V) Prod.fst Prod.snd
      (H.vertices \ U) F del side C) : SweepInstance side where
  vertices := U∪g.suffix.kept
  edges := allowedOriginal H P U F del C record g∪g.suffix.shortEdges
  ends := fun e he => (Finset.mem_union.mp he).elim (allowedOriginal_kept H P U F del C record g)
    (fun he => by
      have h := g.suffix.shortAdj_kept (Finset.mem_filter.mp he).2.2.2
      exact ⟨Finset.mem_union_right _ h.1,Finset.mem_union_right _ h.2⟩)
  bipartite := fun e he => (Finset.mem_union.mp he).elim
    (fun he => H.bipartite e (Finset.mem_filter.mp he).1)
    (fun he => ⟨(Finset.mem_filter.mp he).2.1,(Finset.mem_filter.mp he).2.2.1⟩)

theorem shortened_vertices_subset (H : SweepInstance side) (P U F del : Finset V) (C : ℕ)
    (record : PrefRecord V) (g : BlockGuess (E := ShoreEdge V) Prod.fst Prod.snd
      (H.vertices \ U) F del side C) (hU : U⊆H.vertices) :
    (shortenedInstance H P U F del C record g).vertices⊆H.vertices := by
  have hm := suffixMarks_subset Prod.fst Prod.snd (H.vertices \ U) g.cross.val del
    (fun e he => (g.crossing e he).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2))
  exact Finset.union_subset hU ((g.suffix.kept_subset hm).trans (Finset.sdiff_subset))

theorem shortened_keeps_deletions (H : SweepInstance side) (P U F del : Finset V) (C : ℕ)
    (record : PrefRecord V) (g : BlockGuess (E := ShoreEdge V) Prod.fst Prod.snd
      (H.vertices \ U) F del side C) (hDel : del⊆H.vertices) :
    del⊆(shortenedInstance H P U F del C record g).vertices := by
  intro x hx
  by_cases h : x∈U
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_inter.mpr ⟨hx,Finset.mem_sdiff.mpr ⟨hDel hx,h⟩⟩)))

theorem shortened_original_prefix (H : SweepInstance side) (P U F del : Finset V) (C : ℕ)
    (record : PrefRecord V) (g : BlockGuess (E := ShoreEdge V) Prod.fst Prod.snd
      (H.vertices \ U) F del side C) {e : ShoreEdge V}
    (he : e∈(shortenedInstance H P U F del C record g).edges)
    (hU : TouchesPrefix Prod.fst Prod.snd U e) : e∈allowedOriginal H P U F del C record g := by
  refine (Finset.mem_union.mp he).resolve_right (fun h => ?_)
  have hKept := g.suffix.shortAdj_kept (Finset.mem_filter.mp h).2.2.2
  have hm := suffixMarks_subset Prod.fst Prod.snd (H.vertices \ U) g.cross.val del
    (fun e he => (g.crossing e he).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2))
  have hZ := g.suffix.kept_subset hm
  exact hU.elim (Finset.mem_sdiff.mp (hZ hKept.1)).2 (Finset.mem_sdiff.mp (hZ hKept.2)).2

theorem shortened_return_prefix (H : SweepInstance side) (P U F del A : Finset V) (C : ℕ)
    (record : PrefRecord V) (g : BlockGuess (E := ShoreEdge V) Prod.fst Prod.snd
      (H.vertices \ U) F del side C) (M : Finset (ShoreEdge V))
    (hM : (shortenedInstance H P U F del C record g).feasible A M) (hU : U⊆H.vertices) :
    let S := prefixEdges Prod.fst Prod.snd U M
    S⊆H.edges ∧ PrefixMatching Prod.fst Prod.snd U (H.absent A) S := by
  let H' := shortenedInstance H P U F del C record g
  let S := prefixEdges Prod.fst Prod.snd U M
  have hR := prefixEdges_is_record Prod.fst Prod.snd U (H'.absent A) M hM.2
  refine ⟨fun e he => ?_,⟨hR.touches,?_⟩⟩
  · obtain ⟨hm,ht⟩ := Finset.mem_filter.mp he
    exact (Finset.mem_filter.mp (shortened_original_prefix H P U F del C record g (hM.1 hm) ht)).1
  · intro x hx
    have hx' : x∈H'.vertices := Finset.mem_union_left _ hx
    have h := hR.covered x hx
    simpa [SweepInstance.absent,hx',hU hx] using h

end PmrLogGap.Boundary
