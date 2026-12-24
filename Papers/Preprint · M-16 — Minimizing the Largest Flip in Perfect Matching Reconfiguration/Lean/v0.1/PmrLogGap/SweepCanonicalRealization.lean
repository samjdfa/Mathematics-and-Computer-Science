import PmrLogGap.SweepDriver

namespace PmrLogGap.Boundary

variable {V : Type*} [Fintype V] [LinearOrder V] [LinearOrder (ShoreEdge V)] [LinearOrder (PrefRecord V)]
  {side : V → Bool}

def originalEdgeEmbedding (H : SweepInstance side) : H.edges ↪ ShoreEdge V :=
  ⟨Subtype.val,Subtype.val_injective⟩

def restrictedLabels (H : SweepInstance side) (M : Finset (ShoreEdge V)) : Finset H.edges :=
  Finset.univ.filter (fun e => e.val∈M)

theorem restrictedLabels_exact (H : SweepInstance side) (M : Finset (ShoreEdge V)) :
    (restrictedLabels H M).map (originalEdgeEmbedding H)=M∩H.edges := by
  ext e
  simp only [restrictedLabels,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter]
  exact ⟨fun ⟨f,h,he⟩ => ⟨he ▸ h,he ▸ f.property⟩,fun ⟨hm,he⟩ => ⟨⟨e,he⟩,hm,rfl⟩⟩

theorem restrictedLabels_cover (H : SweepInstance side) (A : Finset V)
    (M : Finset (ShoreEdge V)) (h : H.feasible A M) :
    CoversExactly (Prod.fst ∘ originalEdgeEmbedding H) (Prod.snd ∘ originalEdgeEmbedding H)
      (H.absent A) (restrictedLabels H M) := by
  intro v
  rw [← incident_map_card (Prod.fst ∘ originalEdgeEmbedding H) (Prod.snd ∘ originalEdgeEmbedding H)
    Prod.fst Prod.snd (originalEdgeEmbedding H) (fun _ => rfl) (fun _ => rfl),restrictedLabels_exact,
    Finset.inter_eq_left.mpr h.1,h.2]

theorem allowed_edge_label_shores (H : SweepInstance side) (e : H.edges) :
    side ((Prod.fst ∘ originalEdgeEmbedding H) e)=true ∧
      side ((Prod.snd ∘ originalEdgeEmbedding H) e)=false :=
  H.bipartite e.val e.property

variable {Z marks : Finset V} {arc : Z → Z → Prop} {marked : Z → Prop}

open MarkedPathInventory

/-- The endpoint and parity information in the canonical guess
completely identifies the vertices it retains and its artificial
edge relation. -/
theorem canonical_suffix_shape (I : MarkedPathInventory arc marked) (side : V → Bool)
    (hm : ∀ x : Z, x.val∈marks ↔ marked x)
    (hSide : ∀ a b : Z, arc a b → side a.val≠side b.val)
    (D : SuffixGuess Z marks side)
    (hD : ∀ x y j, D.partner x=some (y,j) ↔ ∃ s : Source arc marked,
        j=I.pathMiddle s ∧
        ((x=I.firstMark hm s ∧ y=I.lastMark hm s) ∨
          (x=I.lastMark hm s ∧ y=I.firstMark hm s))) :
    (∀ x, x∈D.kept ↔ x∈marks ∨ ∃ s a, I.pathMiddle s=some a ∧ x=a.val) ∧
    (∀ x y, D.ShortAdj x y ↔
      ∃ s : Source arc marked,
        let a := (I.firstMark hm s).val
        let b := (I.lastMark hm s).val
        match I.pathMiddle s with
        | none => (x=a ∧ y=b) ∨ (x=b ∧ y=a)
        | some v => ((x=a ∨ x=b) ∧ y=v.val) ∨ (x=v.val ∧ (y=a ∨ y=b))) := by
  classical
  let a := I.firstMark hm
  let b := I.lastMark hm
  let mid := I.pathMiddle
  have hPartner (s : Source arc marked) :
      D.partner (a s)=some (b s,mid s) ∧ D.partner (b s)=some (a s,mid s) :=
    ⟨(hD _ _ _).mpr ⟨s,rfl,Or.inl ⟨rfl,rfl⟩⟩,
      (hD _ _ _).mpr ⟨s,rfl,Or.inr ⟨rfl,rfl⟩⟩⟩
  constructor
  · intro x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hm'|h
      · exact Or.inl hm'
      · obtain ⟨y,_,hy⟩ := Finset.mem_biUnion.mp h
        cases he : D.partner y with
        | none => simp [he] at hy
        | some q =>
          obtain ⟨t,v⟩ := q
          cases v with
          | none => simp [he] at hy
          | some v =>
            have hx : x=v.val := by simpa [he] using hy
            obtain ⟨s,hs,_⟩ := (hD y t (some v)).mp he
            exact Or.inr ⟨s,v,hs.symm,hx⟩
    · rintro (h|⟨s,v,hv,rfl⟩)
      · exact Finset.mem_union_left _ h
      · apply Finset.mem_union_right
        apply Finset.mem_biUnion.mpr
        have hp := (hPartner s).1
        change D.partner (a s)=some (b s,I.pathMiddle s) at hp
        rw [hv] at hp
        exact ⟨a s,Finset.mem_univ _,by simp [hp]⟩
  · intro x y
    constructor
    · rintro (⟨u,v,h,rfl,rfl⟩|⟨u,v,j,h,hxy⟩)
      · obtain ⟨s,hs,huv⟩ := (hD u v none).mp h
        refine ⟨s,?_⟩
        rw [← hs]
        exact huv.elim (fun ⟨ha,hb⟩ => Or.inl ⟨congrArg Subtype.val ha,congrArg Subtype.val hb⟩)
          (fun ⟨ha,hb⟩ => Or.inr ⟨congrArg Subtype.val ha,congrArg Subtype.val hb⟩)
      · obtain ⟨s,hs,huv⟩ := (hD u v (some j)).mp h
        refine ⟨s,?_⟩
        rw [← hs]
        have hu : u.val=(a s).val ∨ u.val=(b s).val := huv.imp
          (fun h => congrArg Subtype.val h.1) (fun h => congrArg Subtype.val h.1)
        exact hxy.elim (fun ⟨h₁,h₂⟩ => Or.inl ⟨hu.imp (h₁.trans) (h₁.trans),h₂⟩)
          (fun ⟨h₁,h₂⟩ => Or.inr ⟨h₁,hu.imp (h₂.trans) (h₂.trans)⟩)
    · rintro ⟨s,h⟩
      change (match mid s with
        | none => (x=(a s).val ∧ y=(b s).val) ∨ (x=(b s).val ∧ y=(a s).val)
        | some v => ((x=(a s).val ∨ x=(b s).val) ∧ y=v.val) ∨
          (x=v.val ∧ (y=(a s).val ∨ y=(b s).val))) at h
      obtain ⟨hp,hp'⟩ := hPartner s
      cases hs : mid s with
      | none =>
        rw [hs] at h hp hp'
        exact h.elim (fun h => Or.inl ⟨a s,b s,hp,h⟩)
          (fun h => Or.inl ⟨b s,a s,hp',h⟩)
      | some j =>
        rw [hs] at h hp hp'
        rcases h with ⟨h|h,h'⟩|⟨h,h'|h'⟩
        · exact Or.inr ⟨a s,b s,j,hp,Or.inl ⟨h,h'⟩⟩
        · exact Or.inr ⟨b s,a s,j,hp',Or.inl ⟨h,h'⟩⟩
        · exact Or.inr ⟨a s,b s,j,hp,Or.inr ⟨h,h'⟩⟩
        · exact Or.inr ⟨b s,a s,j,hp',Or.inr ⟨h,h'⟩⟩

end PmrLogGap.Boundary
