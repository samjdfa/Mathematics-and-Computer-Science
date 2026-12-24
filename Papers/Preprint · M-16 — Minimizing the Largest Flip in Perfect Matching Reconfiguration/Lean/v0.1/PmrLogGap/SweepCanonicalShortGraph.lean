import PmrLogGap.SweepCanonicalBlockGuess

namespace PmrLogGap.Boundary

variable {V : Type*} [Fintype V] [LinearOrder V] [LinearOrder (ShoreEdge V)] [LinearOrder (PrefRecord V)]
  {side : V → Bool} {H : SweepInstance side} {U F A B : Finset V} {C : ℕ}
  {q : SolvedPair H A B}

namespace CanonicalBlockGuess

variable (D : CanonicalBlockGuess H U F A B C q)

abbrev Source := SourceFor H (H.vertices \ U) A B q
abbrev len (s : Source (q := q) (U := U)) := (D.inventory.component s).extra
abbrev l := Prod.fst ∘ originalEdgeEmbedding H
abbrev r := Prod.snd ∘ originalEdgeEmbedding H
abbrev Label := ShortGraphEdge H.edges (Source (q := q) (U := U)) D.len

abbrev shortLeft : D.Label → V := shortGraphLeft l r side D.len D.path
abbrev shortRight : D.Label → V := shortGraphRight l r side D.len D.path
abbrev shortPath (s : Source (q := q) (U := U)) := shortGraphPath l r side D.len D.path s

theorem path_disjoint :
    Pairwise (fun s t => Disjoint (Set.range (D.path s).vertex) (Set.range (D.path t).vertex)) := by
  intro s t he
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  have h : (D.inventory.component s).vertex i=(D.inventory.component t).vertex j :=
    Subtype.ext ((D.vertices_exact s i).symm.trans (hi.trans (hj.symm.trans (D.vertices_exact t j))))
  exact Set.disjoint_left.mp (D.inventory.range_disjoint he)
    (show (D.inventory.component s).vertex i∈Set.range (D.inventory.component s).vertex from ⟨i,rfl⟩)
    (h.symm ▸ (show (D.inventory.component t).vertex j∈Set.range (D.inventory.component t).vertex from ⟨j,rfl⟩))

theorem canonical_first (s : Source (q := q) (U := U)) :
    (D.inventory.firstMark D.mark_exact s).val=(D.path s).vertex 0 := by
  rw [D.vertices_exact,(D.inventory.component s).first]
  rfl

theorem canonical_last (s : Source (q := q) (U := U)) :
    (D.inventory.lastMark D.mark_exact s).val=(D.path s).vertex (Fin.last (D.len s+1)) :=
  (D.vertices_exact s _).symm

theorem canonical_middle (s : Source (q := q) (U := U)) {x : (H.vertices \ U)}
    (h : D.inventory.pathMiddle s=some x) :
    x.val=(D.path s).vertex 1 ∧ D.len s%2=1 := by
  obtain ⟨hx,_⟩ := D.inventory.pathMiddle_inside s x h
  refine ⟨(congrArg Subtype.val hx).trans (D.vertices_exact s 1).symm,?_⟩
  unfold MarkedPathInventory.pathMiddle at h
  split at h
  · contradiction
  · rename_i hn
    have hm := Nat.mod_lt (D.len s) (by decide : 0<2)
    exact by omega

theorem canonical_middle_of_odd (s : Source (q := q) (U := U)) (h : D.len s%2=1) :
    D.inventory.pathMiddle s=some ((D.inventory.component s).vertex 1) := by
  unfold MarkedPathInventory.pathMiddle
  rw [if_neg (by change D.len s%2≠0; omega)]

theorem on_path_kept_iff (s : Source (q := q) (U := U)) (x : V)
    (h : x∈Set.range (D.path s).vertex) :
    x∈D.guess.suffix.kept ↔ x=(D.path s).vertex 0 ∨
      x=(D.path s).vertex (Fin.last (D.len s+1)) ∨ (D.len s%2=1 ∧ x=(D.path s).vertex 1) := by
  have hShape := canonical_suffix_shape D.inventory side D.mark_exact
    (suffix_arc_opposite_shores l r _ _ _ side
      (fun e => (allowed_edge_label_shores H e).1) (fun e => (allowed_edge_label_shores H e).2))
    D.guess.suffix D.partner_exact
  rw [hShape.1]
  constructor
  · rintro (hm|⟨t,a,ha,he⟩)
    · obtain ⟨i,rfl⟩ := h
      have hv : SuffixMarked l r (H.vertices \ U) (restrictedLabels H q.pair.1)
          (restrictedLabels H q.pair.2) (H.absent A) (H.absent B)
          ((D.inventory.component s).vertex i) := (D.mark_exact _).mp (D.vertices_exact s i ▸ hm)
      by_cases hi : i=0
      · exact Or.inl (congrArg (D.path s).vertex hi)
      · by_cases hj : i=Fin.last (D.len s+1)
        · exact Or.inr (Or.inl (congrArg (D.path s).vertex hj))
        · have h₀ : 0<i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
          have h₁ : i.val<D.len s+1 := by
            have h := i.isLt
            by_contra hn
            exact hj (Fin.ext (by simp; omega))
          exact ((D.inventory.component s).interior i h₀ h₁ hv).elim
    · have hmid := D.canonical_middle t ha
      have hts : t=s := by
        by_contra hn
        exact Set.disjoint_left.mp (D.path_disjoint hn) (show x∈Set.range (D.path t).vertex from
          ⟨1,(he.trans hmid.1).symm⟩) h
      subst t
      exact Or.inr (Or.inr ⟨hmid.2,he.trans hmid.1⟩)
  · rintro (rfl|rfl|⟨h,rfl⟩)
    · exact Or.inl (D.canonical_first s ▸ (D.inventory.firstMark D.mark_exact s).property)
    · exact Or.inl (D.canonical_last s ▸ (D.inventory.lastMark D.mark_exact s).property)
    · exact Or.inr ⟨s,_,D.canonical_middle_of_odd s h,D.vertices_exact s 1⟩

def kept : Finset V := (U∪D.guess.suffix.kept) ∪ (Finset.univ \ H.vertices)

theorem kept_path_iff (s : Source (q := q) (U := U)) (x : V)
    (h : x∈Set.range (D.path s).vertex) :
    x∈D.kept ↔ x=(D.path s).vertex 0 ∨
      x=(D.path s).vertex (Fin.last (D.len s+1)) ∨ (D.len s%2=1 ∧ x=(D.path s).vertex 1) := by
  have hz : x∈H.vertices \ U := by
    obtain ⟨i,rfl⟩ := h
    rw [D.vertices_exact]
    exact ((D.inventory.component s).vertex i).property
  obtain ⟨hv,hu⟩ := Finset.mem_sdiff.mp hz
  simpa [kept,hu,hv] using D.on_path_kept_iff s x h

noncomputable def shortening :
    SuffixShortening (I := Source (q := q) (U := U))
      (kept := D.kept) l r D.shortLeft D.shortRight := by
  refine ⟨D.len,D.path,D.shortPath,?_,?_,?_,D.path_disjoint⟩
  · intro i
    change (D.path i).vertex 0=(D.path i).vertex (shortcutPosition _ 0)
    rw [shortcutPosition_first]
  · intro i
    change (D.path i).vertex _=(D.path i).vertex (shortcutPosition _ (Fin.last _))
    rw [shortcutPosition_last]
  · intro i x
    change x∈Set.range (shortGraphVertex (D.path i)) ↔ _
    constructor
    · rintro ⟨j,rfl⟩
      have hP : shortGraphVertex (D.path i) j∈Set.range (D.path i).vertex :=
        ⟨shortcutPosition (D.len i) j,rfl⟩
      exact ⟨(D.kept_path_iff i _ hP).mpr ((shortGraph_vertex_range _ _).mp ⟨j,rfl⟩),hP⟩
    · rintro ⟨hK,hP⟩
      exact (shortGraph_vertex_range _ _).mpr ((D.kept_path_iff i x hP).mp hK)

theorem shortPath_shores (s : Source (q := q) (U := U)) (i : Fin (D.len s%2+1)) :
    side (D.shortLeft ((D.shortPath s).edge i))=true ∧
      side (D.shortRight ((D.shortPath s).edge i))=false :=
  shortGraph_bipartite l r side D.len D.path
    (fun e => (allowed_edge_label_shores H e).1) (fun e => (allowed_edge_label_shores H e).2) _

theorem shortPath_in_suffix (s : Source (q := q) (U := U)) (i : Fin (D.len s%2+1)) :
    D.shortLeft ((D.shortPath s).edge i)∈H.vertices \ U ∧
      D.shortRight ((D.shortPath s).edge i)∈H.vertices \ U := by
  have hv (i : Fin (D.len s%2+2)) : (D.shortPath s).vertex i∈H.vertices \ U := by
    change (D.path s).vertex (shortcutPosition (D.len s) i)∈_
    rw [D.vertices_exact]
    exact ((D.inventory.component s).vertex _).property
  rcases (D.shortPath s).endpoints i with ⟨h,h'⟩|⟨h,h'⟩
  · exact ⟨h.symm ▸ hv _,h'.symm ▸ hv _⟩
  · exact ⟨h.symm ▸ hv _,h'.symm ▸ hv _⟩

private theorem parity_shortPath_steps (s : Source (q := q) (U := U)) (x y : V) :
    (∃ i : Fin (D.len s%2+1),
      (x=(D.shortPath s).vertex i.castSucc ∧ y=(D.shortPath s).vertex i.succ) ∨
        (x=(D.shortPath s).vertex i.succ ∧ y=(D.shortPath s).vertex i.castSucc)) ↔
      (let a := (D.inventory.firstMark D.mark_exact s).val
       let b := (D.inventory.lastMark D.mark_exact s).val
       match D.inventory.pathMiddle s with
       | none => (x=a ∧ y=b) ∨ (x=b ∧ y=a)
       | some j => ((x=a ∨ x=b) ∧ y=j.val) ∨ (x=j.val ∧ (y=a ∨ y=b))) := by
  let R := D.shortPath s
  have hFirst : R.vertex 0=(D.inventory.firstMark D.mark_exact s).val := by
    change shortGraphVertex (D.path s) 0=_
    rw [D.canonical_first]
    simp [shortGraphVertex,shortcutPosition_first]
  have hLast : R.vertex (Fin.last (D.len s%2+1))=(D.inventory.lastMark D.mark_exact s).val := by
    change shortGraphVertex (D.path s) (Fin.last (D.len s%2+1))=_
    rw [D.canonical_last]
    simp [shortGraphVertex,shortcutPosition_last]
  have hn : D.len s%2=0 ∨ D.len s%2=1 := by omega
  change (∃ i, _ i) ↔ _
  rcases hn with h0|h1
  · have hM : D.inventory.pathMiddle s=none := by
      unfold MarkedPathInventory.pathMiddle
      exact if_pos h0
    have hEnd : (0:Fin (D.len s%2+1)).succ=Fin.last (D.len s%2+1) := Fin.ext (by simp; omega)
    simp only [hM]
    constructor
    · rintro ⟨i,hi⟩
      have hi' : i=0 := Fin.ext (by have := i.isLt; simp; omega)
      subst i
      simpa [R,hEnd,show R.vertex 0=(D.inventory.firstMark D.mark_exact s).val from hFirst,hLast] using hi
    · intro h
      exact ⟨0,by simpa [R,hEnd,show R.vertex 0=(D.inventory.firstMark D.mark_exact s).val from hFirst,hLast] using h⟩
  · let j := (D.inventory.component s).vertex 1
    have hM := D.canonical_middle_of_odd s h1
    have hMid : R.vertex 1=j.val := by
      change shortGraphVertex (D.path s) 1=j.val
      rw [show shortGraphVertex (D.path s) 1=(D.path s).vertex 1 by
        simp [shortGraphVertex,shortcutPosition_middle _ h1],D.vertices_exact]
      rfl
    have hs₁ : (0:Fin (D.len s%2+1)).succ=1 := Fin.ext (by simp; omega)
    have hs₂ : (Fin.last (D.len s%2)).castSucc=1 := Fin.ext (by simp; omega)
    have hs₃ : (Fin.last (D.len s%2)).succ=Fin.last (D.len s%2+1) := Fin.ext rfl
    rw [hM]
    constructor
    · rintro ⟨i,hi⟩
      by_cases h : i=0
      · subst i
        change (x=R.vertex (0:Fin (D.len s%2+1)).castSucc ∧ y=R.vertex (0:Fin (D.len s%2+1)).succ) ∨
          _ at hi
        rw [show (0:Fin (D.len s%2+1)).castSucc=0 from Fin.ext rfl,hs₁,hFirst,hMid] at hi
        tauto
      · have h' : i=Fin.last (D.len s%2) := Fin.ext (by
          have hi' := i.isLt
          have h0 : i.val≠0 := fun he => h (Fin.ext he)
          simp
          omega)
        subst i
        change (x=R.vertex (Fin.last (D.len s%2)).castSucc ∧ y=R.vertex (Fin.last (D.len s%2)).succ) ∨
          _ at hi
        rw [hs₂,hs₃,hMid,hLast] at hi
        tauto
    · rintro (⟨h|h,h'⟩|⟨h,h'|h'⟩)
      · exact ⟨0,Or.inl ⟨h.trans hFirst.symm,h'.trans (hs₁ ▸ hMid).symm⟩⟩
      · exact ⟨Fin.last _,Or.inr ⟨h.trans (hs₃ ▸ hLast).symm,h'.trans (hs₂ ▸ hMid).symm⟩⟩
      · exact ⟨0,Or.inr ⟨h.trans (hs₁ ▸ hMid).symm,h'.trans hFirst.symm⟩⟩
      · exact ⟨Fin.last _,Or.inl ⟨h.trans (hs₂ ▸ hMid).symm,h'.trans (hs₃ ▸ hLast).symm⟩⟩

theorem suffixEdges_exact (x y : V) : D.guess.suffix.ShortAdj x y ↔
    ∃ s : Source (q := q) (U := U), ∃ i : Fin (D.len s%2+1),
      (x=D.shortLeft ((D.shortPath s).edge i) ∧ y=D.shortRight ((D.shortPath s).edge i)) ∨
      (x=D.shortRight ((D.shortPath s).edge i) ∧ y=D.shortLeft ((D.shortPath s).edge i)) := by
  have hShape := canonical_suffix_shape D.inventory side D.mark_exact
    (suffix_arc_opposite_shores l r _ _ _ side
      (fun e => (allowed_edge_label_shores H e).1) (fun e => (allowed_edge_label_shores H e).2))
    D.guess.suffix D.partner_exact
  rw [hShape.2]
  apply exists_congr
  intro s
  rw [← D.parity_shortPath_steps s x y]
  apply exists_congr
  intro i
  rcases (D.shortPath s).endpoints i with ⟨hL,hR⟩|⟨hL,hR⟩ <;>
    simp [hL,hR,or_comm]

end CanonicalBlockGuess
end PmrLogGap.Boundary
