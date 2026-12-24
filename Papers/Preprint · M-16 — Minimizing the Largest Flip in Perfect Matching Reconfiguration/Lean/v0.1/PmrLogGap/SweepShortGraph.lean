import PmrLogGap.SweepCoverageLift

namespace PmrLogGap.Boundary

variable {V E I : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] [DecidableEq I] [Fintype I]

/-- Forced shortening positions in a path with n+1 edges.
The endpoints are retained and the first interior is retained
exactly when an even path is replaced by two edges. -/
def shortcutPosition (n : ℕ) (i : Fin (n%2+2)) : Fin (n+2) :=
  if h : i.val=0 then 0 else
    if h' : i.val=n%2+1 then Fin.last (n+1) else
      ⟨1,by omega⟩

theorem shortcutPosition_first (n : ℕ) : shortcutPosition n 0=0 := by
  simp [shortcutPosition]

theorem shortcutPosition_last (n : ℕ) : shortcutPosition n (Fin.last (n%2+1))=Fin.last (n+1) := by
  have hp : n%2+1≠0 := by omega
  simp [shortcutPosition,hp]

theorem shortcutPosition_middle (n : ℕ) (h : n%2=1) : shortcutPosition n 1=1 := by
  have hOne : (1 : Fin (n%2+2)).val=1 := by simp
  simp [shortcutPosition,h,hOne]

theorem shortcutPosition_injective (n : ℕ) : Function.Injective (shortcutPosition n) := by
  intro i j h
  have hMod : n%2=0 ∨ n%2=1 := by omega
  rcases hMod with h₀|h₁
  · have hi : i=0 ∨ i=Fin.last (n%2+1) := by
      have hn := i.isLt
      by_cases he : i.val=0
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (Fin.ext (by simp; omega))
    have hj : j=0 ∨ j=Fin.last (n%2+1) := by
      have hn := j.isLt
      by_cases he : j.val=0
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (Fin.ext (by simp; omega))
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      simp only [shortcutPosition_first,shortcutPosition_last] at h
    · rfl
    · have ha := congrArg Fin.val h
      simp at ha
    · have ha := congrArg Fin.val h
      simp at ha
    · rfl
  · have elim (i : Fin (n%2+2)) : i=0 ∨ i=1 ∨ i=Fin.last (n%2+1) := by
      have hi := i.isLt
      rcases (show i.val=0 ∨ i.val=1 ∨ i.val=n%2+1 by omega) with h|h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext (by simpa using h)))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases elim i with rfl|rfl|rfl <;> rcases elim j with rfl|rfl|rfl <;>
      simp only [shortcutPosition_first,shortcutPosition_last,shortcutPosition_middle _ h₁] at h
    all_goals first | rfl | have ha := congrArg Fin.val h; simp at ha; omega

def shortGraphVertex {l r : E → V} {n : ℕ} (P : SuffixPath l r n) : Fin (n%2+2) ↪ V :=
  ⟨fun i => P.vertex (shortcutPosition n i),P.vertex.injective.comp (shortcutPosition_injective n)⟩

theorem shortGraph_vertex_range {l r : E → V} {n : ℕ} (P : SuffixPath l r n) (x : V) :
    x∈Set.range (shortGraphVertex P) ↔
      x=P.vertex 0 ∨ x=P.vertex (Fin.last (n+1)) ∨ (n%2=1 ∧ x=P.vertex 1) := by
  constructor
  · rintro ⟨i,rfl⟩
    by_cases h₀ : i.val=0
    · exact Or.inl (by rw [show i=0 from Fin.ext h₀]; simp [shortGraphVertex,shortcutPosition_first])
    · by_cases h₁ : i.val=n%2+1
      · exact Or.inr (Or.inl (by rw [show i=Fin.last (n%2+1) from Fin.ext h₁];
          simp [shortGraphVertex,shortcutPosition_last]))
      · have hM : n%2=1 := by have := i.isLt; omega
        have hI : i=1 := Fin.ext (by have := i.isLt; simp; omega)
        exact Or.inr (Or.inr ⟨hM,by rw [hI]; simp [shortGraphVertex,shortcutPosition_middle,hM]⟩)
  · rintro (rfl|rfl|⟨h,rfl⟩)
    · exact ⟨0,by simp [shortGraphVertex,shortcutPosition_first]⟩
    · exact ⟨Fin.last (n%2+1),by simp [shortGraphVertex,shortcutPosition_last]⟩
    · exact ⟨1,by simp [shortGraphVertex,shortcutPosition_middle,h]⟩

abbrev ShortGraphEdge (E I : Type*) (n : I → ℕ) := E ⊕ (Σ i : I, Fin (n i%2+1))

def shortGraphLeft (l r : E → V) (side : V → Bool) (n : I → ℕ)
    (P : ∀ i, SuffixPath l r (n i)) : ShortGraphEdge E I n → V
  | .inl e => l e
  | .inr ⟨i,j⟩ =>
    let v := shortGraphVertex (P i)
    if side (v j.castSucc) then v j.castSucc else v j.succ

def shortGraphRight (l r : E → V) (side : V → Bool) (n : I → ℕ)
    (P : ∀ i, SuffixPath l r (n i)) : ShortGraphEdge E I n → V
  | .inl e => r e
  | .inr ⟨i,j⟩ =>
    let v := shortGraphVertex (P i)
    if side (v j.castSucc) then v j.succ else v j.castSucc

def shortGraphPath (l r : E → V) (side : V → Bool) (n : I → ℕ)
    (P : ∀ i, SuffixPath l r (n i)) (i : I) :
    SuffixPath (shortGraphLeft l r side n P) (shortGraphRight l r side n P) (n i%2) where
  vertex := shortGraphVertex (P i)
  edge := ⟨fun j => .inr ⟨i,j⟩,fun j k h => eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2⟩
  endpoints j := by
    simp only [shortGraphLeft,shortGraphRight]
    split
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩

theorem shortcut_edges_opposite {l r : E → V} {n : ℕ} (P : SuffixPath l r n) (side : V → Bool)
    (hL : ∀ e, side (l e)=true) (hR : ∀ e, side (r e)=false)
    (j : Fin (n%2+1)) :
    side (shortGraphVertex P j.castSucc)≠side (shortGraphVertex P j.succ) := by
  have hTransit (i : Fin (n+1)) : side (P.vertex i.succ)= !(side (P.vertex i.castSucc)) := by
    rcases P.endpoints i with ⟨h,h'⟩|⟨h,h'⟩ <;> simp [← h,← h',hL,hR]
  have phase (i : Fin (n+2)) : side (P.vertex i)=pathPhase (side (P.vertex 0)) i.val := by
    induction i using Fin.induction with
    | zero => simp [pathPhase]
    | succ i ih =>
      rw [hTransit,ih]
      have hCases : i.val%2=0 ∨ i.val%2=1 := by omega
      rcases hCases with h|h
      · have h' : i.succ.val%2≠0 := by change (i.val+1)%2≠0; omega
        simp [pathPhase,h,h']
      · have h' : i.succ.val%2=0 := by change (i.val+1)%2=0; omega
        simp [pathPhase,h,h']
  have shortPhase (i : Fin (n%2+2)) :
      side (shortGraphVertex P i)=pathPhase (side (P.vertex 0)) i.val := by
    change side (P.vertex (shortcutPosition n i))=_
    rw [phase]
    unfold pathPhase shortcutPosition
    split
    · rename_i h
      simp [h]
    · rename_i h
      split
      · rename_i h'
        have hM : (n+1)%2=(n%2+1)%2 := by omega
        simp [h',hM]
      · rename_i h'
        have hi : i.val=1 := by have := i.isLt; omega
        simp [hi]
  rw [shortPhase,shortPhase]
  have hCases : j.val%2=0 ∨ j.val%2=1 := by omega
  rcases hCases with h|h
  · have h' : j.succ.val%2≠0 := by change (j.val+1)%2≠0; omega
    cases side (P.vertex 0) <;> simp [pathPhase,h,h']
  · have h' : j.succ.val%2=0 := by change (j.val+1)%2=0; omega
    cases side (P.vertex 0) <;> simp [pathPhase,h,h']

/-- The canonical short-edge labels have the induced endpoint
shore orientation, independently of the orientation in which
their original path was enumerated. -/
theorem shortGraph_bipartite (l r : E → V) (side : V → Bool) (n : I → ℕ)
    (P : ∀ i, SuffixPath l r (n i)) (hL : ∀ e, side (l e)=true) (hR : ∀ e, side (r e)=false)
    (e : ShortGraphEdge E I n) :
    side (shortGraphLeft l r side n P e)=true ∧ side (shortGraphRight l r side n P e)=false := by
  cases e with
  | inl e => exact ⟨hL e,hR e⟩
  | inr e =>
    obtain ⟨i,j⟩ := e
    have h := shortcut_edges_opposite (P i) side hL hR j
    simp only [shortGraphLeft,shortGraphRight]
    cases h₀ : side (shortGraphVertex (P i) j.castSucc) <;>
      cases h₁ : side (shortGraphVertex (P i) j.succ) <;> simp_all

/-- Kept vertices consist of the vertices of original processed
blocks, marked suffix endpoints, and the designated intermediate
vertices of even suffix paths. The resulting graph matches the
coverage transport's retained-vertex specification. -/
theorem shortGraph_is_shortening (l r : E → V) (side : V → Bool) (n : I → ℕ)
    (P : ∀ i, SuffixPath l r (n i)) (kept : Finset V)
    (hD : Pairwise (fun i j => Disjoint (Set.range (P i).vertex) (Set.range (P j).vertex)))
    (hKept : ∀ i x, x∈Set.range (P i).vertex →
      (x∈kept ↔ x=(P i).vertex 0 ∨ x=(P i).vertex (Fin.last (n i+1)) ∨
        (n i%2=1 ∧ x=(P i).vertex 1))) :
    Nonempty (SuffixShortening (I := I) (kept := kept) l r
      (shortGraphLeft l r side n P) (shortGraphRight l r side n P)) := by
  refine ⟨⟨n,P,shortGraphPath l r side n P,?_,?_,?_,hD⟩⟩
  · intro i
    change (P i).vertex 0=(P i).vertex (shortcutPosition _ 0)
    rw [shortcutPosition_first]
  · intro i
    change (P i).vertex _=(P i).vertex (shortcutPosition _ (Fin.last _))
    rw [shortcutPosition_last]
  · intro i x
    change x∈Set.range (shortGraphVertex (P i)) ↔ x∈kept ∧ x∈Set.range (P i).vertex
    constructor
    · rintro ⟨j,rfl⟩
      have hP : shortGraphVertex (P i) j∈Set.range (P i).vertex := ⟨shortcutPosition (n i) j,rfl⟩
      exact ⟨(hKept i _ hP).mpr ((shortGraph_vertex_range _ _).mp ⟨j,rfl⟩),hP⟩
    · rintro ⟨hK,hP⟩
      exact (shortGraph_vertex_range _ _).mpr ((hKept i x hP).mp hK)

end PmrLogGap.Boundary
