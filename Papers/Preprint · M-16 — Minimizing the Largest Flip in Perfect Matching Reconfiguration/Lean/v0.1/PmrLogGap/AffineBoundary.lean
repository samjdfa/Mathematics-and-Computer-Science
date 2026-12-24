import PmrLogGap.AffineCoreMinimum
import PmrLogGap.EarValue

namespace PmrLogGap.Affine.Core

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

def coreTerminal (h : 0<v+q) : C (occ := occ) (lit := lit) (g := g) :=
  separator ⟨0,h⟩

abbrev Nonterminal (h : 0<v+q) :=
  {x : CoreShore occ lit g // x≠coreTerminal h}

noncomputable def terminalLabels (h : 0<v+q) :
    Option (Nonterminal (occ := occ) (lit := lit) (g := g) h) ≃ C := by
  classical
  refine ⟨fun x => x.elim (coreTerminal h) Subtype.val,fun x =>
    if hx : x=coreTerminal h then none else some ⟨x,hx⟩,?_,?_⟩
  · rintro (_|x) <;> simp_all
  · intro x
    by_cases hX : x=coreTerminal h <;> simp [hX]

/-- The black shore is the original right shore, so the terminal
order agrees with the path's direction through the core. -/
def boundaryAdj (F : Incidence occ lit) (h : 0<v+q)
    (b w : Option (Nonterminal (occ := occ) (lit := lit) (g := g) h)) : Prop :=
  Edge F (terminalLabels h w) (terminalLabels h b)

private theorem alternate_shores (F : Incidence occ lit) {n : ℕ}
    (P : SimpleTrack (Undirected (g := g) F) n)
    (hStart : ∃ x, P.at 0=Sum.inr x) (j : ℕ) (hj : j≤n) :
    if j%2=0 then ∃ x, P.at j=Sum.inr x else ∃ x, P.at j=Sum.inl x := by
  induction j with
  | zero => simpa using hStart
  | succ j ih =>
    have hStep := P.step j (by omega)
    have hh := ih (by omega)
    by_cases he : j%2=0
    · rw [if_pos he] at hh
      obtain ⟨x,hx⟩ := hh
      rw [hx] at hStep
      rw [if_neg (by omega : (j+1)%2≠0)]
      cases hNext : P.at (j+1) with
      | inl y => exact ⟨y,rfl⟩
      | inr y => rw [hNext] at hStep; exact hStep.elim
    · rw [if_neg he] at hh
      obtain ⟨x,hx⟩ := hh
      rw [hx] at hStep
      rw [if_pos (by omega : (j+1)%2=0)]
      cases hNext : P.at (j+1) with
      | inr y => exact ⟨y,rfl⟩
      | inl y => rw [hNext] at hStep; exact hStep.elim

/-- The cover on path vertices consists of its diagonal edges.
The two injective shore lists follow from the simplicity of the
original terminal path. -/
theorem path_diagonal_piece (F : Incidence occ lit) (h : 0<v+q) (k : ℕ)
    (P : SimpleTrack (Undirected (g := g) F) (2*k+1))
    (hStart : P.at 0=.inr (coreTerminal h)) :
    ∃ D : MatchingPiece (g := g) F (Fin (k+1)),
      (∀ i, P.at (2*i.val)=.inr (D.right i)) ∧
      (∀ i, P.at (2*i.val+1)=.inl (D.left i)) := by
  classical
  have hR (i : Fin (k+1)) : ∃ x, P.at (2*i.val)=.inr x := by
    simpa using alternate_shores F P ⟨_,hStart⟩ (2*i.val) (by have := i.isLt; omega)
  have hL (i : Fin (k+1)) : ∃ x, P.at (2*i.val+1)=.inl x := by
    simpa using alternate_shores F P ⟨_,hStart⟩ (2*i.val+1) (by have := i.isLt; omega)
  choose R hR' using hR
  choose L hL' using hL
  have hIR : Function.Injective R := by
    intro i j he
    apply Fin.ext
    have hEq := P.injectiveOn (2*i.val) (2*j.val) (by have := i.isLt; omega)
      (by have := j.isLt; omega) (by rw [hR',hR',he])
    omega
  have hIL : Function.Injective L := by
    intro i j he
    apply Fin.ext
    have hEq := P.injectiveOn (2*i.val+1) (2*j.val+1) (by have := i.isLt; omega)
      (by have := j.isLt; omega) (by rw [hL',hL',he])
    omega
  refine ⟨⟨⟨L,hIL⟩,⟨R,hIR⟩,?_⟩,hR',hL'⟩
  intro i
  have hStep := P.step (2*i.val) (by have := i.isLt; omega)
  rw [hR',hL'] at hStep
  exact hStep

private theorem path_diagonal_range (F : Incidence occ lit) (k : ℕ)
    (P : SimpleTrack (Undirected (g := g) F) (2*k+1))
    (D : MatchingPiece (g := g) F (Fin (k+1)))
    (hR : ∀ i, P.at (2*i.val)=.inr (D.right i))
    (hL : ∀ i, P.at (2*i.val+1)=.inl (D.left i)) (left : Bool) (x : C (g := g)) :
    Seen P (onSide left x) ↔ x ∈ Set.range (D.shore left) := by
  constructor
  · rintro ⟨j,hj,he⟩
    let i : Fin (k+1) := ⟨j/2,by omega⟩
    by_cases h : j%2=0
    · have he' : j=2*i.val := by dsimp [i]; omega
      rw [he',hR] at he
      cases left
      · exact ⟨i,Sum.inr.inj he⟩
      · exact (Sum.noConfusion he)
    · have he' : j=2*i.val+1 := by dsimp [i]; omega
      rw [he',hL] at he
      cases left
      · exact (Sum.noConfusion he)
      · exact ⟨i,Sum.inl.inj he⟩
  · rintro ⟨i,rfl⟩
    cases left
    · exact ⟨2*i.val,by have := i.isLt; omega,hR i⟩
    · exact ⟨2*i.val+1,by have := i.isLt; omega,hL i⟩

private noncomputable def glue_path_cover {F : Incidence occ lit} {n : ℕ}
    (P : SimpleTrack (Undirected (g := g) F) n)
    (A : CoverMatching (Undirected F) (Seen P))
    (B : CoverMatching (Undirected F) (fun x => ¬ Seen P x)) :
    CoverMatching (Undirected F) (fun _ => True) where
  mate x y := A.mate x y ∨ B.mate x y
  symmetric := fun _ _ h => h.elim (fun h => Or.inl (A.symmetric h)) (fun h => Or.inr (B.symmetric h))
  edge x y h := h.elim (A.edge x y) (B.edge x y)
  survives _ _ _ := ⟨trivial,trivial⟩
  cover x _ := by
    classical
    by_cases hp : Seen P x
    · obtain ⟨y,hy,hY⟩ := A.cover x hp
      exact ⟨y,Or.inl hy,fun z hz => hz.elim (hY z) (fun hz => ((B.survives _ _ hz).1 hp).elim)⟩
    · obtain ⟨y,hy,hY⟩ := B.cover x hp
      exact ⟨y,Or.inr hy,fun z hz => hz.elim (fun hz => (hp (A.survives _ _ hz).1).elim) (hY z)⟩

private theorem mate_right_exists {F : Incidence occ lit}
    (M : CoverMatching (Undirected (g := g) F) (fun _ => True)) (x : C (g := g)) :
    ∃ y, M.mate (.inr x) (.inl y) := by
  obtain ⟨y,hy,_⟩ := M.cover (.inr x) trivial
  cases y with
  | inl y => exact ⟨y,hy⟩
  | inr y => exact (M.edge _ _ hy).elim

private noncomputable def fullMateEquiv {F : Incidence occ lit}
    (M : CoverMatching (Undirected (g := g) F) (fun _ => True)) : C (g := g) ≃ C := by
  let f (x : C (g := g)) := Classical.choose (mate_right_exists M x)
  have hf (x : C (g := g)) : M.mate (.inr x) (.inl (f x)) :=
    Classical.choose_spec (mate_right_exists M x)
  apply Equiv.ofBijective f
  constructor
  · intro a b he
    exact Sum.inr.inj (M.unique (M.symmetric (hf a)) (he.symm ▸ M.symmetric (hf b)))
  · intro b
    obtain ⟨a,ha,_⟩ := M.cover (.inl b) trivial
    cases a with
    | inl a => exact (M.edge _ _ ha).elim
    | inr a => exact ⟨a,Sum.inl.inj (M.unique (hf a) (M.symmetric ha))⟩

private theorem fullMateEquiv_spec {F : Incidence occ lit}
    (M : CoverMatching (Undirected (g := g) F) (fun _ => True)) (a : C (g := g)) :
    M.mate (.inr a) (.inl (fullMateEquiv M a)) :=
  Classical.choose_spec (mate_right_exists M a)

/-- Convert a simple track with a complement matching to the
existing NicePath interface used by the exact private-ear theorem. -/
theorem nicePath_of_track (F : Incidence occ lit) (h : 0<v+q) (k : ℕ)
    (P : SimpleTrack (Undirected (g := g) F) (2*k+1))
    (hStart : P.at 0=.inr (coreTerminal h)) (hEnd : P.at (2*k+1)=.inl (coreTerminal h))
    (M : CoverMatching (Undirected F) (fun x => ¬ Seen P x)) :
    Nonempty (NicePath.Path (boundaryAdj (g := g) F h) k) := by
  obtain ⟨D,hR,hL⟩ := path_diagonal_piece F h k P hStart
  let W := D.toCover (Seen P) (path_diagonal_range F k P D hR hL)
  let T := glue_path_cover P W M
  let f := fullMateEquiv T
  let e := terminalLabels (occ := occ) (lit := lit) (g := g) h
  let p := e.trans (f.trans e.symm)
  have hT (i : Fin (k+1)) : T.mate (.inr (D.right i)) (.inl (D.left i)) :=
    Or.inl ⟨i,rfl,rfl⟩
  refine ⟨⟨e.symm ∘ D.right,e.symm ∘ D.left,e.symm.injective.comp D.right.injective,
    e.symm.injective.comp D.left.injective,?_,?_,⟨p,?_⟩,?_,?_⟩⟩
  · have he : D.right 0=coreTerminal h := Sum.inr.inj ((hR 0).symm.trans hStart)
    simp [Function.comp_def,he,e,terminalLabels]
  · have he : D.left (Fin.last k)=coreTerminal h := Sum.inl.inj ((hL (Fin.last k)).symm.trans hEnd)
    simp [Function.comp_def,he,e,terminalLabels]
  · intro b
    change Edge F (e (p b)) (e b)
    rw [show e (p b)=f (e b) by simp [p]]
    exact T.edge _ _ (fullMateEquiv_spec T (e b))
  · intro i
    have he := Sum.inl.inj (T.unique (fullMateEquiv_spec T (D.right i)) (hT i))
    simpa [p,Function.comp_def] using congrArg e.symm he
  · intro i
    have hStep := P.step (2*i.val+1) (by have := i.isLt; omega)
    rw [hL i.castSucc,show 2*i.val+1+1=2*i.succ.val by simp; omega,hR] at hStep
    simpa [boundaryAdj,Function.comp_def] using hStep

end PmrLogGap.Affine.Core
