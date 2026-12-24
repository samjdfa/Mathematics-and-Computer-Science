import PmrLogGap.ComplementPieces

namespace PmrLogGap.Affine.Core

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

abbrev WireHalf := halfWire occ q g

/-- Selecting an odd wire's first and last edges uses exactly
the old left endpoint and the left interior vertices. -/
def activeWireLeft (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4)
    (j : Fin (WireHalf (occ := occ) (q := q) (g := g)+1)) : C (g := g) :=
  if h : j.val=0 then wireLeft F a t
  else wirePair a t ⟨j.val-1,by have := j.isLt; omega⟩

def activeWireRight (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4)
    (j : Fin (WireHalf (occ := occ) (q := q) (g := g)+1)) : C (g := g) :=
  if h : j.val<WireHalf (occ := occ) (q := q) (g := g) then wirePair a t ⟨j.val,h⟩
  else wireRight F a t

theorem activeWireLeft_injective (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4) :
    Function.Injective (activeWireLeft (g := g) F a t) := by
  intro i j he
  unfold activeWireLeft at he
  split_ifs at he with hi hj hj
  · exact Fin.ext (hi.trans hj.symm)
  · exact (no_wire_left_endpoint_eq_wire F a a t t _ he).elim
  · exact (no_wire_left_endpoint_eq_wire F a a t t _ he.symm).elim
  · have h := wirePair_injective (a,t,_) (a,t,_) he
    have h' := congrArg (fun x : Occurrence lit × Fin 4 × Fin (halfWire occ q g) => x.2.2.val) h
    apply Fin.ext
    change i.val-1=j.val-1 at h'
    omega

theorem activeWireRight_injective (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4) :
    Function.Injective (activeWireRight (g := g) F a t) := by
  intro i j he
  unfold activeWireRight at he
  split_ifs at he with hi hj hj
  · have h := wirePair_injective (a,t,_) (a,t,_) he
    exact Fin.ext (congrArg
      (fun x : Occurrence lit × Fin 4 × Fin (halfWire occ q g) => x.2.2.val) h)
  · exact (no_wire_right_endpoint_eq_wire F a a t t _ he.symm).elim
  · exact (no_wire_right_endpoint_eq_wire F a a t t _ he).elim
  · apply Fin.ext
    have hI := i.isLt
    have hJ := j.isLt
    omega

/-- The active wire's two indexed shores give actual graph
edges all the way through, including both old endpoints. -/
theorem activeWire_edge (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4)
    (j : Fin (halfWire occ q g+1)) :
    Edge F (activeWireLeft F a t j) (activeWireRight F a t j) := by
  have hHalf : 0<halfWire occ q g := by
    have hq := a.1.isLt
    unfold halfWire
    omega
  by_cases h₀ : j.val=0
  · have hj : j.val<halfWire occ q g := by omega
    simp only [activeWireLeft,activeWireRight,dif_pos h₀,dif_pos hj]
    exact Edge.wireEnter a t ⟨j.val,hj⟩ h₀
  · have hL : j.val-1<halfWire occ q g := by have := j.isLt; omega
    by_cases hJ : j.val<halfWire occ q g
    · simp only [activeWireLeft,activeWireRight,dif_neg h₀,dif_pos hJ]
      exact Edge.wireInternal a t ⟨j.val-1,hL⟩ ⟨j.val,hJ⟩ (Or.inr (by omega))
    · simp only [activeWireLeft,activeWireRight,dif_neg h₀,dif_neg hJ]
      exact Edge.wireExit a t ⟨j.val-1,hL⟩ (by have := j.isLt; omega)

theorem activeWireLeft_range (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4)
    (x : C (g := g)) :
    x ∈ Set.range (activeWireLeft F a t) ↔
      x=wireLeft F a t ∨ ∃ j, x=wirePair a t j := by
  constructor
  · rintro ⟨i,rfl⟩
    unfold activeWireLeft
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨_,rfl⟩
  · rintro (rfl | ⟨j,rfl⟩)
    · exact ⟨0,by simp [activeWireLeft]⟩
    · let i : Fin (halfWire occ q g+1) := ⟨j.val+1,by have := j.isLt; omega⟩
      have he : i.val-1=j.val := by simp [i]
      exact ⟨i,by simp [activeWireLeft,i]⟩

theorem activeWireRight_range (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4)
    (x : C (g := g)) :
    x ∈ Set.range (activeWireRight F a t) ↔
      x=wireRight F a t ∨ ∃ j, x=wirePair a t j := by
  constructor
  · rintro ⟨i,rfl⟩
    unfold activeWireRight
    split
    · exact Or.inr ⟨_,rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨j,rfl⟩)
    · exact ⟨Fin.last (halfWire occ q g),by simp [activeWireRight]⟩
    · exact ⟨j.castSucc,by simp [activeWireRight,j.isLt]⟩

theorem inactiveWire_edge (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4)
    (j : Fin (halfWire occ q g)) :
    Edge F (wirePair a t j) (wirePair a t j) :=
  Edge.wireInternal a t j j (Or.inl rfl)

/-- Local edge data for a collection of disjoint tracks. The two
injections certify the perfect matching between their images. -/
structure MatchingPiece (F : Incidence occ lit) (I : Type) where
  left : I ↪ C (g := g)
  right : I ↪ C (g := g)
  edge : ∀ i, Edge F (left i) (right i)

def activeWirePiece (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4) :
    MatchingPiece (g := g) F (Fin (halfWire occ q g+1)) :=
  ⟨⟨activeWireLeft F a t,activeWireLeft_injective F a t⟩,
    ⟨activeWireRight F a t,activeWireRight_injective F a t⟩,activeWire_edge F a t⟩

def inactiveWirePiece (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4) :
    MatchingPiece (g := g) F (Fin (halfWire occ q g)) := by
  let e : Fin (halfWire occ q g) ↪ C := ⟨wirePair a t,fun j k h =>
    congrArg (fun x : Occurrence lit × Fin 4 × Fin (halfWire occ q g) => x.2.2)
      (wirePair_injective (a,t,j) (a,t,k) h)⟩
  exact ⟨e,e,inactiveWire_edge F a t⟩

def skipPiece (F : Incidence occ lit) (i : Fin q) :
    MatchingPiece (g := g) F (Option (Fin g)) :=
  ⟨⟨skipLabel i,skipLabel_injective i⟩,
    ⟨skipLabel i ∘ skipMatching g,(skipLabel_injective i).comp (skipMatching g).injective⟩,
    skip_matching_edges F i⟩

end PmrLogGap.Affine.Core
