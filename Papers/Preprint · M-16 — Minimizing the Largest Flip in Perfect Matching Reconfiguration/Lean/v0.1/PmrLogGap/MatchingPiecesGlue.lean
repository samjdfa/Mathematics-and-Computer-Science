import PmrLogGap.OccurrencePieces

namespace PmrLogGap.Affine.Core

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

def MatchingPiece.glue {F : Incidence occ lit} {I : Type} {J : I → Type}
    (P : ∀ i, MatchingPiece (g := g) F (J i))
    (hd : ∀ left i j, i≠j → Disjoint (Set.range ((P i).shore left)) (Set.range ((P j).shore left))) :
    MatchingPiece F (Σ i, J i) := by
  let map (left : Bool) (a : Σ i, J i) : C := (P a.1).shore left a.2
  have hInj (left : Bool) : Function.Injective (map left) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    by_cases h : i=j
    · subst j
      exact congrArg (Sigma.mk i) ((P i).shore left |>.injective he)
    · exact (Set.disjoint_left.mp (hd left i j h) ⟨a,he⟩ ⟨b,rfl⟩).elim
  exact ⟨⟨map true,hInj true⟩,⟨map false,hInj false⟩,fun a => (P a.1).edge a.2⟩

theorem MatchingPiece.glue_range {F : Incidence occ lit} {I : Type} {J : I → Type}
    (P : ∀ i, MatchingPiece (g := g) F (J i)) (hd) (left : Bool) (x : C (g := g)) :
    x ∈ Set.range ((MatchingPiece.glue P hd).shore left) ↔
      ∃ i, x ∈ Set.range ((P i).shore left) := by
  cases left <;> change (∃ i : Σ i, J i, _ i=x) ↔ _ <;>
    constructor
  all_goals
    first
    | rintro ⟨⟨i,j⟩,rfl⟩
      exact ⟨i,j,rfl⟩
    | rintro ⟨i,j,rfl⟩
      exact ⟨⟨i,j⟩,rfl⟩

/-- An indexed set of actual bipartite edges gives a perfect
matching of the surviving graph when its two ranges are exactly
the two surviving shores. -/
def MatchingPiece.toCover {F : Incidence occ lit} {I : Type}
    (P : MatchingPiece (g := g) F I) (alive : Vertex (g := g) → Prop)
    (h : ∀ left x, alive (onSide left x) ↔ x ∈ Set.range (P.shore left)) :
    CoverMatching (Undirected F) alive where
  mate x y := match x,y with
    | .inl l,.inr r => ∃ i, P.left i=l ∧ P.right i=r
    | .inr r,.inl l => ∃ i, P.left i=l ∧ P.right i=r
    | _,_ => False
  symmetric := by
    intro x y he
    cases x <;> cases y <;> exact he
  edge x y hxy := by
    cases x <;> cases y <;> try exact hxy.elim <;>
      obtain ⟨i,rfl,rfl⟩ := hxy <;> exact P.edge i
  survives x y hxy := by
    cases x <;> cases y <;> try exact hxy.elim
    · obtain ⟨i,rfl,rfl⟩ := hxy
      exact ⟨(h true _).mpr ⟨i,rfl⟩,(h false _).mpr ⟨i,rfl⟩⟩
    · obtain ⟨i,rfl,rfl⟩ := hxy
      exact ⟨(h false _).mpr ⟨i,rfl⟩,(h true _).mpr ⟨i,rfl⟩⟩
  cover x hx := by
    cases x with
    | inl x =>
      obtain ⟨i,rfl⟩ := (h true x).mp hx
      refine ⟨.inr (P.right i),⟨i,rfl,rfl⟩,?_⟩
      intro y hy
      cases y with
      | inl y => exact hy.elim
      | inr y =>
        obtain ⟨j,he,rfl⟩ := hy
        rw [P.left.injective he]
    | inr x =>
      obtain ⟨i,rfl⟩ := (h false x).mp hx
      refine ⟨.inl (P.left i),⟨i,rfl,rfl⟩,?_⟩
      intro y hy
      cases y with
      | inr y => exact hy.elim
      | inl y =>
        obtain ⟨j,rfl,he⟩ := hy
        rw [P.right.injective he]

def OccurrenceIndex (r : ℕ) (b : Bool) (survives : Bool → Prop) (i : Fin 4 ⊕ Unit) : Type :=
  match i with
  | .inl t => occurrenceWireIndex r b t
  | .inr _ => {c : Bool // c≠b ∧ survives c}

def occurrencePieceFamily (F : Incidence occ lit) (a : Occurrence lit) (b : Bool)
    (survives : Bool → Prop) (i : Fin 4 ⊕ Unit) :
    MatchingPiece (g := g) F (OccurrenceIndex (halfWire occ q g) b survives i) :=
  match i with
  | .inl t => occurrenceWirePiece F a b t
  | .inr _ => spareMarkPiece F a b survives

theorem occurrencePieceFamily_disjoint (F : Incidence occ lit) (a : Occurrence lit) (b : Bool)
    (survives : Bool → Prop) (left : Bool) (i j : Fin 4 ⊕ Unit) (hne : i≠j) :
    Disjoint (Set.range ((occurrencePieceFamily (g := g) F a b survives i).shore left))
      (Set.range ((occurrencePieceFamily F a b survives j).shore left)) := by
  rcases i with (i | ⟨⟩) <;> rcases j with (j | ⟨⟩)
  · exact occurrenceWirePiece_disjoint F a b left (fun h => hne (congrArg Sum.inl h))
  · apply Set.disjoint_left.mpr
    rintro x hx ⟨⟨c,hc,hs⟩,rfl⟩
    have h := spare_mark_disjoint_wire F a b c left i hc
    cases left <;> exact h hx
  · apply Set.disjoint_left.mpr
    rintro x ⟨⟨c,hc,hs⟩,rfl⟩ hx
    have h := spare_mark_disjoint_wire F a b c left j hc
    cases left <;> exact h hx
  · exact (hne rfl).elim

def occurrenceMatchingPiece (F : Incidence occ lit) (a : Occurrence lit)
    (b : Bool) (survives : Bool → Prop) :
    MatchingPiece (g := g) F (Σ i, OccurrenceIndex (halfWire occ q g) b survives i) :=
  MatchingPiece.glue (occurrencePieceFamily F a b survives)
    (occurrencePieceFamily_disjoint F a b survives)

theorem occurrenceMatchingPiece_range (F : Incidence occ lit) (a : Occurrence lit)
    (b : Bool) (survives : Bool → Prop) (hb : survives b) (left : Bool) (x : C (g := g)) :
    x ∈ Set.range ((occurrenceMatchingPiece F a b survives).shore left) ↔
      x ∈ occurrenceShore F a ∧ ∀ i, x=occurrenceMark F a i → survives i := by
  unfold occurrenceMatchingPiece
  rw [MatchingPiece.glue_range,← occurrence_piece_coverage F a b left survives hb]
  constructor
  · rintro ⟨(t | ⟨⟩),h⟩
    · exact Or.inl ⟨t,h⟩
    · exact Or.inr h
  · rintro (⟨t,h⟩ | h)
    · exact ⟨.inl t,h⟩
    · exact ⟨.inr (),h⟩

end PmrLogGap.Affine.Core
