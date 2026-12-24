import PmrLogGap.WireMatchingEdges

namespace PmrLogGap.Affine.Core

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

def occurrenceMark (F : Incidence occ lit) (a : Occurrence lit) (b : Bool) : C (g := g) :=
  if b then markedClause a else markedVariable F a

theorem occurrenceMark_injective (F : Incidence occ lit) (a : Occurrence lit) :
    Function.Injective (occurrenceMark (g := g) F a) := by
  intro b c he
  cases b <;> cases c <;> simp_all [occurrenceMark,markedClause,markedVariable,clause,variablePair]

theorem occurrenceMark_edge (F : Incidence occ lit) (a : Occurrence lit) (b : Bool) :
    Edge F (occurrenceMark F a b) (occurrenceMark (g := g) F a b) := by
  cases b
  · exact Edge.vPair (F.positions a).1 (!(F.positive a)) _
  · exact Edge.cLiteral a.1 a.2

def selectedWire (b : Bool) (t : Fin 4) : Prop :=
  t.val%2=b.toNat

instance (b : Bool) (t : Fin 4) : Decidable (selectedWire b t) :=
  inferInstanceAs (Decidable (t.val%2=b.toNat))

def occurrenceWireIndex (r : ℕ) (b : Bool) (t : Fin 4) : Type :=
  if selectedWire b t then Fin (r+1) else Fin r

def occurrenceWirePiece (F : Incidence occ lit) (a : Occurrence lit) (b : Bool) (t : Fin 4) :
    MatchingPiece (g := g) F (occurrenceWireIndex (halfWire occ q g) b t) := by
  unfold occurrenceWireIndex
  split
  · exact activeWirePiece F a t
  · exact inactiveWirePiece F a t

def spareMarkPiece (F : Incidence occ lit) (a : Occurrence lit) (b : Bool) (survives : Bool → Prop) :
    MatchingPiece (g := g) F {i : Bool // i≠b ∧ survives i} :=
  ⟨⟨occurrenceMark F a ∘ Subtype.val,(occurrenceMark_injective F a).comp Subtype.val_injective⟩,
    ⟨occurrenceMark F a ∘ Subtype.val,(occurrenceMark_injective F a).comp Subtype.val_injective⟩,
    fun i => occurrenceMark_edge F a i.val⟩

def wireEndpoint (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4) (left : Bool) :
    C (g := g) :=
  if left then wireLeft F a t else wireRight F a t

def MatchingPiece.shore {F : Incidence occ lit} {I : Type}
    (P : MatchingPiece (g := g) F I) (left : Bool) : I ↪ C :=
  if left then P.left else P.right

theorem selected_wire_endpoint (F : Incidence occ lit) (a : Occurrence lit)
    (b left : Bool) (t : Fin 4) (ht : selectedWire b t) :
    wireEndpoint (g := g) F a t left=privatePair a ∨
      wireEndpoint (g := g) F a t left=occurrenceMark F a b := by
  fin_cases t <;> cases b <;> cases left <;>
    simp_all [selectedWire,wireEndpoint,wireLeft,wireRight,occurrenceMark]

theorem selected_wire_endpoints_injective (F : Incidence occ lit) (a : Occurrence lit)
    (b left : Bool) {t u : Fin 4} (ht : selectedWire b t) (hu : selectedWire b u)
    (he : wireEndpoint (g := g) F a t left=wireEndpoint F a u left) : t=u := by
  fin_cases t <;> fin_cases u <;> cases b <;> cases left <;>
    simp_all [selectedWire,wireEndpoint,wireLeft,wireRight,markedVariable,markedClause,
      variablePair,clause,privatePair]

theorem selected_wire_endpoints_cover (F : Incidence occ lit) (a : Occurrence lit)
    (b left : Bool) (x : C (g := g)) :
    (∃ t, selectedWire b t ∧ x=wireEndpoint F a t left) ↔
      x=privatePair a ∨ x=occurrenceMark F a b := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact selected_wire_endpoint F a b left t ht
  · intro hx
    rcases hx with rfl | rfl
    · cases b <;> cases left
      · exact ⟨0,by decide,rfl⟩
      · exact ⟨2,by decide,rfl⟩
      · exact ⟨1,by decide,rfl⟩
      · exact ⟨3,by decide,rfl⟩
    · cases b <;> cases left
      · exact ⟨2,by decide,rfl⟩
      · exact ⟨0,by decide,rfl⟩
      · exact ⟨3,by decide,rfl⟩
      · exact ⟨1,by decide,rfl⟩

theorem occurrenceWirePiece_range (F : Incidence occ lit) (a : Occurrence lit)
    (b left : Bool) (t : Fin 4) (x : C (g := g)) :
    x ∈ Set.range ((occurrenceWirePiece F a b t).shore left) ↔
      (selectedWire b t ∧ x=wireEndpoint F a t left) ∨ ∃ j, x=wirePair a t j := by
  by_cases ht : selectedWire b t
  · cases left
    · simpa [occurrenceWirePiece,occurrenceWireIndex,MatchingPiece.shore,ht,activeWirePiece,wireEndpoint] using
        activeWireRight_range F a t x
    · simpa [occurrenceWirePiece,occurrenceWireIndex,MatchingPiece.shore,ht,activeWirePiece,wireEndpoint] using
        activeWireLeft_range F a t x
  · cases left <;> simp [occurrenceWirePiece,occurrenceWireIndex,MatchingPiece.shore,ht,
      inactiveWirePiece,Set.mem_range,eq_comm]

private theorem wireEndpoint_ne_interior (F : Incidence occ lit) (a : Occurrence lit)
    (t u : Fin 4) (j : Fin (halfWire occ q g)) (left : Bool) :
    wireEndpoint F a t left≠wirePair a u j := by
  cases left
  · exact no_wire_right_endpoint_eq_wire F a a t u j
  · exact no_wire_left_endpoint_eq_wire F a a t u j

theorem occurrenceWirePiece_disjoint (F : Incidence occ lit) (a : Occurrence lit)
    (b left : Bool) {t u : Fin 4} (hne : t≠u) :
    Disjoint (Set.range ((occurrenceWirePiece (g := g) F a b t).shore left))
      (Set.range ((occurrenceWirePiece F a b u).shore left)) := by
  apply Set.disjoint_left.mpr
  intro x ht hu
  rcases (occurrenceWirePiece_range F a b left t x).mp ht with ⟨ht,hxt⟩ | ⟨j,hxt⟩ <;>
    rcases (occurrenceWirePiece_range F a b left u x).mp hu with ⟨hu,hxu⟩ | ⟨l,hxu⟩
  · exact hne (selected_wire_endpoints_injective F a b left ht hu (hxt.symm.trans hxu))
  · exact wireEndpoint_ne_interior F a t u l left (hxt.symm.trans hxu)
  · exact wireEndpoint_ne_interior F a u t j left (hxu.symm.trans hxt)
  · have h := wirePair_injective (a,t,j) (a,u,l) (hxt.symm.trans hxu)
    exact hne (congrArg (fun x => x.2.1) h)

theorem spare_mark_disjoint_wire (F : Incidence occ lit) (a : Occurrence lit)
    (b i left : Bool) (t : Fin 4) (hi : i≠b) :
    occurrenceMark F a i ∉ Set.range ((occurrenceWirePiece (g := g) F a b t).shore left) := by
  intro h
  rcases (occurrenceWirePiece_range F a b left t _).mp h with ⟨ht,he⟩ | ⟨j,hj⟩
  · rcases selected_wire_endpoint F a b left t ht with h | h
    · rw [h] at he
      cases i <;> simp_all [occurrenceMark,markedVariable,markedClause,variablePair,clause,privatePair]
    · exact hi (occurrenceMark_injective F a (he.trans h))
  · cases i <;> simp_all [occurrenceMark,markedVariable,markedClause,variablePair,clause,wirePair]

/-- The active pair of wires covers the chosen surviving mark and
the private pair. The other mark is covered exactly when it
survives, and all wire interiors are covered in either state. -/
theorem occurrence_piece_coverage (F : Incidence occ lit) (a : Occurrence lit) (b left : Bool)
    (survives : Bool → Prop) (hb : survives b) (x : C (g := g)) :
    ((∃ t, x ∈ Set.range ((occurrenceWirePiece F a b t).shore left)) ∨
      x ∈ Set.range ((spareMarkPiece F a b survives).shore left)) ↔
      x ∈ occurrenceShore F a ∧ ∀ i, x=occurrenceMark F a i → survives i := by
  have hSpare : x ∈ Set.range ((spareMarkPiece F a b survives).shore left) ↔
      ∃ i, i≠b ∧ survives i ∧ x=occurrenceMark F a i := by
    cases left <;> simp [spareMarkPiece,MatchingPiece.shore,Set.mem_range,eq_comm]
  have hBasic :
      (∃ t, x ∈ Set.range ((occurrenceWirePiece F a b t).shore left)) ↔
        x=privatePair a ∨ x=occurrenceMark F a b ∨ ∃ t j, x=wirePair a t j := by
    simp_rw [occurrenceWirePiece_range]
    constructor
    · rintro ⟨t,(⟨ht,rfl⟩ | ⟨j,rfl⟩)⟩
      · rcases selected_wire_endpoint F a b left t ht with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨t,j,rfl⟩)
    · rintro (hp | hm | ⟨t,j,rfl⟩)
      · obtain ⟨t,ht,he⟩ := (selected_wire_endpoints_cover F a b left x).mpr (Or.inl hp)
        exact ⟨t,Or.inl ⟨ht,he⟩⟩
      · obtain ⟨t,ht,he⟩ := (selected_wire_endpoints_cover F a b left x).mpr (Or.inr hm)
        exact ⟨t,Or.inl ⟨ht,he⟩⟩
      · exact ⟨t,Or.inr ⟨j,rfl⟩⟩
  rw [hSpare,hBasic]
  constructor
  · rintro ((rfl | rfl | ⟨t,j,rfl⟩) | ⟨i,hi,hs,rfl⟩)
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)),fun i h => by
        cases i <;> simp_all [occurrenceMark,markedVariable,markedClause,variablePair,clause,privatePair]⟩
    · refine ⟨?_,fun i he => occurrenceMark_injective F a he ▸ hb⟩
      cases b <;> simp [occurrenceShore,occurrenceMark]
    · exact ⟨Or.inr (Or.inr (Or.inr ⟨t,j,rfl⟩)),fun i h => by
        cases i <;> simp_all [occurrenceMark,markedVariable,markedClause,variablePair,clause,wirePair]⟩
    · refine ⟨?_,fun j he => occurrenceMark_injective F a he ▸ hs⟩
      cases i <;> simp [occurrenceShore,occurrenceMark]
  · rintro ⟨hx,hs⟩
    have mark (i : Bool) (he : x=occurrenceMark F a i) :
        (x=privatePair a ∨ x=occurrenceMark F a b ∨ ∃ t j, x=wirePair a t j) ∨
          ∃ j, j≠b ∧ survives j ∧ x=occurrenceMark F a j := by
      by_cases hi : i=b
      · exact Or.inl (Or.inr (Or.inl (hi ▸ he)))
      · exact Or.inr ⟨i,hi,hs i he,he⟩
    rcases hx with he | he | he | ⟨t,j,he⟩
    · exact mark false he
    · exact mark true he
    · exact Or.inl (Or.inl he)
    · exact Or.inl (Or.inr (Or.inr ⟨t,j,he⟩))

end PmrLogGap.Affine.Core
