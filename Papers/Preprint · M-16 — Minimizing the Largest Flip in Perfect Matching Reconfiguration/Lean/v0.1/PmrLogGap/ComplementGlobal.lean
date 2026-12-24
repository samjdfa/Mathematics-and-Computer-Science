import PmrLogGap.MatchingPiecesGlue

namespace PmrLogGap.Affine.Core

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

private theorem skipLabel_global_injective :
    Function.Injective (fun p : Fin q × Option (Fin g) =>
      skipLabel (occ := occ) (lit := lit) p.1 p.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  cases a <;> cases b <;> simp_all [skipLabel,clause,skipPair]

private theorem variable_no_skip (i : Fin v) (b : Bool) (u : Fin (max 1 (occ i)))
    (j : Fin q) (a : Option (Fin g)) :
    (variablePair i b u : C (lit := lit) (g := g))≠skipLabel j a := by
  cases a <;> simp [skipLabel,variablePair,clause,skipPair]

theorem RouteChoices.seen_skip {F : Incidence occ lit} {n : ℕ}
    {P : SimpleTrack (Undirected (g := g) F) n} {h : 0<v+q} {T : BlockTimes F P h}
    (C : RouteChoices T) (j : Fin q) (a : Option (Fin g)) (left : Bool) :
    Seen P (onSide left (skipLabel j a)) ↔ C.clause j=none := by
  constructor
  · rintro ⟨k,hk,he⟩
    obtain ⟨i,hL,hR⟩ := T.cover k hk
    have hK : T.enter i+(k-T.enter i)=k := Nat.add_sub_of_le hL
    by_cases hi : i.val<v
    · let b : Fin v := ⟨i.val,hi⟩
      have hi' : i=variableBlock b := Fin.ext rfl
      subst i
      have hLen := C.variableLength b
      have hAt := C.variablePosition b (k-T.enter (variableBlock b)) (by omega)
      rw [hK,he] at hAt
      unfold variableAt at hAt
      split_ifs at hAt <;> cases a <;> cases left <;>
        simp_all [onSide,separator,skipLabel,variablePair,skipPair,clause]
    · let b : Fin q := ⟨i.val-v,by have := i.isLt; omega⟩
      have hi' : i=clauseBlock b := Fin.ext (by dsimp [b,clauseBlock]; omega)
      subst i
      have hLen := C.clauseLength_eq b
      have hAt := C.clausePosition b (k-T.enter (clauseBlock b)) (by omega)
      rw [hK,he] at hAt
      cases hC : C.clause b with
      | none =>
        rw [hC] at hAt
        change _ = skipAt _ _ at hAt
        unfold skipAt at hAt
        split_ifs at hAt <;> cases a <;> cases left <;>
          simp_all [onSide,skipLabel,separator,skipPair,clause]
      | some l =>
        rw [hC] at hAt
        change _ = literalAt b l _ at hAt
        generalize (k-T.enter (clauseBlock b)) = z at hAt
        match z with
        | 0 | 1 | 2 | _+3 => cases a <;> cases left <;>
            simp_all [onSide,skipLabel,separator,literalAt,skipPair,clause]
  · intro hj
    have hN := T.bounded (clauseBlock j)
    have hLen := C.clauseLength_eq j
    rw [hj] at hLen
    change T.exit (clauseBlock j)=T.enter (clauseBlock j)+(2*g+3) at hLen
    cases a with
    | none =>
      cases left
      · have hp := C.clausePosition j (2*g+2) (by simp [hj,clauseLength]; omega)
        exact ⟨_,by omega,by simpa [onSide,skipLabel,clauseAt,hj] using hp⟩
      · have hp := C.clausePosition j 1 (by simp [hj,clauseLength]; omega)
        exact ⟨_,by omega,by simpa [onSide,skipLabel,clauseAt,hj] using hp⟩
    | some a =>
      have ha := a.isLt
      cases left
      · have hp := C.clausePosition j (2*a.val+2) (by simp [hj,clauseLength]; omega)
        exact ⟨_,by omega,by simpa [onSide,skipLabel,clauseAt,hj] using hp⟩
      · have hp := C.clausePosition j (2*a.val+3) (by simp [hj,clauseLength]; omega)
        exact ⟨_,by omega,by simpa [onSide,skipLabel,clauseAt,hj] using hp⟩

theorem BlockTimes.seen_separator {F : Incidence occ lit} {n : ℕ}
    {P : SimpleTrack (Undirected (g := g) F) n} {h : 0<v+q} (T : BlockTimes F P h)
    (i : Fin (v+q)) (left : Bool) :
    Seen P (onSide left (separator i)) := by
  cases left
  · exact ⟨T.enter i,(T.ordered i).le.trans (T.bounded i),T.entry_vertex i⟩
  · have hPrev : ∃ j : Fin (v+q), following j=i := by
      by_cases h₀ : i.val=0
      · let j : Fin (v+q) := ⟨v+q-1,by omega⟩
        have he : j.val+1=v+q := by dsimp [j]; omega
        exact ⟨j,Fin.ext (by simp [following,he,h₀])⟩
      · let j : Fin (v+q) := ⟨i.val-1,by have := i.isLt; omega⟩
        have he : j.val+1=i.val := by dsimp [j]; omega
        exact ⟨j,Fin.ext (by simp [following,he,Nat.mod_eq_of_lt i.isLt])⟩
    obtain ⟨j,rfl⟩ := hPrev
    exact ⟨T.exit j,T.bounded j,T.exit_vertex j⟩

section Match

variable {F : Incidence occ lit} {n : ℕ} {P : SimpleTrack (Undirected (g := g) F) n}
  {h : 0<v+q} {T : BlockTimes F P h} (C : RouteChoices T)

def markSurvives (a : Occurrence lit) (b : Bool) : Prop :=
  if b then C.clause a.1≠some a.2 else C.truth (F.positions a).1=F.positive a

theorem actual_mark_survives (a : Occurrence lit) (b left : Bool) :
    ¬ Seen P (onSide left (occurrenceMark F a b)) ↔ C.markSurvives a b := by
  cases b
  · exact (C.mark_survival a left).1
  · exact (C.mark_survival a left).2

theorem matched_occurrence_shore (hWire : ∀ k≤n, ¬ onWire (P.at k))
    (a : Occurrence lit) (b : Bool) (hb : C.markSurvives a b) (left : Bool) (x : CoreShore occ lit g) :
    x ∈ Set.range ((occurrenceMatchingPiece F a b (C.markSurvives a)).shore left) ↔
      x ∈ occurrenceShore F a ∧ ¬ Seen P (onSide left x) := by
  rw [occurrenceMatchingPiece_range F a b (C.markSurvives a) hb]
  constructor
  · rintro ⟨hx,hs⟩
    refine ⟨hx,?_⟩
    rcases hx with rfl | rfl | rfl | ⟨t,j,rfl⟩
    · exact (C.actual_mark_survives a false left).mpr (hs false rfl)
    · exact (C.actual_mark_survives a true left).mpr (hs true rfl)
    · exact C.private_not_seen a left
    · rintro ⟨k,hk,he⟩
      exact hWire k hk ⟨a,t,j,by
        cases left
        · exact Or.inr he
        · exact Or.inl he⟩
  · rintro ⟨hx,hAlive⟩
    exact ⟨hx,fun i he => (C.actual_mark_survives a i left).mp (he ▸ hAlive)⟩

abbrev PlainIndex (C : RouteChoices T) :=
  {x : Σ i : Fin v, Bool × Fin (max 1 (occ i)) //
    C.truth x.1≠x.2.1 ∧ ∀ a, variablePair (lit := lit) (g := g) x.1 x.2.1 x.2.2 ∉ occurrenceShore F a}

def plainPiece (C : RouteChoices T) : MatchingPiece (g := g) F (PlainIndex C) := by
  let f (x : PlainIndex C) : CoreShore occ lit g := variablePair x.val.1 x.val.2.1 x.val.2.2
  have hInj : Function.Injective f := by
    rintro ⟨⟨i,a,u⟩,hi⟩ ⟨⟨j,b,w⟩,hj⟩ he
    apply Subtype.ext
    simpa [f,variablePair] using he
  exact ⟨⟨f,hInj⟩,⟨f,hInj⟩,fun x => Edge.vPair x.val.1 x.val.2.1 x.val.2.2⟩

def ComplementIndex (C : RouteChoices T) (mark : Occurrence lit → Bool)
    (i : Occurrence lit ⊕ ({j : Fin q // C.clause j≠none} ⊕ Unit)) : Type :=
  match i with
  | .inl a => Σ j, OccurrenceIndex (halfWire occ q g) (mark a) (C.markSurvives a) j
  | .inr (.inl _) => Option (Fin g)
  | .inr (.inr _) => PlainIndex C

def complementPieceFamily (C : RouteChoices T) (mark : Occurrence lit → Bool)
    (i : Occurrence lit ⊕ ({j : Fin q // C.clause j≠none} ⊕ Unit)) :
    MatchingPiece (g := g) F (ComplementIndex C mark i) :=
  match i with
  | .inl a => occurrenceMatchingPiece F a (mark a) (C.markSurvives a)
  | .inr (.inl j) => skipPiece F j.val
  | .inr (.inr _) => plainPiece C

private theorem skipPiece_range (j : Fin q) (left : Bool) (x : CoreShore occ lit g) :
    x ∈ Set.range ((skipPiece F j).shore left) ↔ ∃ k, skipLabel j k=x := by
  cases left
  · constructor
    · rintro ⟨i,rfl⟩
      exact ⟨skipMatching g i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨(skipMatching g).symm i,by simp [skipPiece,MatchingPiece.shore]⟩
  · rfl

theorem complementPieceFamily_disjoint (C : RouteChoices T) (mark : Occurrence lit → Bool)
    (hMark : ∀ a, C.markSurvives a (mark a)) (left : Bool) (i j) (hne : i≠j) :
    Disjoint (Set.range ((complementPieceFamily C mark i).shore left))
      (Set.range ((complementPieceFamily C mark j).shore left)) := by
  have hOcc (a : Occurrence lit) (x : CoreShore occ lit g)
      (hx : x ∈ Set.range ((occurrenceMatchingPiece F a (mark a) (C.markSurvives a)).shore left)) :
      x ∈ occurrenceShore F a :=
    ((occurrenceMatchingPiece_range F a (mark a) _ (hMark a) left x).mp hx).1
  have hPlain (x : CoreShore occ lit g) (hx : x ∈ Set.range ((plainPiece C).shore left)) :
      ∃ j b k, x=variablePair j b k ∧ ∀ a, x ∉ occurrenceShore F a := by
    obtain ⟨u,rfl⟩ := hx
    cases left <;> exact ⟨u.val.1,u.val.2.1,u.val.2.2,rfl,u.property.2⟩
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases i with (a | (a | ⟨⟩)) <;> rcases j with (b | (b | ⟨⟩))
  · exact Set.disjoint_left.mp (occurrence_shores_disjoint F (fun h => hne (congrArg Sum.inl h)))
      (hOcc a x hx) (hOcc b x hy)
  · obtain ⟨k,rfl⟩ := (skipPiece_range b.val left x).mp hy
    exact skipLabel_outside_occurrence F a b.val k (hOcc a _ hx)
  · exact (hPlain x hy).choose_spec.choose_spec.choose_spec.2 a (hOcc a x hx)
  · obtain ⟨k,rfl⟩ := (skipPiece_range a.val left x).mp hx
    exact skipLabel_outside_occurrence F b a.val k (hOcc b _ hy)
  · obtain ⟨i,hi⟩ := (skipPiece_range a.val left x).mp hx
    obtain ⟨j,hj⟩ := (skipPiece_range b.val left x).mp hy
    have he := skipLabel_global_injective (hi.trans hj.symm)
    exact hne (congrArg (fun x => Sum.inr (Sum.inl x)) (Subtype.ext (congrArg Prod.fst he)))
  · obtain ⟨k,rfl⟩ := (skipPiece_range a.val left x).mp hx
    obtain ⟨i,b,u,he,_⟩ := hPlain _ hy
    exact variable_no_skip i b u a.val k he.symm
  · exact (hPlain x hx).choose_spec.choose_spec.choose_spec.2 b (hOcc b x hy)
  · obtain ⟨k,rfl⟩ := (skipPiece_range b.val left x).mp hy
    obtain ⟨i,a,u,he,_⟩ := hPlain _ hx
    exact variable_no_skip i a u b.val k he.symm
  · exact (hne rfl).elim

/-- A compatible choice of options always leaves a perfect
matching. The component pieces cover the marked labels, a
cyclic skip matching covers each unused skip option, and the
remaining unmarked variable pairs use their original pair edges. -/
theorem compatible_route_has_cover (C : RouteChoices T) (hWire : ∀ k≤n, ¬ onWire (P.at k))
    (hCompat : ∀ a : Occurrence lit, C.clause a.1=some a.2 →
      C.truth (F.positions a).1=F.positive a) :
    Nonempty (CoverMatching (Undirected F) (fun x => ¬ Seen P x)) := by
  classical
  have hExists (a : Occurrence lit) : ∃ b, C.markSurvives a b := by
    by_cases he : C.clause a.1=some a.2
    · exact ⟨false,hCompat a he⟩
    · exact ⟨true,he⟩
  let mark (a : Occurrence lit) := Classical.choose (hExists a)
  have hMark (a : Occurrence lit) : C.markSurvives a (mark a) := Classical.choose_spec (hExists a)
  let Q := MatchingPiece.glue (complementPieceFamily C mark)
    (complementPieceFamily_disjoint C mark hMark)
  refine ⟨Q.toCover _ (fun left x => ?_)⟩
  rw [show Q = MatchingPiece.glue (complementPieceFamily C mark)
    (complementPieceFamily_disjoint C mark hMark) from rfl,MatchingPiece.glue_range]
  constructor
  · intro hx
    by_cases hOwn : ∃ a, x ∈ occurrenceShore F a
    · obtain ⟨a,ha⟩ := hOwn
      exact ⟨.inl a,(C.matched_occurrence_shore hWire a (mark a) (hMark a) left x).mpr ⟨ha,hx⟩⟩
    · by_cases hSkip : ∃ (j : Fin q) (k : Option (Fin g)), skipLabel j k=x
      · obtain ⟨j,k,rfl⟩ := hSkip
        let z : {j : Fin q // C.clause j≠none} := ⟨j,fun hj => hx ((C.seen_skip j k left).mpr hj)⟩
        exact ⟨.inr (.inl z),(skipPiece_range j left _).mpr ⟨k,rfl⟩⟩
      · rcases x with (i | ⟨i,b,u⟩ | ⟨j,(k | _)⟩ | a | ⟨j,k⟩ | ⟨a,t,k⟩)
        · exact (hx (T.seen_separator i left)).elim
        · have ht : C.truth i≠b := fun h => hx ((C.seen_variable i b left u).mpr h)
          let x : PlainIndex C := ⟨⟨i,b,u⟩,ht,fun a ha => hOwn ⟨a,ha⟩⟩
          exact ⟨.inr (.inr ()),x,by cases left <;> rfl⟩
        · exact (hOwn ⟨⟨j,k⟩,Or.inr (Or.inl rfl)⟩).elim
        · exact (hSkip ⟨j,none,rfl⟩).elim
        · exact (hOwn ⟨a,Or.inr (Or.inr (Or.inl rfl))⟩).elim
        · exact (hSkip ⟨j,some k,rfl⟩).elim
        · exact (hOwn ⟨a,Or.inr (Or.inr (Or.inr ⟨t,k,rfl⟩))⟩).elim
  · rintro ⟨(a | (j | ⟨⟩)),hx⟩
    · exact ((C.matched_occurrence_shore hWire a (mark a) (hMark a) left x).mp hx).2
    · obtain ⟨k,rfl⟩ := (skipPiece_range j.val left x).mp hx
      exact fun h => j.property ((C.seen_skip j.val k left).mp h)
    · obtain ⟨⟨⟨i,b,u⟩,ht,_⟩,rfl⟩ := hx
      cases left <;> exact fun h => ht ((C.seen_variable i b _ u).mp h)

end Match
end PmrLogGap.Affine.Core
