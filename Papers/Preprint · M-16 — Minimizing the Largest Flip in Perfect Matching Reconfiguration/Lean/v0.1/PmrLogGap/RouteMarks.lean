import PmrLogGap.RouteLength
import PmrLogGap.OccurrenceWires

namespace PmrLogGap.Affine.Core

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

def onSide (left : Bool) (x : C (occ := occ) (lit := lit) (g := g)) : Vertex :=
  if left then .inl x else .inr x

def Seen {F : Incidence occ lit} {n : ℕ} (P : SimpleTrack (Undirected (g := g) F) n)
    (x : Vertex (g := g)) : Prop :=
  ∃ k≤n, P.at k=x

/-- Consecutive separators leave no unaccounted integer position
between the exact block intervals. -/
theorem BlockTimes.cover {F : Incidence occ lit} {n : ℕ}
    {P : SimpleTrack (Undirected (g := g) F) n} {h : 0<v+q} (T : BlockTimes F P h)
    (k : ℕ) (hk : k≤n) :
    ∃ i, T.enter i ≤ k ∧ k ≤ T.exit i := by
  classical
  let j : Fin (v+q) := ⟨v+q-1,by omega⟩
  have hj : k≤T.exit j := by rw [T.outside_exit j (by dsimp [j]; omega)]; exact hk
  have hExists : ∃ d : ℕ, ∃ hd : d<v+q, k≤T.exit ⟨d,hd⟩ := ⟨j.val,j.isLt,hj⟩
  let d := Nat.find hExists
  obtain ⟨hd,hExit⟩ := Nat.find_spec hExists
  refine ⟨⟨d,hd⟩,?_,hExit⟩
  by_cases he : d=0
  · simpa [he,T.entry_zero]
  · let i : Fin (v+q) := ⟨d-1,by omega⟩
    have hi : i.val+1<v+q := by dsimp [i]; omega
    have hEq : (⟨i.val+1,hi⟩ : Fin (v+q))=⟨d,hd⟩ := Fin.ext (by dsimp [i]; omega)
    have hPrev : T.exit i<k := by
      by_contra hh
      have hmin := Nat.find_min' hExists (show ∃ hi : i.val<v+q, k≤T.exit ⟨i.val,hi⟩ from
        ⟨i.isLt,by omega⟩)
      change d≤i.val at hmin
      dsimp [i] at hmin
      omega
    rw [← hEq,T.consecutive i hi]
    omega

structure RouteChoices {F : Incidence occ lit} {n : ℕ}
    {P : SimpleTrack (Undirected (g := g) F) n} {h : 0<v+q} (T : BlockTimes F P h) where
  truth : Fin v → Bool
  clause : (j : Fin q) → Option (Fin (lit j))
  variableLength : ∀ i, T.exit (variableBlock i)=T.enter (variableBlock i)+(2*max 1 (occ i)+1)
  clauseLength_eq : ∀ j, T.exit (clauseBlock j)=T.enter (clauseBlock j)+clauseLength (clause j) g
  variablePosition : ∀ i k, k≤2*max 1 (occ i)+1 →
    P.at (T.enter (variableBlock i)+k)=variableAt i (truth i) k
  clausePosition : ∀ j k, k≤clauseLength (clause j) g →
    P.at (T.enter (clauseBlock j)+k)=clauseAt j (clause j) k

theorem route_choices {F : Incidence occ lit} {n : ℕ} {P : SimpleTrack (Undirected (g := g) F) n}
    {h : 0<v+q} (T : BlockTimes F P h) (hWire : ∀ k≤n, ¬ onWire (P.at k)) :
    Nonempty (RouteChoices T) := by
  classical
  choose a ha ha' using variable_block_interval F h P T hWire
  choose b hb hb' using clause_block_interval F h P T hWire
  exact ⟨⟨a,b,ha,hb,ha',hb'⟩⟩

private theorem variable_track_only (i j : Fin v) (x y : Bool) (u : Fin (max 1 (occ j)))
    (k : ℕ) (left : Bool)
    (h : variableAt (lit := lit) (g := g) i x k = onSide left (variablePair j y u)) :
    i=j ∧ x=y := by
  unfold variableAt at h
  split_ifs at h <;> cases left <;> simp_all [onSide,separator,variablePair]

private theorem variable_track_no_clause (i : Fin v) (x : Bool) (k : ℕ) (j : Fin q)
    (l : Fin (lit j)) (left : Bool) :
    variableAt (g := g) i x k ≠ onSide left (clause j (some l)) := by
  intro he
  unfold variableAt at he
  split_ifs at he <;> cases left <;> simp_all [onSide,separator,variablePair,clause]

private theorem clause_track_no_variable (i : Fin q) (a : Option (Fin (lit i))) (k : ℕ)
    (j : Fin v) (y : Bool) (u : Fin (max 1 (occ j))) (left : Bool) :
    clauseAt (g := g) i a k ≠ onSide left (variablePair j y u) := by
  intro he
  cases a with
  | none =>
    change skipAt i k = _ at he
    unfold skipAt at he
    split_ifs at he <;> cases left <;> simp_all [onSide,separator,variablePair,clause,skipPair]
  | some a =>
    change literalAt i a k = _ at he
    match k with
    | 0 | 1 | 2 | _+3 => cases left <;> simp_all [literalAt,onSide,separator,variablePair,clause]

private theorem clause_track_only (i j : Fin q) (a : Option (Fin (lit i))) (b : Fin (lit j))
    (k : ℕ) (left : Bool)
    (h : clauseAt (occ := occ) (g := g) i a k = onSide left (clause j (some b))) :
    ∃ he : i=j, he ▸ a = some b := by
  cases a with
  | none =>
    change skipAt i k = _ at h
    unfold skipAt at h
    split_ifs at h <;> cases left <;> simp_all [onSide,separator,clause,skipPair]
  | some a =>
    change literalAt i a k = _ at h
    match k with
    | 0 | 1 | 2 | _+3 => cases left <;> simp_all [literalAt,onSide,separator,clause]

theorem RouteChoices.seen_variable {F : Incidence occ lit} {n : ℕ}
    {P : SimpleTrack (Undirected (g := g) F) n} {h : 0<v+q} {T : BlockTimes F P h}
    (C : RouteChoices T) (i : Fin v) (a left : Bool) (u : Fin (max 1 (occ i))) :
    Seen P (onSide left (variablePair i a u)) ↔ C.truth i=a := by
  constructor
  · rintro ⟨k,hk,hAt⟩
    obtain ⟨j,hl,hu⟩ := T.cover k hk
    have hK : T.enter j+(k-T.enter j)=k := Nat.add_sub_of_le hl
    by_cases hj : j.val<v
    · let j' : Fin v := ⟨j.val,hj⟩
      have he : j=variableBlock j' := Fin.ext rfl
      subst j
      have hLen := C.variableLength j'
      have hp := C.variablePosition j' (k-T.enter (variableBlock j')) (by omega)
      rw [hK,hAt] at hp
      obtain ⟨rfl,ht⟩ := variable_track_only j' i (C.truth j') a u _ left hp.symm
      exact ht
    · let j' : Fin q := ⟨j.val-v,by have := j.isLt; omega⟩
      have he : j=clauseBlock j' := Fin.ext (by dsimp [j',clauseBlock]; omega)
      subst j
      have hLen := C.clauseLength_eq j'
      have hp := C.clausePosition j' (k-T.enter (clauseBlock j')) (by omega)
      rw [hK,hAt] at hp
      exact (clause_track_no_variable j' (C.clause j') _ i a u left hp.symm).elim
  · intro hTruth
    have hB := T.bounded (variableBlock i)
    have hLen := C.variableLength i
    cases left
    · have hP := C.variablePosition i (2*u.val+2) (by have := u.isLt; omega)
      exact ⟨_,by have := u.isLt; omega,by simpa [onSide,hTruth] using hP⟩
    · have hP := C.variablePosition i (2*u.val+1) (by have := u.isLt; omega)
      exact ⟨_,by have := u.isLt; omega,by simpa [onSide,hTruth] using hP⟩

theorem RouteChoices.seen_literal {F : Incidence occ lit} {n : ℕ}
    {P : SimpleTrack (Undirected (g := g) F) n} {h : 0<v+q} {T : BlockTimes F P h}
    (C : RouteChoices T) (j : Fin q) (b : Fin (lit j)) (left : Bool) :
    Seen P (onSide left (clause j (some b))) ↔ C.clause j=some b := by
  constructor
  · rintro ⟨k,hk,hAt⟩
    obtain ⟨i,hl,hu⟩ := T.cover k hk
    have hK : T.enter i+(k-T.enter i)=k := Nat.add_sub_of_le hl
    by_cases hi : i.val<v
    · let i' : Fin v := ⟨i.val,hi⟩
      have he : i=variableBlock i' := Fin.ext rfl
      subst i
      have hLen := C.variableLength i'
      have hp := C.variablePosition i' (k-T.enter (variableBlock i')) (by omega)
      rw [hK,hAt] at hp
      exact (variable_track_no_clause i' (C.truth i') _ j b left hp.symm).elim
    · let i' : Fin q := ⟨i.val-v,by have := i.isLt; omega⟩
      have he : i=clauseBlock i' := Fin.ext (by dsimp [i',clauseBlock]; omega)
      subst i
      have hLen := C.clauseLength_eq i'
      have hp := C.clausePosition i' (k-T.enter (clauseBlock i')) (by omega)
      rw [hK,hAt] at hp
      obtain ⟨he,hChoice⟩ := clause_track_only i' j (C.clause i') b _ left hp.symm
      subst j
      exact hChoice
  · intro hb
    have hB := T.bounded (clauseBlock j)
    have hLen := C.clauseLength_eq j
    rw [hb] at hLen
    change T.exit (clauseBlock j)=T.enter (clauseBlock j)+3 at hLen
    cases left
    · have hp := C.clausePosition j 2 (by simp [hb,clauseLength])
      exact ⟨_,by omega,by simpa [onSide,clauseAt,hb,literalAt] using hp⟩
    · have hp := C.clausePosition j 1 (by simp [hb,clauseLength])
      exact ⟨_,by omega,by simpa [onSide,clauseAt,hb,literalAt] using hp⟩

/-- A marked variable pair survives exactly when its literal is
true. A marked literal pair survives exactly when its track was
unused. Both assertions hold separately on the two shores. -/
theorem RouteChoices.mark_survival {F : Incidence occ lit} {n : ℕ}
    {P : SimpleTrack (Undirected (g := g) F) n} {h : 0<v+q} {T : BlockTimes F P h}
    (C : RouteChoices T) (a : Occurrence lit) (left : Bool) :
    (¬ Seen P (onSide left (markedVariable F a)) ↔ C.truth (F.positions a).1=F.positive a) ∧
    (¬ Seen P (onSide left (markedClause a)) ↔ C.clause a.1≠some a.2) := by
  constructor
  · rw [markedVariable,C.seen_variable]
    cases C.truth (F.positions a).1 <;> cases F.positive a <;> decide
  · rw [markedClause,C.seen_literal]

end PmrLogGap.Affine.Core
