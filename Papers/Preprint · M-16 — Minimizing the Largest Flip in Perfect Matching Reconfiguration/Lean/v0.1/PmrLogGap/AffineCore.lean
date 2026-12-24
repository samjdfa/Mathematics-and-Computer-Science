import PmrLogGap.AffineOrder

namespace PmrLogGap.Affine

variable {v q : ℕ}

abbrev Occurrence (lit : Fin q → ℕ) := Σ j : Fin q, Fin (lit j)

structure Incidence (occ : Fin v → ℕ) (lit : Fin q → ℕ) where
  positions : Occurrence lit ≃ (Σ i : Fin v, Fin (occ i))
  positive : Occurrence lit → Bool

namespace Core

variable {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

abbrev C := CoreShore occ lit g

def separator (i : Fin (v+q)) : C (occ := occ) (lit := lit) (g := g) := .inl i
def variablePair (i : Fin v) (a : Bool) (j : Fin (max 1 (occ i))) : C (lit := lit) (g := g) :=
  .inr (.inl ⟨i,a,j⟩)
def clause (i : Fin q) (j : Option (Fin (lit i))) : C (occ := occ) (g := g) :=
  .inr (.inr (.inl ⟨i,j⟩))
def privatePair (a : Occurrence lit) : C (occ := occ) (g := g) :=
  .inr (.inr (.inr (.inl a)))
def skipPair (i : Fin q) (j : Fin g) : C (occ := occ) (lit := lit) :=
  .inr (.inr (.inr (.inr (.inl (i,j)))))
def wirePair (a : Occurrence lit) (t : Fin 4) (i : Fin (halfWire occ q g)) : C :=
  .inr (.inr (.inr (.inr (.inr (a,t,i)))))

def variableBlock (i : Fin v) : Fin (v+q) := ⟨i.val,by have := i.isLt; omega⟩
def clauseBlock (j : Fin q) : Fin (v+q) := ⟨v+j.val,by have := j.isLt; omega⟩

def following (i : Fin (v+q)) : Fin (v+q) :=
  ⟨(i.val+1)%(v+q),Nat.mod_lt _ (by have := i.isLt; omega)⟩

def markedVariable (F : Incidence occ lit) (a : Occurrence lit) : C (g := g) :=
  let j := F.positions a
  variablePair j.1 (!(F.positive a)) ⟨j.2.val,j.2.isLt.trans_le (le_max_right _ _)⟩

def markedClause (a : Occurrence lit) : C (occ := occ) (g := g) :=
  clause a.1 (some a.2)

def wireLeft (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4) : C (g := g) :=
  if t.val = 0 then markedVariable F a else if t.val = 1 then markedClause a else privatePair a

def wireRight (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4) : C (g := g) :=
  if t.val = 2 then markedVariable F a else if t.val = 3 then markedClause a else privatePair a

/-- The actual bipartite edge relation of the affine core. Old
endpoints and all subdivision vertices are distinguished by their
labels. Every long wire has 2*halfWire+1 edges. -/
inductive Edge (F : Incidence occ lit) : C (occ := occ) (lit := lit) (g := g) → C → Prop
  | join (i : Fin (v+q)) (h : i.val ≠ 0) : Edge F (separator i) (separator i)
  | vEnter (i : Fin v) (a : Bool) (j : Fin (max 1 (occ i))) (hj : j.val = 0) :
      Edge F (variablePair i a j) (separator (variableBlock i))
  | vPair (i : Fin v) (a : Bool) (j : Fin (max 1 (occ i))) :
      Edge F (variablePair i a j) (variablePair i a j)
  | vBetween (i : Fin v) (a : Bool) (j k : Fin (max 1 (occ i))) (h : k.val = j.val+1) :
      Edge F (variablePair i a k) (variablePair i a j)
  | vExit (i : Fin v) (a : Bool) (j : Fin (max 1 (occ i))) (h : j.val+1 = max 1 (occ i)) :
      Edge F (separator (following (variableBlock i))) (variablePair i a j)
  | cEnter (i : Fin q) (j : Option (Fin (lit i))) : Edge F (clause i j) (separator (clauseBlock i))
  | cLiteral (i : Fin q) (j : Fin (lit i)) : Edge F (clause i (some j)) (clause i (some j))
  | cExit (i : Fin q) (j : Option (Fin (lit i))) :
      Edge F (separator (following (clauseBlock i))) (clause i j)
  | skipDirect (i : Fin q) (h : g = 0) : Edge F (clause i none) (clause i none)
  | skipEnter (i : Fin q) (j : Fin g) (h : j.val = 0) :
      Edge F (clause i none) (skipPair i j)
  | skipInternal (i : Fin q) (j k : Fin g) (h : k=j ∨ k.val=j.val+1) :
      Edge F (skipPair i j) (skipPair i k)
  | skipExit (i : Fin q) (j : Fin g) (h : j.val+1=g) :
      Edge F (skipPair i j) (clause i none)
  | wireEnter (a : Occurrence lit) (t : Fin 4) (j : Fin (halfWire occ q g)) (h : j.val=0) :
      Edge F (wireLeft F a t) (wirePair a t j)
  | wireInternal (a : Occurrence lit) (t : Fin 4) (j k : Fin (halfWire occ q g))
      (h : k=j ∨ k.val=j.val+1) : Edge F (wirePair a t j) (wirePair a t k)
  | wireExit (a : Occurrence lit) (t : Fin 4) (j : Fin (halfWire occ q g))
      (h : j.val+1=halfWire occ q g) : Edge F (wirePair a t j) (wireRight F a t)

/-- Distinct wire interiors have disjoint original labels. -/
theorem wirePair_injective (x y : Occurrence lit × Fin 4 × Fin (halfWire occ q g))
    (h : wirePair x.1 x.2.1 x.2.2 = wirePair y.1 y.2.1 y.2.2) : x = y := by
  simpa [wirePair] using h

theorem no_wire_left_endpoint_eq_wire (F : Incidence occ lit) (a b : Occurrence lit)
    (t s : Fin 4) (i : Fin (halfWire occ q g)) :
    wireLeft F a t ≠ wirePair b s i := by
  unfold wireLeft
  split_ifs <;> simp [markedVariable,markedClause,privatePair,variablePair,clause,wirePair]

theorem no_wire_right_endpoint_eq_wire (F : Incidence occ lit) (a b : Occurrence lit)
    (t s : Fin 4) (i : Fin (halfWire occ q g)) :
    wireRight F a t ≠ wirePair b s i := by
  unfold wireRight
  split_ifs <;> simp [markedVariable,markedClause,privatePair,variablePair,clause,wirePair]

/-- A left interior wire label has just its two path neighbors.
The last left interior label reaches the old right endpoint. -/
theorem wire_left_neighbors (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4)
    (i : Fin (halfWire occ q g)) (y : C) :
    Edge F (wirePair a t i) y ↔
      (∃ j : Fin (halfWire occ q g), y = wirePair a t j ∧ (j = i ∨ j.val=i.val+1)) ∨
        (y = wireRight F a t ∧ i.val+1=halfWire occ q g) := by
  constructor
  · generalize h : wirePair a t i = x
    intro he
    cases he <;>
      simp [wirePair,separator,variablePair,clause,skipPair,no_wire_left_endpoint_eq_wire] at h
    · rename_i b s j k hk
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact Or.inl ⟨k,rfl,hk⟩
    · rename_i b s j hj
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact Or.inr ⟨rfl,hj⟩
  · rintro (⟨j,rfl,hj⟩ | ⟨rfl,h⟩)
    · exact .wireInternal a t i j hj
    · exact .wireExit a t i h

/-- A right interior wire label has just its predecessor and
paired left neighbor, with the old left endpoint at index zero. -/
theorem wire_right_neighbors (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4)
    (i : Fin (halfWire occ q g)) (x : C) :
    Edge F x (wirePair a t i) ↔
      (∃ j : Fin (halfWire occ q g), x = wirePair a t j ∧ (i = j ∨ i.val=j.val+1)) ∨
        (x = wireLeft F a t ∧ i.val=0) := by
  constructor
  · generalize h : wirePair a t i = y
    intro he
    cases he <;>
      simp [wirePair,separator,variablePair,clause,skipPair,no_wire_right_endpoint_eq_wire] at h
    · rename_i b s j hj
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact Or.inr ⟨rfl,hj⟩
    · rename_i b s j k hk
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact Or.inl ⟨j,rfl,hk⟩
  · rintro (⟨j,rfl,hj⟩ | ⟨rfl,h⟩)
    · exact .wireInternal a t j i hj
    · exact .wireEnter a t i h

end Core
end PmrLogGap.Affine
