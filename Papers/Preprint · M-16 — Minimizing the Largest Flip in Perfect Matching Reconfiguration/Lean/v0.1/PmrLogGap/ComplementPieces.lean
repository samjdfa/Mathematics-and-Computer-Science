import PmrLogGap.RouteConstruction

namespace PmrLogGap.Affine.Core

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

theorem markedVariable_injective (F : Incidence occ lit) :
    Function.Injective (markedVariable (g := g) F) := by
  intro a b h
  apply F.positions.injective
  unfold markedVariable variablePair at h
  have hs := Sum.inl.inj (Sum.inr.inj h)
  obtain ⟨he,hJ⟩ := Sigma.mk.inj_iff.mp hs
  apply Sigma.ext he
  cases he
  have ht := heq_iff_eq.mp hJ
  exact heq_of_eq (Fin.ext (congrArg (fun p => p.2.val) ht))

theorem markedClause_injective : Function.Injective (markedClause (occ := occ) (g := g) (lit := lit)) := by
  intro a b he
  rcases a with ⟨j,i⟩
  rcases b with ⟨j',i'⟩
  simp [markedClause,clause] at he
  obtain ⟨hJ,hI⟩ := he
  subst j'
  have he := Option.some.inj (heq_iff_eq.mp hI)
  cases he
  rfl

/-- Each occurrence has exactly its own two marks, private pair,
and four private subdivisions. -/
def occurrenceShore (F : Incidence occ lit) (a : Occurrence lit) :
    Set (C (g := g)) :=
  {x | x=markedVariable F a ∨ x=markedClause a ∨ x=privatePair a ∨
    ∃ t j, x=wirePair a t j}

theorem occurrence_shores_disjoint (F : Incidence occ lit) :
    Pairwise (fun a b => Disjoint (occurrenceShore (g := g) F a) (occurrenceShore F b)) := by
  intro a b hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  change x=markedVariable F a ∨ x=markedClause a ∨ x=privatePair a ∨
    (∃ t j, x=wirePair a t j) at hx
  change x=markedVariable F b ∨ x=markedClause b ∨ x=privatePair b ∨
    (∃ t j, x=wirePair b t j) at hy
  rcases hx with rfl | rfl | rfl | ⟨t,j,rfl⟩ <;>
    rcases hy with hy | hy | hy | ⟨t',j',hy⟩
  · exact hne (markedVariable_injective F hy)
  · simp [markedVariable,variablePair,markedClause,clause] at hy
  · simp [markedVariable,variablePair,privatePair] at hy
  · simp [markedVariable,variablePair,wirePair] at hy
  · simp [markedVariable,variablePair,markedClause,clause] at hy
  · exact hne (markedClause_injective hy)
  · simp [markedClause,clause,privatePair] at hy
  · simp [markedClause,clause,wirePair] at hy
  · simp [markedVariable,variablePair,privatePair] at hy
  · simp [markedClause,clause,privatePair] at hy
  · exact hne (by simpa [privatePair] using hy)
  · simp [privatePair,wirePair] at hy
  · simp [markedVariable,variablePair,wirePair] at hy
  · simp [markedClause,clause,wirePair] at hy
  · simp [privatePair,wirePair] at hy
  · exact hne (congrArg Prod.fst (wirePair_injective (a,t,j) (b,t',j') hy))

def skipLabel (i : Fin q) : Option (Fin g) → C (occ := occ) (lit := lit) (g := g)
  | none => clause i none
  | some j => skipPair i j

theorem skipLabel_injective (i : Fin q) :
    Function.Injective (skipLabel (occ := occ) (lit := lit) (g := g) i) := by
  rintro (a | _) (b | _) h <;> simp_all [skipLabel,clause,skipPair]

/-- The internal matching of the unused skip track is cyclic on
its paired labels. Left clause-none goes to the first right
subdivision, and the last left subdivision goes to clause-none. -/
def skipMate : Option (Fin g) → Option (Fin g)
  | none => if hg : 0<g then some ⟨0,hg⟩ else none
  | some j => if hj : j.val+1<g then some ⟨j.val+1,hj⟩ else none

def skipMateInv : Option (Fin g) → Option (Fin g)
  | none => if hg : 0<g then some ⟨g-1,by omega⟩ else none
  | some j => if h : j.val=0 then none else some ⟨j.val-1,by have := j.isLt; omega⟩

def skipMatching (g : ℕ) : Option (Fin g) ≃ Option (Fin g) where
  toFun := skipMate
  invFun := skipMateInv
  left_inv := by
    intro a
    cases a with
    | none => by_cases hg : 0<g <;> simp [skipMate,skipMateInv,hg]
    | some j =>
      have hj := j.isLt
      by_cases he : j.val+1<g
      · simp [skipMate,skipMateInv,he,show j.val+1 ≠ 0 by omega]
      · have hg : 0<g := by omega
        have ht : (⟨g-1,by omega⟩ : Fin g)=j := Fin.ext (by omega)
        simp [skipMate,skipMateInv,he,hg,ht]
  right_inv := by
    intro a
    cases a with
    | none =>
      by_cases hg : 0<g
      · have he : ¬g-1+1<g := by omega
        simp [skipMate,skipMateInv,hg,he]
      · simp [skipMate,skipMateInv,hg]
    | some j =>
      have hj := j.isLt
      by_cases he : j.val=0
      · have hg : 0<g := by omega
        have ht : (⟨0,hg⟩ : Fin g)=j := Fin.ext he.symm
        simp [skipMate,skipMateInv,hg,he,ht]
      · have ht : j.val-1+1=j.val := by omega
        simp [skipMate,skipMateInv,he,ht,j.isLt]

theorem skip_matching_edges (F : Incidence occ lit) (i : Fin q) (a : Option (Fin g)) :
    Edge F (skipLabel i a) (skipLabel i (skipMatching g a)) := by
  cases a with
  | none =>
    by_cases h : 0<g
    · simpa [skipMatching,skipMate,h,skipLabel] using Edge.skipEnter (F := F) i ⟨0,h⟩ rfl
    · simpa [skipMatching,skipMate,h,skipLabel] using Edge.skipDirect (F := F) (g := g) i (by omega)
  | some j =>
    by_cases h : j.val+1<g
    · simpa [skipMatching,skipMate,h,skipLabel] using
        Edge.skipInternal (F := F) i j ⟨j.val+1,h⟩ (Or.inr rfl)
    · simpa [skipMatching,skipMate,h,skipLabel] using
        Edge.skipExit (F := F) i j (by have := j.isLt; omega)

theorem skipLabel_outside_occurrence (F : Incidence occ lit) (a : Occurrence lit) (i : Fin q)
    (j : Option (Fin g)) : skipLabel i j ∉ occurrenceShore F a := by
  intro hj
  rcases hj with h | h | h | ⟨t,k,h⟩ <;> cases j <;>
    simp_all [skipLabel,clause,skipPair,markedVariable,variablePair,markedClause,privatePair,wirePair]

end PmrLogGap.Affine.Core
