import PmrLogGap.ComplementNecessity

namespace PmrLogGap.Affine.Core

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

/-- Each consecutive pair in the numbered variable track is an
actual edge of the affine core. -/
theorem variableAt_step (F : Incidence occ lit) (i : Fin v) (a : Bool) (k : ℕ)
    (hk : k<2*max 1 (occ i)+1) :
    Undirected (g := g) F (variableAt i a k) (variableAt i a (k+1)) := by
  by_cases h₀ : k=0
  · subst k
    let j : Fin (max 1 (occ i)) := ⟨0,by omega⟩
    rw [variableAt_zero,show 0+1=2*j.val+1 by rfl,variableAt_left]
    exact Edge.vEnter i a j rfl
  · let j : Fin (max 1 (occ i)) := ⟨(k-1)/2,by omega⟩
    have hj : j.val=(k-1)/2 := rfl
    by_cases hOdd : k%2=1
    · have he : k=2*j.val+1 := by omega
      rw [he,variableAt_left,show 2*j.val+1+1=2*j.val+2 by omega,variableAt_right]
      exact Edge.vPair i a j
    · have he : k=2*j.val+2 := by omega
      by_cases hLast : j.val+1=max 1 (occ i)
      · rw [he,variableAt_right,show 2*j.val+2+1=2*max 1 (occ i)+1 by omega,variableAt_exit]
        exact Edge.vExit i a j hLast
      · let j' : Fin (max 1 (occ i)) := ⟨j.val+1,by have := j.isLt; omega⟩
        rw [he,variableAt_right,show 2*j.val+2+1=2*j'.val+1 by rfl,variableAt_left]
        exact Edge.vBetween i a j j' rfl

theorem literalAt_step (F : Incidence occ lit) (i : Fin q) (a : Fin (lit i)) (k : ℕ) (hk : k<3) :
    Undirected (g := g) F (literalAt i a k) (literalAt i a (k+1)) := by
  have h : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases h with rfl | rfl | rfl
  · exact Edge.cEnter i (some a)
  · exact Edge.cLiteral i a
  · exact Edge.cExit i (some a)

theorem skipAt_step (F : Incidence occ lit) (i : Fin q) (k : ℕ) (hk : k<2*g+3) :
    Undirected (g := g) F (skipAt i k) (skipAt i (k+1)) := by
  by_cases h₀ : k=0
  · subst k
    rw [skipAt_zero,skipAt_first]
    exact Edge.cEnter i none
  by_cases h₁ : k=1
  · subst k
    rw [skipAt_first]
    by_cases hg : g=0
    · rw [show 1+1=2*g+2 by omega,skipAt_last]
      exact Edge.skipDirect i hg
    · let j : Fin g := ⟨0,by omega⟩
      rw [show 1+1=2*j.val+2 by rfl,skipAt_right]
      exact Edge.skipEnter i j rfl
  by_cases hLast : k=2*g+2
  · rw [hLast,skipAt_last,show 2*g+2+1=2*g+3 by omega,skipAt_exit]
    exact Edge.cExit i none
  let j : Fin g := ⟨(k-2)/2,by omega⟩
  have hj : j.val=(k-2)/2 := rfl
  by_cases hEven : k%2=0
  · rw [show k=2*j.val+2 by omega,skipAt_right,
      show 2*j.val+2+1=2*j.val+3 by omega,skipAt_left]
    exact Edge.skipInternal i j j (Or.inl rfl)
  · rw [show k=2*j.val+3 by omega,skipAt_left]
    by_cases hEnd : j.val+1=g
    · rw [show 2*j.val+3+1=2*g+2 by omega,skipAt_last]
      exact Edge.skipExit i j hEnd
    · let j' : Fin g := ⟨j.val+1,by have := j.isLt; omega⟩
      have hj' : j'.val=j.val+1 := rfl
      rw [show 2*j.val+3+1=2*j'.val+2 by omega,skipAt_right]
      exact Edge.skipInternal i j j' (Or.inr rfl)

theorem clauseAt_step (F : Incidence occ lit) (i : Fin q) (a : Option (Fin (lit i))) (k : ℕ)
    (hk : k<clauseLength a g) :
    Undirected (g := g) F (clauseAt i a k) (clauseAt i a (k+1)) := by
  cases a
  · exact skipAt_step F i k hk
  · exact literalAt_step F i _ k hk

/-- The local variable track visits each of its selected labelled
vertices once, including its two distinct boundary shores. -/
theorem variableAt_injectiveOn (i : Fin v) (a : Bool) (k l : ℕ)
    (hk : k≤2*max 1 (occ i)+1) (hl : l≤2*max 1 (occ i)+1)
    (he : variableAt (lit := lit) (g := g) i a k=variableAt i a l) : k=l := by
  unfold variableAt at he
  split_ifs at he <;> simp_all [separator,variablePair] <;> omega

theorem literalAt_injectiveOn (i : Fin q) (a : Fin (lit i)) (k l : ℕ)
    (hk : k≤3) (hl : l≤3)
    (he : literalAt (occ := occ) (g := g) i a k=literalAt i a l) : k=l := by
  have h₁ : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  have h₂ : l=0 ∨ l=1 ∨ l=2 ∨ l=3 := by omega
  rcases h₁ with rfl | rfl | rfl | rfl <;>
    rcases h₂ with rfl | rfl | rfl | rfl <;> simp_all [literalAt,separator,clause]

theorem skipAt_injectiveOn (i : Fin q) (k l : ℕ)
    (hk : k≤2*g+3) (hl : l≤2*g+3)
    (he : skipAt (lit := lit) (occ := occ) i k=skipAt (g := g) i l) : k=l := by
  unfold skipAt at he
  split_ifs at he <;> simp_all [separator,clause,skipPair] <;> omega

theorem clauseAt_injectiveOn (i : Fin q) (a : Option (Fin (lit i))) (k l : ℕ)
    (hk : k≤clauseLength a g) (hl : l≤clauseLength a g)
    (he : clauseAt (occ := occ) (g := g) i a k=clauseAt i a l) : k=l := by
  cases a
  · exact skipAt_injectiveOn i k l hk hl he
  · exact literalAt_injectiveOn i _ k l hk hl he

def variableSimpleTrack (F : Incidence occ lit) (i : Fin v) (a : Bool) :
    SimpleTrack (Undirected (g := g) F) (2*max 1 (occ i)+1) :=
  ⟨variableAt i a,variableAt_injectiveOn i a,variableAt_step F i a⟩

def clauseSimpleTrack (F : Incidence occ lit) (i : Fin q) (a : Option (Fin (lit i))) :
    SimpleTrack (Undirected (g := g) F) (clauseLength a g) :=
  ⟨clauseAt i a,clauseAt_injectiveOn i a,clauseAt_step F i a⟩

end PmrLogGap.Affine.Core
