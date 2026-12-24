import PmrLogGap.VariableOptions

namespace PmrLogGap.Affine.Core

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

private theorem literal_left_neighbors (F : Incidence occ lit) (i : Fin q) (j : Fin (lit i))
    (y : Vertex (g := g)) (h : ShortAdj F (.inl (clause i (some j))) y) :
    y = .inr (separator (clauseBlock i)) ∨ y = .inr (clause i (some j)) := by
  cases y with
  | inl y => exact h.1.elim
  | inr y =>
    have hy := h.2.2
    generalize he : clause i (some j) = x
    have hs : Edge F x y := he ▸ h.1
    cases hs <;> simp [variablePair,separator,clause,skipPair,wirePair] at he
    · obtain ⟨rfl,rfl⟩ := he
      exact Or.inl rfl
    · obtain ⟨rfl,rfl⟩ := he
      exact Or.inr rfl
    · exact (hy ⟨_,_,_,Or.inr rfl⟩).elim

private theorem literal_right_neighbors (F : Incidence occ lit) (i : Fin q) (j : Fin (lit i))
    (y : Vertex (g := g)) (h : ShortAdj F (.inr (clause i (some j))) y) :
    y = .inl (clause i (some j)) ∨ y = .inl (separator (following (clauseBlock i))) := by
  cases y with
  | inr y => exact h.1.elim
  | inl y =>
    have hy := h.2.2
    generalize he : clause i (some j) = x
    have hs : Edge F y x := he ▸ h.1
    cases hs <;> simp [variablePair,separator,clause,skipPair,wirePair] at he
    · obtain ⟨rfl,rfl⟩ := he
      exact Or.inl rfl
    · obtain ⟨rfl,rfl⟩ := he
      exact Or.inr rfl
    · exact (hy ⟨_,_,_,Or.inl rfl⟩).elim

def literalAt (i : Fin q) (j : Fin (lit i)) : ℕ → Vertex (occ := occ) (g := g)
  | 0 => .inr (separator (clauseBlock i))
  | 1 => .inl (clause i (some j))
  | 2 => .inr (clause i (some j))
  | _+3 => .inl (separator (following (clauseBlock i)))

def literalOptionTrack (F : Incidence occ lit) (i : Fin q) (j : Fin (lit i)) :
    PrivateWire (ShortAdj (g := g) F) 3 where
  at := literalAt i j
  neighbors k h₁ h₂ y h := by
    have hk : k=1 ∨ k=2 := by omega
    rcases hk with rfl | rfl
    · exact literal_left_neighbors F i j y h
    · exact literal_right_neighbors F i j y h

private theorem skip_left_endpoint_neighbors (F : Incidence occ lit) (i : Fin q)
    (y : Vertex (g := g)) (h : ShortAdj F (.inl (clause i none)) y) :
    y = .inr (separator (clauseBlock i)) ∨
      (g=0 ∧ y = .inr (clause i none)) ∨
      ∃ j : Fin g, j.val=0 ∧ y = .inr (skipPair i j) := by
  cases y with
  | inl y => exact h.1.elim
  | inr y =>
    have hy := h.2.2
    generalize he : clause i none = x
    have hs : Edge F x y := he ▸ h.1
    cases hs <;> simp [variablePair,separator,clause,skipPair,wirePair] at he
    · obtain ⟨rfl,rfl⟩ := he
      exact Or.inl rfl
    · subst_vars
      exact Or.inr (Or.inl ⟨by assumption,rfl⟩)
    · rename_i i' j hj
      subst_vars
      exact Or.inr (Or.inr ⟨j,hj,rfl⟩)
    · exact (hy ⟨_,_,_,Or.inr rfl⟩).elim

private theorem skip_right_endpoint_neighbors (F : Incidence occ lit) (i : Fin q)
    (y : Vertex (g := g)) (h : ShortAdj F (.inr (clause i none)) y) :
    (g=0 ∧ y = .inl (clause i none)) ∨
      (∃ j : Fin g, j.val+1=g ∧ y = .inl (skipPair i j)) ∨
      y = .inl (separator (following (clauseBlock i))) := by
  cases y with
  | inr y => exact h.1.elim
  | inl y =>
    have hy := h.2.2
    generalize he : clause i none = x
    have hs : Edge F y x := he ▸ h.1
    cases hs <;> simp [variablePair,separator,clause,skipPair,wirePair] at he
    · obtain ⟨rfl,rfl⟩ := he
      exact Or.inr (Or.inr rfl)
    · subst_vars
      exact Or.inl ⟨by assumption,rfl⟩
    · rename_i i' j hj
      subst_vars
      exact Or.inr (Or.inl ⟨j,hj,rfl⟩)
    · exact (hy ⟨_,_,_,Or.inl rfl⟩).elim

private theorem skip_left_neighbors (F : Incidence occ lit) (i : Fin q) (j : Fin g)
    (y : Vertex (g := g)) (h : ShortAdj F (.inl (skipPair i j)) y) :
    y = .inr (skipPair i j) ∨
      (j.val+1=g ∧ y = .inr (clause i none)) ∨
      ∃ k : Fin g, k.val=j.val+1 ∧ y = .inr (skipPair i k) := by
  cases y with
  | inl y => exact h.1.elim
  | inr y =>
    have hy := h.2.2
    generalize he : skipPair i j = x
    have hs : Edge F x y := he ▸ h.1
    cases hs <;> simp [variablePair,separator,clause,skipPair,wirePair] at he
    · rename_i i' a b hab
      obtain ⟨rfl,rfl⟩ := he
      rcases hab with rfl | hab
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨b,hab,rfl⟩)
    · rename_i i' a ha
      obtain ⟨rfl,rfl⟩ := he
      exact Or.inr (Or.inl ⟨ha,rfl⟩)
    · exact (hy ⟨_,_,_,Or.inr rfl⟩).elim

private theorem skip_right_neighbors (F : Incidence occ lit) (i : Fin q) (j : Fin g)
    (y : Vertex (g := g)) (h : ShortAdj F (.inr (skipPair i j)) y) :
    y = .inl (skipPair i j) ∨
      (j.val=0 ∧ y = .inl (clause i none)) ∨
      ∃ k : Fin g, k.val+1=j.val ∧ y = .inl (skipPair i k) := by
  cases y with
  | inr y => exact h.1.elim
  | inl y =>
    have hy := h.2.2
    generalize he : skipPair i j = x
    have hs : Edge F y x := he ▸ h.1
    cases hs <;> simp [variablePair,separator,clause,skipPair,wirePair] at he
    · rename_i i' a ha
      obtain ⟨rfl,rfl⟩ := he
      exact Or.inr (Or.inl ⟨ha,rfl⟩)
    · rename_i i' a b hab
      obtain ⟨rfl,rfl⟩ := he
      rcases hab with rfl | hab
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨a,hab.symm,rfl⟩)
    · exact (hy ⟨_,_,_,Or.inl rfl⟩).elim

def skipAt (i : Fin q) (k : ℕ) : Vertex (occ := occ) (lit := lit) (g := g) :=
  if k=0 then .inr (separator (clauseBlock i))
  else if k=1 then .inl (clause i none)
  else if h : (k-2)/2 < g then
    if k%2=0 then .inr (skipPair i ⟨(k-2)/2,h⟩)
    else .inl (skipPair i ⟨(k-2)/2,h⟩)
  else if k=2*g+2 then .inr (clause i none)
  else .inl (separator (following (clauseBlock i)))

@[simp] theorem skipAt_zero (i : Fin q) :
    skipAt (occ := occ) (lit := lit) (g := g) i 0 = .inr (separator (clauseBlock i)) := by
  simp [skipAt]

@[simp] theorem skipAt_first (i : Fin q) :
    skipAt (occ := occ) (lit := lit) (g := g) i 1 = .inl (clause i none) := by simp [skipAt]

@[simp] theorem skipAt_last (i : Fin q) :
    skipAt (occ := occ) (lit := lit) (g := g) i (2*g+2) = .inr (clause i none) := by
  have h : ¬ (2*g+2-2)/2 < g := by omega
  simp [skipAt,h,show 2*g+2 ≠ 0 by omega,show 2*g+2 ≠ 1 by omega]

@[simp] theorem skipAt_exit (i : Fin q) :
    skipAt (occ := occ) (lit := lit) (g := g) i (2*g+3) =
      .inl (separator (following (clauseBlock i))) := by
  have h : ¬ (2*g+3-2)/2 < g := by omega
  simp [skipAt,h,show 2*g+3 ≠ 0 by omega,show 2*g+3 ≠ 1 by omega,
    show 2*g+3 ≠ 2*g+2 by omega]

@[simp] theorem skipAt_right (i : Fin q) (j : Fin g) :
    skipAt (occ := occ) (lit := lit) i (2*j.val+2) = .inr (skipPair i j) := by
  have h : (2*j.val+2-2)/2=j.val := by omega
  simp [skipAt,h,j.isLt,show 2*j.val+2 ≠ 0 by omega,show 2*j.val+2 ≠ 1 by omega]

@[simp] theorem skipAt_left (i : Fin q) (j : Fin g) :
    skipAt (occ := occ) (lit := lit) i (2*j.val+3) = .inl (skipPair i j) := by
  have h : (2*j.val+3-2)/2=j.val := by omega
  simp [skipAt,h,j.isLt,show 2*j.val+3 ≠ 0 by omega,show 2*j.val+3 ≠ 1 by omega,
    show (2*j.val+3)%2 ≠ 0 by omega]

/-- The skip option has its full subdivided length, including the
two original members of the skip pair. -/
def skipOptionTrack (F : Incidence occ lit) (i : Fin q) :
    PrivateWire (ShortAdj (g := g) F) (2*g+3) where
  at := skipAt i
  neighbors k h₁ h₂ y h := by
    by_cases hFirst : k=1
    · subst k
      rw [skipAt_first] at h
      rcases skip_left_endpoint_neighbors F i y h with h | ⟨h₀,h⟩ | ⟨j,hj,h⟩
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa [h₀] using h)
      · exact Or.inr (by simpa [hj] using (h.trans (skipAt_right i j).symm))
    by_cases hLast : k=2*g+2
    · subst k
      rw [skipAt_last] at h
      rcases skip_right_endpoint_neighbors F i y h with ⟨h₀,h⟩ | ⟨j,hj,h⟩ | h
      · exact Or.inl (by simpa [h₀] using h)
      · have he : 2*g+2-1=2*j.val+3 := by omega
        exact Or.inl (by rw [he,skipAt_left]; exact h)
      · exact Or.inr (by simpa using h)
    have hKg : (k-2)/2 < g := by omega
    let j : Fin g := ⟨(k-2)/2,hKg⟩
    have hj : j.val=(k-2)/2 := rfl
    by_cases hEven : k%2=0
    · have he : k=2*j.val+2 := by omega
      rw [he,skipAt_right] at h
      rw [he]
      rcases skip_right_neighbors F i j y h with h | ⟨h₀,h⟩ | ⟨a,ha,h⟩
      · exact Or.inr (by simpa using h)
      · have hEq : 2*j.val+2-1=1 := by omega
        exact Or.inl (by rw [hEq,skipAt_first]; exact h)
      · have hEq : 2*j.val+2-1=2*a.val+3 := by omega
        exact Or.inl (by rw [hEq,skipAt_left]; exact h)
    · have he : k=2*j.val+3 := by omega
      rw [he,skipAt_left] at h
      rw [he]
      rcases skip_left_neighbors F i j y h with h | ⟨h₀,h⟩ | ⟨a,ha,h⟩
      · have hEq : 2*j.val+3-1=2*j.val+2 := by omega
        exact Or.inl (by rw [hEq,skipAt_right]; exact h)
      · have hEq : 2*j.val+3+1=2*g+2 := by omega
        exact Or.inr (by rw [hEq,skipAt_last]; exact h)
      · have hEq : 2*j.val+3+1=2*a.val+2 := by omega
        exact Or.inr (by rw [hEq,skipAt_right]; exact h)

def clauseLength (a : Option (Fin (lit i))) (g : ℕ) : ℕ :=
  if a.isSome then 3 else 2*g+3

def clauseAt (i : Fin q) (a : Option (Fin (lit i))) (k : ℕ) :
    Vertex (occ := occ) (g := g) :=
  match a with
  | some j => literalAt i j k
  | none => skipAt i k

/-- A clause option fixes every position from its entry to its
exit. Its length is three for a literal and 2g+3 for a skip. -/
theorem clause_option_segment (F : Incidence occ lit) (i : Fin q)
    (a : Option (Fin (lit i))) {n : ℕ} (P : SimpleTrack (ShortAdj (g := g) F) n)
    (s : ℕ) (hs : s+1 ≤ n) (hEnt : P.at s = .inr (separator (clauseBlock i)))
    (hFirst : P.at (s+1) = .inl (clause i a))
    (hEnd : P.at n = .inl (separator (following (clauseBlock i)))) :
    n=s+clauseLength a g ∧
      ∀ k≤clauseLength a g, P.at (s+k)=clauseAt i a k := by
  cases a with
  | some j =>
    have hp := wire_follow_segment P (literalOptionTrack F i j) (fun k hk hl => by
      have he : k=1 ∨ k=2 := by omega
      rcases he with rfl | rfl <;> simp [hEnd,literalOptionTrack,literalAt,separator,clause])
      s hs (by omega) hEnt hFirst
    have he := hp.2 3 (by omega)
    exact ⟨P.injectiveOn n (s+3) le_rfl hp.1 (hEnd.trans he.symm),
      fun k hk => hp.2 k hk⟩
  | none =>
    have hp := wire_follow_segment P (skipOptionTrack F i) (fun k hk hl => by
      rw [hEnd]
      change Sum.inl (separator (following (clauseBlock i))) ≠ skipAt i k
      have hEq : k=1 ∨ k=2*g+2 ∨ (k-2)/2 < g := by omega
      rcases hEq with rfl | rfl | hIdx
      · simp [skipAt_first,separator,clause]
      · simp [skipAt_last,separator,clause]
      · let j : Fin g := ⟨(k-2)/2,hIdx⟩
        have hj : j.val=(k-2)/2 := rfl
        by_cases h₁ : k=1
        · subst k
          simp [skipAt_first,separator,clause]
        · by_cases h₂ : k%2=0
          · rw [show k=2*j.val+2 by omega,skipAt_right]
            simp
          · rw [show k=2*j.val+3 by omega,skipAt_left]
            simp [separator,skipPair])
      s hs (by omega) (by simpa [skipOptionTrack] using hEnt)
        (by simpa [skipOptionTrack] using hFirst)
    have he : P.at (s+(2*g+3)) = .inl (separator (following (clauseBlock i))) := by
      simpa [skipOptionTrack] using hp.2 (2*g+3) le_rfl
    exact ⟨P.injectiveOn n _ le_rfl hp.1 (hEnd.trans he.symm),
      fun k hk => hp.2 k hk⟩

end PmrLogGap.Affine.Core
