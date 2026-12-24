import PmrLogGap.AffineSeparators

namespace PmrLogGap.Affine.Core

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

/-- The short-path subgraph retains the old option vertices and
omits every long wire interior. -/
def ShortAdj (F : Incidence occ lit) (x y : Vertex (g := g)) : Prop :=
  Undirected F x y ∧ ¬ onWire x ∧ ¬ onWire y

theorem short_adj_symmetry (F : Incidence occ lit) : Symmetric (ShortAdj (g := g) F) :=
  fun _ _ h => ⟨undirected_symmetric F h.1,h.2.2,h.2.1⟩

/-- The left partner of an option pair has exactly the paired
right vertex and either the preceding pair or the block entry. -/
theorem variable_left_neighbors (F : Incidence occ lit) (i : Fin v) (a : Bool)
    (j : Fin (max 1 (occ i))) (y : Vertex (g := g)) :
    ShortAdj F (.inl (variablePair i a j)) y →
      y = .inr (variablePair i a j) ∨
        (j.val=0 ∧ y=.inr (separator (variableBlock i))) ∨
        ∃ k, k.val+1=j.val ∧ y=.inr (variablePair i a k) := by
  intro h
  cases y with
  | inl y => exact h.1.elim
  | inr y =>
    have hy := h.2.2
    generalize he : variablePair i a j = x
    have hs : Edge F x y := he ▸ h.1
    cases hs <;> simp [variablePair,separator,clause,skipPair,wirePair] at he
    · rename_i i' a' j' hj
      obtain ⟨rfl,rfl,rfl⟩ := he
      exact Or.inr (Or.inl ⟨hj,rfl⟩)
    · obtain ⟨rfl,rfl,rfl⟩ := he
      exact Or.inl rfl
    · rename_i i' a' j' k' hk
      obtain ⟨rfl,rfl,rfl⟩ := he
      exact Or.inr (Or.inr ⟨j',hk.symm,rfl⟩)
    · exact (hy ⟨_,_,_,Or.inr rfl⟩).elim

/-- The right member of an option pair has exactly the paired left
vertex and either the next pair or the block exit. -/
theorem variable_right_neighbors (F : Incidence occ lit) (i : Fin v) (a : Bool)
    (j : Fin (max 1 (occ i))) (x : Vertex (g := g)) :
    ShortAdj F (.inr (variablePair i a j)) x →
      x = .inl (variablePair i a j) ∨
        (j.val+1=max 1 (occ i) ∧ x=.inl (separator (following (variableBlock i)))) ∨
        ∃ k, k.val=j.val+1 ∧ x=.inl (variablePair i a k) := by
  intro h
  cases x with
  | inr x => exact h.1.elim
  | inl x =>
    have hx := h.2.2
    generalize he : variablePair i a j = y
    have hs : Edge F x y := he ▸ h.1
    cases hs <;> simp [variablePair,separator,clause,skipPair,wirePair] at he
    · obtain ⟨rfl,rfl,rfl⟩ := he
      exact Or.inl rfl
    · rename_i i' a' j' k' hk
      obtain ⟨rfl,rfl,rfl⟩ := he
      exact Or.inr (Or.inr ⟨k',hk,rfl⟩)
    · rename_i i' a' j' hj
      obtain ⟨rfl,rfl,rfl⟩ := he
      exact Or.inr (Or.inl ⟨hj,rfl⟩)
    · exact (hx ⟨_,_,_,Or.inl rfl⟩).elim

def variableAt (i : Fin v) (a : Bool) (k : ℕ) : Vertex (lit := lit) (g := g) :=
  if k=0 then .inr (separator (variableBlock i))
  else if h : (k-1)/2 < max 1 (occ i) then
    if k%2=1 then .inl (variablePair i a ⟨(k-1)/2,h⟩)
    else .inr (variablePair i a ⟨(k-1)/2,h⟩)
  else .inl (separator (following (variableBlock i)))

@[simp] theorem variableAt_zero (i : Fin v) (a : Bool) :
    variableAt (lit := lit) (g := g) i a 0 = .inr (separator (variableBlock i)) := by simp [variableAt]

@[simp] theorem variableAt_exit (i : Fin v) (a : Bool) :
    variableAt (lit := lit) (g := g) i a (2*max 1 (occ i)+1) =
      .inl (separator (following (variableBlock i))) := by
  have h : ¬ (2*max 1 (occ i)+1-1)/2 < max 1 (occ i) := by omega
  simp [variableAt,h,show 2*max 1 (occ i)+1 ≠ 0 by omega]

@[simp] theorem variableAt_left (i : Fin v) (a : Bool) (j : Fin (max 1 (occ i))) :
    variableAt (lit := lit) (g := g) i a (2*j.val+1) = .inl (variablePair i a j) := by
  have h : (2*j.val+1-1)/2 = j.val := by omega
  simp [variableAt,h,j.isLt,show 2*j.val+1 ≠ 0 by omega]

@[simp] theorem variableAt_right (i : Fin v) (a : Bool) (j : Fin (max 1 (occ i))) :
    variableAt (lit := lit) (g := g) i a (2*j.val+2) = .inr (variablePair i a j) := by
  have h : (2*j.val+2-1)/2 = j.val := by omega
  simp [variableAt,h,j.isLt,show 2*j.val+2 ≠ 0 by omega]

def variableOptionTrack (F : Incidence occ lit) (i : Fin v) (a : Bool) :
    PrivateWire (ShortAdj (g := g) F) (2*max 1 (occ i)+1) where
  at := variableAt i a
  neighbors k hk hk' y hy := by
    let j : Fin (max 1 (occ i)) := ⟨(k-1)/2,by omega⟩
    have hj : j.val=(k-1)/2 := rfl
    by_cases hOdd : k%2=1
    · have hEq : k=2*j.val+1 := by omega
      rw [hEq,variableAt_left] at hy
      rw [hEq]
      rcases variable_left_neighbors F i a j y hy with h | ⟨h₀,rfl⟩ | ⟨j',hj',rfl⟩
      · exact Or.inr (by simpa [Nat.add_assoc] using h)
      · exact Or.inl (by simp [h₀])
      · have h' : 2*j.val+1-1=2*j'.val+2 := by omega
        exact Or.inl (by rw [h',variableAt_right])
    · have hEq : k=2*j.val+2 := by omega
      rw [hEq,variableAt_right] at hy
      rw [hEq]
      rcases variable_right_neighbors F i a j y hy with h | ⟨h₀,rfl⟩ | ⟨j',hj',rfl⟩
      · have he : 2*j.val+2-1=2*j.val+1 := by omega
        exact Or.inl (by simpa [he] using h)
      · have he : 2*j.val+2+1=2*max 1 (occ i)+1 := by omega
        exact Or.inr (by rw [he,variableAt_exit])
      · have he : 2*j.val+2+1=2*j'.val+1 := by omega
        exact Or.inr (by rw [he,variableAt_left])

/-- In the short-path subgraph entering a variable option consumes
its full length. It cannot switch to the other truth option at an
interior vertex. -/
theorem variable_option_length (F : Incidence occ lit) (i : Fin v) (a : Bool) {n : ℕ}
    (P : SimpleTrack (ShortAdj (g := g) F) n)
    (hStart : ∀ j, 0 < j → j < 2*max 1 (occ i)+1 → P.at 0 ≠ variableAt i a j)
    (hEnd : ∀ j, 0 < j → j < 2*max 1 (occ i)+1 → P.at n ≠ variableAt i a j)
    (hHit : ∃ j ≤ n, ∃ k, 0 < k ∧ k < 2*max 1 (occ i)+1 ∧ P.at j=variableAt i a k) :
    2*max 1 (occ i)+1 ≤ n :=
  private_wire_length P (variableOptionTrack F i a) (short_adj_symmetry F) hStart hEnd hHit

end PmrLogGap.Affine.Core
