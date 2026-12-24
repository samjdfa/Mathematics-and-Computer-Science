import PmrLogGap.PrivateWire

namespace PmrLogGap.Affine.Core

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

abbrev Vertex := (CoreShore occ lit g) ⊕ (CoreShore occ lit g)

def Undirected (F : Incidence occ lit) : Vertex (g := g) → Vertex → Prop
  | .inl x,.inr y => Edge F x y
  | .inr y,.inl x => Edge F x y
  | _,_ => False

theorem undirected_symmetric (F : Incidence occ lit) : Symmetric (Undirected (g := g) F) :=
  fun {x y} h => by cases x <;> cases y <;> exact h

def wireAt (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4) (i : ℕ) :
    Vertex (g := g) :=
  if h₀ : i = 0 then .inl (wireLeft F a t) else
    if h : (i-1)/2 < halfWire occ q g then
      if i%2=1 then .inr (wirePair a t ⟨(i-1)/2,h⟩)
      else .inl (wirePair a t ⟨(i-1)/2,h⟩)
    else .inr (wireRight F a t)

@[simp] theorem wireAt_first (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4) :
    wireAt (g := g) F a t 0 = .inl (wireLeft F a t) := by simp [wireAt]

@[simp] theorem wireAt_last (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4) :
    wireAt F a t (2*halfWire occ q g+1) = .inr (wireRight F a t) := by
  have h₀ : 2*halfWire occ q g+1 ≠ 0 := by omega
  have h : ¬ (2*halfWire occ q g+1-1)/2 < halfWire occ q g := by omega
  simp [wireAt,h,h₀]

@[simp] theorem wireAt_right (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4)
    (j : Fin (halfWire occ q g)) :
    wireAt F a t (2*j.val+1) = .inr (wirePair a t j) := by
  have h₀ : 2*j.val+1 ≠ 0 := by omega
  have h₁ : (2*j.val+1-1)/2=j.val := by omega
  simp [wireAt,h₀,h₁,j.isLt]

@[simp] theorem wireAt_left (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4)
    (j : Fin (halfWire occ q g)) :
    wireAt F a t (2*j.val+2) = .inl (wirePair a t j) := by
  have h₀ : 2*j.val+2 ≠ 0 := by omega
  have h₁ : (2*j.val+2-1)/2=j.val := by omega
  simp [wireAt,h₀,h₁,j.isLt]

/-- The affine graph's private wire really has the degree-two
interior required by the path-length exclusion theorem. -/
def affineWireTrack (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4) :
    PrivateWire (Undirected (g := g) F) (2*halfWire occ q g+1) where
  at := wireAt F a t
  neighbors i hi hlo y hy := by
    let j : Fin (halfWire occ q g) := ⟨(i-1)/2,by omega⟩
    have hj : j.val=(i-1)/2 := rfl
    by_cases hOdd : i%2=1
    · have he : i=2*j.val+1 := by omega
      subst i
      rw [wireAt_right] at hy
      rcases y with y | y
      · change Edge F y (wirePair a t j) at hy
        rcases (wire_right_neighbors F a t j y).mp hy with
          ⟨k,rfl,hk|hk⟩ | ⟨rfl,hj⟩
        · subst k
          exact Or.inr (by simpa [Nat.add_assoc] using (wireAt_left F a t j).symm)
        · have he : 2*j.val+1-1=2*k.val+2 := by omega
          exact Or.inl (by rw [he,wireAt_left])
        · exact Or.inl (by simp [hj])
      · exact hy.elim
    · have he : i=2*j.val+2 := by omega
      subst i
      rw [wireAt_left] at hy
      rcases y with y | y
      · exact hy.elim
      · change Edge F (wirePair a t j) y at hy
        rcases (wire_left_neighbors F a t j y).mp hy with
          ⟨k,rfl,hk|hk⟩ | ⟨rfl,hj⟩
        · subst k
          have hEq : 2*j.val+2-1=2*j.val+1 := by omega
          exact Or.inl (by rw [hEq,wireAt_right])
        · have he : 2*j.val+2+1=2*k.val+1 := by omega
          exact Or.inr (by rw [he,wireAt_right])
        · have he : 2*j.val+2+1=2*halfWire occ q g+1 := by omega
          exact Or.inr (by rw [he,wireAt_last])

/-- Every core-terminal path no longer than the all-skip route
avoids all interiors of the long connections. -/
theorem short_path_avoids_wires (F : Incidence occ lit) (hq : 0 < q) {n : ℕ}
    (P : SimpleTrack (Undirected (g := g) F) n)
    (hStart : ∀ a t j, P.at 0 ≠ Sum.inl (wirePair a t j) ∧ P.at 0 ≠ Sum.inr (wirePair a t j))
    (hEnd : ∀ a t j, P.at n ≠ Sum.inl (wirePair a t j) ∧ P.at n ≠ Sum.inr (wirePair a t j))
    (hLen : n ≤ baseline occ q+2*g*q) :
    ∀ i ≤ n, ∀ a t j, P.at i ≠ Sum.inl (wirePair a t j) ∧ P.at i ≠ Sum.inr (wirePair a t j) := by
  intro i hi a t j
  have hWire := baseline_odd occ hq g
  let W := affineWireTrack F a t
  have hAway (x : Vertex (occ := occ) (lit := lit) (g := g))
      (h : ∀ j, x ≠ Sum.inl (wirePair a t j) ∧ x ≠ Sum.inr (wirePair a t j)) :
      ∀ k, 0 < k → k < 2*halfWire occ q g+1 → x ≠ W.at k := by
    intro k hk hk'
    let z : Fin (halfWire occ q g) := ⟨(k-1)/2,by omega⟩
    have hZ : z.val=(k-1)/2 := rfl
    change x ≠ wireAt F a t k
    by_cases hOdd : k%2=1
    · have he : k=2*z.val+1 := by omega
      rw [he,wireAt_right]
      exact (h z).2
    · have he : k=2*z.val+2 := by omega
      rw [he,wireAt_left]
      exact (h z).1
  have hNo : ¬ ∃ i ≤ n, ∃ k, 0 < k ∧ k < 2*halfWire occ q g+1 ∧ P.at i = W.at k := by
    intro h
    have hN := private_wire_length P W (undirected_symmetric F)
      (hAway _ (hStart a t)) (hAway _ (hEnd a t)) h
    omega
  constructor
  · intro h
    apply hNo
    exact ⟨i,hi,2*j.val+2,by omega,by have := j.isLt; omega,
      h.trans (wireAt_left F a t j).symm⟩
  · intro h
    apply hNo
    exact ⟨i,hi,2*j.val+1,by omega,by have := j.isLt; omega,
      h.trans (wireAt_right F a t j).symm⟩

end PmrLogGap.Affine.Core
