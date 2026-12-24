import PmrLogGap.AffineCore

namespace PmrLogGap.Affine

variable {X : Type*} {adj : X → X → Prop}

/-- In a simple path all positions up to its stated length are
distinct, and successive positions use actual graph edges. -/
structure SimpleTrack (adj : X → X → Prop) (n : ℕ) where
  at : ℕ → X
  injectiveOn : ∀ i j, i ≤ n → j ≤ n → at i = at j → i = j
  step : ∀ i < n, adj (at i) (at (i+1))

/-- A private wire has no exit from an interior position except to
one of its two adjacent positions. -/
structure PrivateWire (adj : X → X → Prop) (length : ℕ) where
  at : ℕ → X
  neighbors : ∀ i, 0 < i → i < length → ∀ y, adj (at i) y →
    y = at (i-1) ∨ y = at (i+1)

def PrivateWire.reverse {l : ℕ} (W : PrivateWire adj l) : PrivateWire adj l where
  at i := W.at (l-i)
  neighbors i h₁ h₂ y h := by
    rcases W.neighbors (l-i) (by omega) (by omega) y h with h | h
    · exact Or.inr (by simpa [show l-i-1=l-(i+1) by omega] using h)
    · exact Or.inl (by simpa [show l-i+1=l-(i-1) by omega] using h)

/-- Once a simple path enters a wire from the preceding position,
it must go forward to the far endpoint. -/
theorem wire_follow_to_end {n l : ℕ} (P : SimpleTrack adj n) (W : PrivateWire adj l)
    (hEnd : ∀ j, 0 < j → j < l → P.at n ≠ W.at j)
    (i j : ℕ) (hi : 0 < i) (hin : i ≤ n) (hj : 0 < j) (hjl : j ≤ l)
    (hAt : P.at i = W.at j) (hPrev : P.at (i-1) = W.at (j-1)) :
    i+(l-j) ≤ n := by
  induction hD : l-j using Nat.strong_induction_on generalizing i j with
  | h d ih =>
    by_cases hLast : j=l
    · omega
    · have hjl' : j < l := by omega
      have hi' : i < n := by
        by_contra he
        have hEq : i=n := by omega
        exact hEnd j hj hjl' (hEq ▸ hAt)
      have hAdj := P.step i hi'
      rw [hAt] at hAdj
      rcases W.neighbors j hj hjl' _ hAdj with h | h
      · have hEq := P.injectiveOn (i+1) (i-1) (by omega) (by omega) (h.trans hPrev.symm)
        omega
      · have hStep := ih (l-(j+1)) (by omega) (i+1) (j+1) (by omega) (by omega)
          (by omega) (by omega) h (by simpa using hAt) rfl
        omega

/-- A forward entry determines the label at every remaining position
of the traversed segment, including the far endpoint. -/
theorem wire_follow_positions {n l : ℕ} (P : SimpleTrack adj n) (W : PrivateWire adj l)
    (hEnd : ∀ j, 0 < j → j < l → P.at n ≠ W.at j)
    (i j : ℕ) (hi : 0 < i) (hin : i ≤ n) (hj : 0 < j) (hjl : j ≤ l)
    (hAt : P.at i = W.at j) (hPrev : P.at (i-1) = W.at (j-1)) :
    ∀ k ≤ l-j, i+k ≤ n ∧ P.at (i+k) = W.at (j+k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hK
    cases k with
    | zero => simpa using And.intro hin hAt
    | succ k =>
      have hk := ih k (by omega) (by omega)
      have hjk : j+k < l := by omega
      have hn : i+k < n := by
        by_contra hn
        have he : i+k=n := by omega
        exact hEnd (j+k) (by omega) hjk (he ▸ hk.2)
      have hOld : P.at (i+k-1) = W.at (j+k-1) := by
        cases k with
        | zero => simpa using hPrev
        | succ k =>
          have hb := (ih k (by omega) (by omega)).2
          simpa [show i+(k+1)-1=i+k by omega,
            show j+(k+1)-1=j+k by omega] using hb
      have hStep := P.step (i+k) hn
      rw [hk.2] at hStep
      rcases W.neighbors (j+k) (by omega) hjk _ hStep with h | h
      · have he := P.injectiveOn (i+k+1) (i+k-1) (by omega) (by omega) (h.trans hOld.symm)
        omega
      · exact ⟨by omega,by simpa [Nat.add_assoc] using h⟩

theorem wire_follow_segment {n l : ℕ} (P : SimpleTrack adj n) (W : PrivateWire adj l)
    (hEnd : ∀ j, 0 < j → j < l → P.at n ≠ W.at j) (s : ℕ)
    (hs : s+1 ≤ n) (hl : 0 < l) (hStart : P.at s = W.at 0)
    (hFirst : P.at (s+1) = W.at 1) :
    s+l ≤ n ∧ ∀ j ≤ l, P.at (s+j) = W.at j := by
  have hp := wire_follow_positions P W hEnd (s+1) 1 (by omega) hs (by omega)
    (by omega) hFirst (by simpa using hStart)
  have hN := (hp (l-1) (by omega)).1
  refine ⟨by omega,?_⟩
  intro j hj
  cases j with
  | zero => simpa using hStart
  | succ j =>
    simpa [show s+1+j=s+(j+1) by omega,Nat.add_comm 1 j] using (hp j (by omega)).2

/-- Any simple path meeting a wire interior, with both ends outside
the interior, traverses the entire wire. The least interior visit
has come from one endpoint, and the reversed case is symmetric. -/
theorem private_wire_length {n l : ℕ} (P : SimpleTrack adj n) (W : PrivateWire adj l) (adj_symm : Symmetric adj)
    (hStart : ∀ j, 0 < j → j < l → P.at 0 ≠ W.at j)
    (hEnd : ∀ j, 0 < j → j < l → P.at n ≠ W.at j)
    (hHit : ∃ i ≤ n, ∃ j, 0 < j ∧ j < l ∧ P.at i = W.at j) :
    l ≤ n := by
  classical
  let i := Nat.find hHit
  obtain ⟨hin,j,hj,hjl,hAt⟩ := Nat.find_spec hHit
  have hi : 0 < i := by
    by_contra h
    have he : i=0 := by omega
    exact hStart j hj hjl (he ▸ hAt)
  have hp : ∀ a, 0 < a → a < l → P.at (i-1) ≠ W.at a := by
    intro a ha hal he
    have hl : i ≤ i-1 := Nat.find_min' hHit ⟨by omega,a,ha,hal,he⟩
    omega
  -- Use symmetry at the entering edge. The private wire hypotheses
  -- below are applied to the symmetric graph relation.
  have hAdj := P.step (i-1) (by omega : i-1 < n)
  rw [show i-1+1=i by omega,hAt] at hAdj
  have hPrev : P.at (i-1) = W.at (j-1) ∨ P.at (i-1) = W.at (j+1) := by
    exact W.neighbors j hj hjl _ (adj_symm hAdj)
  rcases hPrev with h | h
  · have hj' : j=1 := by
      by_contra h'
      exact hp (j-1) (by omega) (by omega) h
    have hN := wire_follow_to_end P W hEnd i j hi hin hj hjl.le hAt h
    omega
  · have hj' : j+1=l := by
      by_contra h'
      exact hp (j+1) (by omega) (by omega) h
    let W' := W.reverse
    have hEnd' (j : ℕ) (h₁ : 0 < j) (h₂ : j < l) : P.at n ≠ W'.at j :=
      hEnd (l-j) (by omega) (by omega)
    have ha : P.at i = W'.at 1 := by
      change P.at i = W.at (l-1)
      rwa [show l-1 = j by omega]
    have hb : P.at (i-1) = W'.at (1-1) := by
      change P.at (i-1) = W.at (l-(1-1))
      simpa [hj'] using h
    have hN := wire_follow_to_end P W' hEnd' i 1 hi hin (by omega) (by omega) ha hb
    omega

end PmrLogGap.Affine
