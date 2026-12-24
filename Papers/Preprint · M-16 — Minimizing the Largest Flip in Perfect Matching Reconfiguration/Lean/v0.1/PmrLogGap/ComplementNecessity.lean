import PmrLogGap.RouteMarks

namespace PmrLogGap.Affine

variable {X : Type*} {adj : X → X → Prop}

/-- A perfect matching on the vertices surviving the terminal
path, expressed as a symmetric relation with exactly one mate
at each surviving vertex. -/
structure CoverMatching (adj : X → X → Prop) (alive : X → Prop) where
  mate : X → X → Prop
  symmetric : Symmetric mate
  edge : ∀ x y, mate x y → adj x y
  survives : ∀ x y, mate x y → alive x ∧ alive y
  cover : ∀ x, alive x → ∃! y, mate x y

theorem CoverMatching.unique {alive : X → Prop} (M : CoverMatching adj alive)
    {x y z : X} (hy : M.mate x y) (hz : M.mate x z) : y=z := by
  obtain ⟨t,_,ht⟩ := M.cover x (M.survives x y hy).1
  exact (ht y hy).trans (ht z hz).symm

/-- Matching the first edge of an odd private wire forces its
last edge. At each interior vertex exact coverage excludes a
second incoming edge and forces the next available edge. -/
theorem CoverMatching.odd_wire_selected {alive : X → Prop} (M : CoverMatching adj alive)
    (r : ℕ) (W : PrivateWire adj (2*r+1))
    (hAlive : ∀ j, 0<j → j<2*r+1 → alive (W.at j))
    (hNe : ∀ j, 0<j → j<2*r+1 → W.at (j-1) ≠ W.at (j+1))
    (hFirst : M.mate (W.at 0) (W.at 1)) :
    M.mate (W.at (2*r)) (W.at (2*r+1)) := by
  have hForward : ∀ j, j≤r → M.mate (W.at (2*j)) (W.at (2*j+1)) := by
    intro j
    induction j with
    | zero => simpa using hFirst
    | succ j ih =>
      intro hj
      have hPrev := ih (by omega)
      have hp : ¬ M.mate (W.at (2*j+2)) (W.at (2*j+1)) := by
        intro hp
        have he := M.unique (M.symmetric hPrev) (M.symmetric hp)
        exact hNe (2*j+1) (by omega) (by omega)
          (by simpa [show 2*j+1-1=2*j by omega] using he)
      obtain ⟨x,hX,_⟩ := M.cover (W.at (2*j+2)) (hAlive _ (by omega) (by omega))
      rcases W.neighbors (2*j+2) (by omega) (by omega) x (M.edge _ _ hX) with he | he
      · rw [he,show 2*j+2-1=2*j+1 by omega] at hX
        exact (hp hX).elim
      · rw [he] at hX
        simpa [show 2*(j+1)=2*j+2 by omega] using hX
  exact hForward r le_rfl

namespace Core

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

private theorem wireAt_interior_alive (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4)
    {n : ℕ} (P : SimpleTrack (Undirected (g := g) F) n)
    (hWire : ∀ k≤n, ¬ onWire (P.at k)) (j : ℕ) (hj : 0<j) (hj' : j<2*halfWire occ q g+1) :
    ¬ Seen P (wireAt F a t j) := by
  intro h
  obtain ⟨k,hk,hAt⟩ := h
  let z : Fin (halfWire occ q g) := ⟨(j-1)/2,by omega⟩
  have hz : z.val=(j-1)/2 := rfl
  apply hWire k hk
  by_cases hOdd : j%2=1
  · rw [show j=2*z.val+1 by omega,wireAt_right] at hAt
    exact ⟨a,t,z,Or.inr hAt⟩
  · rw [show j=2*z.val+2 by omega,wireAt_left] at hAt
    exact ⟨a,t,z,Or.inl hAt⟩

private theorem wireAt_distinct_neighbors (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4)
    (j : ℕ) (hj : 0<j) (hJ : j<2*halfWire occ q g+1) :
    wireAt (g := g) F a t (j-1) ≠ wireAt F a t (j+1) := by
  let z : Fin (halfWire occ q g) := ⟨(j-1)/2,by omega⟩
  have hz : z.val=(j-1)/2 := rfl
  by_cases hOdd : j%2=1
  · have he : j=2*z.val+1 := by omega
    rw [he,show 2*z.val+1+1=2*z.val+2 by omega,wireAt_left]
    by_cases h0 : z.val=0
    · rw [show 2*z.val+1-1=0 by omega,wireAt_first]
      intro h
      exact no_wire_left_endpoint_eq_wire F a a t t z (Sum.inl.inj h)
    · let z' : Fin (halfWire occ q g) := ⟨z.val-1,by have := z.isLt; omega⟩
      have hz' : z'.val=z.val-1 := rfl
      rw [show 2*z.val+1-1=2*z'.val+2 by omega,wireAt_left]
      intro h
      have he := wirePair_injective (a,t,z') (a,t,z) (Sum.inl.inj h)
      have ht := congrArg (fun p : Occurrence lit × Fin 4 × Fin (halfWire occ q g) =>
        p.2.2.val) he
      change z'.val=z.val at ht
      omega
  · have he : j=2*z.val+2 := by omega
    rw [he,show 2*z.val+2-1=2*z.val+1 by omega,wireAt_right]
    by_cases hEnd : z.val+1=halfWire occ q g
    · rw [show 2*z.val+2+1=2*halfWire occ q g+1 by omega,wireAt_last]
      intro h
      exact no_wire_right_endpoint_eq_wire F a a t t z (Sum.inr.inj h).symm
    · let z' : Fin (halfWire occ q g) := ⟨z.val+1,by have := z.isLt; omega⟩
      have hz' : z'.val=z.val+1 := rfl
      rw [show 2*z.val+2+1=2*z'.val+1 by omega,wireAt_right]
      intro h
      have he := wirePair_injective (a,t,z) (a,t,z') (Sum.inr.inj h)
      have ht := congrArg (fun p : Occurrence lit × Fin 4 × Fin (halfWire occ q g) =>
        p.2.2.val) he
      change z.val=z'.val at ht
      omega

private theorem wire_is_only_private_neighbor (F : Incidence occ lit) (a : Occurrence lit)
    (y : Vertex (g := g)) (h : Undirected F (.inl (privatePair a)) y) :
    ∃ t j, (t.val=2 ∨ t.val=3) ∧ j.val=0 ∧ y = .inr (wirePair a t j) := by
  cases y with
  | inl y => exact h.elim
  | inr y =>
    generalize he : privatePair a = x
    have h' : Edge F x y := he ▸ h
    cases h' <;> simp [privatePair,separator,variablePair,clause,skipPair,wirePair] at he
    rename_i b t j hj
    unfold wireLeft at he
    by_cases h₀ : t.val=0
    · simp [h₀,markedVariable,privatePair,variablePair] at he
    · by_cases h₁ : t.val=1
      · simp [h₀,h₁,markedClause,privatePair,clause] at he
      · have hab : a=b := by simpa [h₀,h₁,privatePair] using he
        subst b
        exact ⟨t,j,by have := t.isLt; omega,hj,rfl⟩

theorem RouteChoices.private_not_seen {F : Incidence occ lit} {n : ℕ}
    {P : SimpleTrack (Undirected (g := g) F) n} {h : 0<v+q} {T : BlockTimes F P h}
    (C : RouteChoices T) (a : Occurrence lit) (left : Bool) :
    ¬ Seen P (onSide left (privatePair a)) := by
  rintro ⟨k,hk,hHit⟩
  obtain ⟨i,hL,hR⟩ := T.cover k hk
  have hK : T.enter i+(k-T.enter i)=k := Nat.add_sub_of_le hL
  by_cases hi : i.val<v
  · let j : Fin v := ⟨i.val,hi⟩
    have he : i=variableBlock j := Fin.ext rfl
    subst i
    have hLen := C.variableLength j
    have hv := C.variablePosition j (k-T.enter (variableBlock j)) (by omega)
    rw [hK,hHit] at hv
    unfold variableAt at hv
    split_ifs at hv <;> cases left <;> simp_all [onSide,privatePair,separator,variablePair]
  · let j : Fin q := ⟨i.val-v,by have := i.isLt; omega⟩
    have he : i=clauseBlock j := Fin.ext (by dsimp [j,clauseBlock]; omega)
    subst i
    have hLen := C.clauseLength_eq j
    have hc := C.clausePosition j (k-T.enter (clauseBlock j)) (by omega)
    rw [hK,hHit] at hc
    cases ho : C.clause j with
    | none =>
      rw [ho] at hc
      change _ = skipAt _ _ at hc
      unfold skipAt at hc
      split_ifs at hc <;> cases left <;> simp_all [onSide,privatePair,separator,clause,skipPair]
    | some b =>
      rw [ho] at hc
      change _ = literalAt j b _ at hc
      generalize (k-T.enter (clauseBlock j)) = z at hc
      match z with
      | 0 | 1 | 2 | _+3 => cases left <;> simp_all [onSide,literalAt,privatePair,separator,clause]

/-- A short terminal path with a perfect matching of its
complement cannot choose a false literal. The private vertex
forces a matched odd wire through to one surviving marked pair. -/
theorem complement_matching_forces_compatibility {F : Incidence occ lit} {n : ℕ}
    {P : SimpleTrack (Undirected (g := g) F) n} {h : 0<v+q} {T : BlockTimes F P h}
    (C : RouteChoices T) (hWire : ∀ k≤n, ¬ onWire (P.at k))
    (M : CoverMatching (Undirected F) (fun x => ¬ Seen P x)) :
    ∀ a : Occurrence lit, C.clause a.1=some a.2 → C.truth (F.positions a).1=F.positive a := by
  intro a hChosen
  obtain ⟨y,hy,_⟩ := M.cover (.inl (privatePair a)) (C.private_not_seen a true)
  obtain ⟨t,j,ht,hj,rfl⟩ := wire_is_only_private_neighbor F a y (M.edge _ _ hy)
  have hLeft : wireLeft F a t=privatePair a := by
    have hn₀ : t.val≠0 := by omega
    have hn₁ : t.val≠1 := by omega
    simp [wireLeft,hn₀,hn₁]
  have hFirst : M.mate (wireAt F a t 0) (wireAt F a t 1) := by
    rw [wireAt_first,hLeft,show 1=2*j.val+1 by omega,wireAt_right]
    exact hy
  have hLast := M.odd_wire_selected (halfWire occ q g) (affineWireTrack F a t)
    (wireAt_interior_alive F a t P hWire) (wireAt_distinct_neighbors F a t) hFirst
  have hAlive := (M.survives _ _ hLast).2
  change ¬ Seen P (wireAt F a t (2*halfWire occ q g+1)) at hAlive
  rw [wireAt_last] at hAlive
  rcases ht with ht | ht
  · have hp : ¬ Seen P (onSide false (markedVariable F a)) := by
      simpa [wireRight,ht,onSide] using hAlive
    exact (C.mark_survival a false).1.mp hp
  · have hp : ¬ Seen P (onSide false (markedClause a)) := by
      simpa [wireRight,ht,onSide] using hAlive
    exact (((C.mark_survival a false).2.mp hp) hChosen).elim

end Core
end PmrLogGap.Affine
