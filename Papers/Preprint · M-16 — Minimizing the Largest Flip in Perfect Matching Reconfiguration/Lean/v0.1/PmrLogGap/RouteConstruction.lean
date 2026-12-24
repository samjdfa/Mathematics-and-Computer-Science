import PmrLogGap.OptionEdges

namespace PmrLogGap.Affine

variable {X : Type*} {adj : X → X → Prop}

/-- Join disjoint simple tracks by one actual edge. -/
def SimpleTrack.join {m n : ℕ} (P : SimpleTrack adj m) (Q : SimpleTrack adj n)
    (hDis : ∀ i≤m, ∀ j≤n, P.at i ≠ Q.at j) (hEdge : adj (P.at m) (Q.at 0)) :
    SimpleTrack adj (m+1+n) where
  at i := if i≤m then P.at i else Q.at (i-(m+1))
  injectiveOn i j hi hj he := by
    by_cases hI : i≤m <;> by_cases hJ : j≤m
    · simp only [if_pos hI,if_pos hJ] at he
      exact P.injectiveOn i j hI hJ he
    · simp only [if_pos hI,if_neg hJ] at he
      exact (hDis i hI (j-(m+1)) (by omega) he).elim
    · simp only [if_neg hI,if_pos hJ] at he
      exact (hDis j hJ (i-(m+1)) (by omega) he.symm).elim
    · simp only [if_neg hI,if_neg hJ] at he
      have hn := Q.injectiveOn (i-(m+1)) (j-(m+1)) (by omega) (by omega) he
      omega
  step i hi := by
    by_cases he : i<m
    · simpa [show i≤m by omega,show i+1≤m by omega] using P.step i he
    · by_cases hEq : i=m
      · subst i
        simpa using hEdge
      · have h₁ : ¬ i≤m := by omega
        have h₂ : ¬ i+1≤m := by omega
        have h₃ : i+1-(m+1)=i-(m+1)+1 := by omega
        simp only [if_neg h₁,if_neg h₂,h₃]
        exact Q.step (i-(m+1)) (by omega)

@[simp] theorem SimpleTrack.join_left {m n : ℕ} (P : SimpleTrack adj m) (Q : SimpleTrack adj n)
    (hd he) (i : ℕ) (hi : i≤m) : (P.join Q hd he).at i=P.at i := by simp [SimpleTrack.join,hi]

@[simp] theorem SimpleTrack.join_right {m n : ℕ} (P : SimpleTrack adj m) (Q : SimpleTrack adj n)
    (hd he) (j : ℕ) : (P.join Q hd he).at (m+1+j)=Q.at j := by
  simp [SimpleTrack.join,show ¬ m+1+j≤m by omega,show m+1+j-(m+1)=j by omega]

namespace Core

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

private theorem variableAt_owned (i : Fin v) (a : Bool) (k : ℕ) :
    vertexBlock (variableAt (lit := lit) (g := g) i a k)=i.val := by
  unfold variableAt
  split_ifs
  · exact vertexBlock_entry (variableBlock i)
  · rfl
  · rfl
  · exact vertexBlock_exit (variableBlock i)

private theorem clauseAt_owned (i : Fin q) (a : Option (Fin (lit i))) (k : ℕ) :
    vertexBlock (clauseAt (occ := occ) (g := g) i a k)=v+i.val := by
  cases a with
  | none =>
    change vertexBlock (skipAt i k)=_
    unfold skipAt
    split_ifs
    · exact vertexBlock_entry (clauseBlock i)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact vertexBlock_exit (clauseBlock i)
  | some a =>
    change vertexBlock (literalAt i a k)=_
    match k with
    | 0 => exact vertexBlock_entry (clauseBlock i)
    | 1 | 2 => rfl
    | _+3 => exact vertexBlock_exit (clauseBlock i)

private theorem variableAt_not_wire (i : Fin v) (a : Bool) (k : ℕ) :
    ¬ onWire (variableAt (lit := lit) (g := g) i a k) := by
  rintro ⟨b,t,j,h⟩
  unfold variableAt at h
  split_ifs at h <;> simp_all [separator,variablePair,wirePair]

private theorem clauseAt_not_wire (i : Fin q) (a : Option (Fin (lit i))) (k : ℕ) :
    ¬ onWire (clauseAt (occ := occ) (g := g) i a k) := by
  rintro ⟨b,t,j,h⟩
  cases a with
  | none =>
    change skipAt i k = _ ∨ skipAt i k = _ at h
    unfold skipAt at h
    split_ifs at h <;> simp_all [separator,clause,skipPair,wirePair]
  | some a =>
    change literalAt i a k = _ ∨ literalAt i a k = _ at h
    match k with
    | 0 | 1 | 2 | _+3 => simp_all [literalAt,separator,clause,wirePair]

structure ChosenBlock (F : Incidence occ lit) (i : Fin (v+q)) (n : ℕ) where
  track : SimpleTrack (Undirected (g := g) F) n
  first : track.at 0=.inr (separator i)
  last : track.at n=.inl (separator (following i))
  owned : ∀ k≤n, vertexBlock (track.at k)=i.val
  wire_free : ∀ k≤n, ¬ onWire (track.at k)

noncomputable def chosenBlock (F : Incidence occ lit) (truth : Fin v → Bool)
    (a : (j : Fin q) → Option (Fin (lit j))) (i : Fin (v+q)) :
    ChosenBlock (g := g) F i (routeLengths occ lit a g i) := by
  by_cases hi : i.val<v
  · let j : Fin v := ⟨i.val,hi⟩
    have he : i=variableBlock j := Fin.ext rfl
    subst i
    rw [routeLengths_variable]
    exact ⟨variableSimpleTrack F j (truth j),variableAt_zero _ _,variableAt_exit _ _,
      fun k _ => variableAt_owned j (truth j) k,fun k _ => variableAt_not_wire j (truth j) k⟩
  · let j : Fin q := ⟨i.val-v,by have := i.isLt; omega⟩
    have he : i=clauseBlock j := Fin.ext (by dsimp [j,clauseBlock]; omega)
    subst i
    rw [routeLengths_clause]
    refine ⟨clauseSimpleTrack F j (a j),?_,?_,fun k _ => clauseAt_owned j (a j) k,
      fun k _ => clauseAt_not_wire j (a j) k⟩
    · cases a j <;> simp [clauseSimpleTrack,clauseAt,literalAt]
    · cases a j <;> simp [clauseSimpleTrack,clauseAt,clauseLength,literalAt]

structure ChosenPrefix (F : Incidence occ lit) (h : 0<v+q)
    (length : Fin (v+q) → ℕ) (B : ∀ i, ChosenBlock (g := g) F i (length i))
    (last : Fin (v+q)) where
  lengthTotal : ℕ
  track : SimpleTrack (Undirected F) lengthTotal
  first : track.at 0 = .inr (separator ⟨0,h⟩)
  endpoint : track.at lengthTotal=.inl (separator (following last))
  region : ∀ k≤lengthTotal, vertexBlock (track.at k)≤last.val
  wire_free : ∀ k≤lengthTotal, ¬ onWire (track.at k)
  contains : ∀ j, j.val≤last.val → ∃ s, s+length j≤lengthTotal ∧
    ∀ k≤length j, track.at (s+k)=(B j).track.at k

/-- Concatenate the prescribed option tracks in block order. The
owner of every vertex certifies disjointness across blocks, and
the only additions are the original separator edges. -/
theorem construct_prefix (F : Incidence occ lit) (h : 0<v+q)
    (length : Fin (v+q) → ℕ) (B : ∀ i, ChosenBlock (g := g) F i (length i))
    (k : ℕ) (hk : k<v+q) :
    Nonempty (ChosenPrefix F h length B ⟨k,hk⟩) := by
  induction k with
  | zero =>
    let i : Fin (v+q) := ⟨0,hk⟩
    refine ⟨⟨length i,(B i).track,(B i).first,(B i).last,
      fun k hk => ((B i).owned k hk).le,(B i).wire_free,?_⟩⟩
    intro j hj
    have he : j=i := Fin.ext (by dsimp [i]; omega)
    subst j
    exact ⟨0,by simp,by simp⟩
  | succ k ih =>
    let i : Fin (v+q) := ⟨k,by omega⟩
    let j : Fin (v+q) := ⟨k+1,hk⟩
    obtain ⟨P⟩ := ih i.isLt
    let Q := (B j).track
    have hDis (s : ℕ) (hs : s≤P.lengthTotal) (t : ℕ) (ht : t≤length j) :
        P.track.at s≠Q.at t := by
      intro he
      have hEq := congrArg vertexBlock he
      have hp := P.region s hs
      have hq := (B j).owned t ht
      change vertexBlock (Q.at t)=j.val at hq
      rw [hEq,hq] at hp
      exact (Nat.not_succ_le_self k) hp
    have hBridge : Undirected F (P.track.at P.lengthTotal) (Q.at 0) := by
      rw [P.endpoint,(B j).first]
      have he : following i=j := Fin.ext (by simp [following,i,j,Nat.mod_eq_of_lt hk])
      rw [he]
      exact Edge.join j (by dsimp [j]; omega)
    let U := P.track.join Q hDis hBridge
    refine ⟨⟨_,U,?_,?_,?_,?_,?_⟩⟩
    · rw [SimpleTrack.join_left _ _ _ _ 0 (Nat.zero_le _)]
      exact P.first
    · rw [SimpleTrack.join_right]
      exact (B j).last
    · intro s hs
      by_cases hS : s≤P.lengthTotal
      · rw [SimpleTrack.join_left _ _ _ _ _ hS]
        exact (P.region s hS).trans (by dsimp [i,j]; omega)
      · have he : s=P.lengthTotal+1+(s-(P.lengthTotal+1)) := by omega
        conv_lhs => rw [he,SimpleTrack.join_right,show Q.at (s-(P.lengthTotal+1)) =
          (B j).track.at (s-(P.lengthTotal+1)) from rfl,(B j).owned _ (by omega)]
    · intro s hs
      by_cases hS : s≤P.lengthTotal
      · rw [SimpleTrack.join_left _ _ _ _ _ hS]
        exact P.wire_free _ hS
      · have he : s=P.lengthTotal+1+(s-(P.lengthTotal+1)) := by omega
        rw [he,SimpleTrack.join_right]
        exact (B j).wire_free _ (by omega)
    · intro u hu
      by_cases he : u=j
      · subst u
        exact ⟨P.lengthTotal+1,le_rfl,fun t ht => SimpleTrack.join_right _ _ _ _ t⟩
      · have hPrev : u.val≤i.val := by
          have hNe : u.val≠j.val := fun hEq => he (Fin.ext hEq)
          dsimp [i,j] at hNe hu ⊢
          omega
        obtain ⟨s,hs,hTrack⟩ := P.contains u hPrev
        refine ⟨s,by omega,fun t ht => ?_⟩
        rw [SimpleTrack.join_left _ _ _ _ _ (by omega)]
        exact hTrack t ht

theorem chosen_terminal_route (F : Incidence occ lit) (h : 0<v+q)
    (truth : Fin v → Bool) (a : (j : Fin q) → Option (Fin (lit j))) :
    ∃ n, ∃ P : SimpleTrack (Undirected (g := g) F) n,
      P.at 0=.inr (separator ⟨0,h⟩) ∧ P.at n=.inl (separator ⟨0,h⟩) ∧
      (∀ k≤n, ¬ onWire (P.at k)) ∧
      ∀ i, ∃ s, s+routeLengths occ lit a g i≤n ∧ ∀ k≤routeLengths occ lit a g i,
        P.at (s+k)=(chosenBlock F truth a i).track.at k := by
  let j : Fin (v+q) := ⟨v+q-1,by omega⟩
  obtain ⟨P⟩ := construct_prefix F h (routeLengths occ lit a g) (chosenBlock F truth a)
    j.val j.isLt
  have hFollow : following j=⟨0,h⟩ := Fin.ext (by
    have he : j.val+1=v+q := by dsimp [j]; omega
    simp [following,he])
  exact ⟨P.lengthTotal,P.track,P.first,by simpa [hFollow] using P.endpoint,
    P.wire_free,fun i => P.contains i (by have := i.isLt; dsimp [j]; omega)⟩

end Core
end PmrLogGap.Affine
