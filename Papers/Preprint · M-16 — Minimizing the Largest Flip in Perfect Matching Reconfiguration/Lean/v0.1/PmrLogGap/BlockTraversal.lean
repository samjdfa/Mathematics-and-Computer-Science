import PmrLogGap.ClauseOptions

namespace PmrLogGap.Affine

variable {X : Type*} {adj : X → X → Prop}

def SimpleTrack.segment {n : ℕ} (P : SimpleTrack adj n) (s t : ℕ) (ht : t≤n) :
    SimpleTrack adj (t-s) where
  at k := P.at (s+k)
  injectiveOn i j hi hj he := by
    by_cases h : s≤t
    · have hEq := P.injectiveOn (s+i) (s+j) (by omega) (by omega) he
      omega
    · omega
  step i hi := P.step (s+i) (by omega)

namespace Core

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

structure BlockTimes (F : Incidence occ lit) {n : ℕ}
    (P : SimpleTrack (Undirected (g := g) F) n) (h : 0<v+q) where
  enter : Fin (v+q) → ℕ
  exit : Fin (v+q) → ℕ
  ordered : ∀ i, enter i < exit i
  bounded : ∀ i, exit i ≤ n
  entry_vertex : ∀ i, P.at (enter i) = .inr (separator i)
  exit_vertex : ∀ i, P.at (exit i) = .inl (separator (following i))
  entry_zero : enter ⟨0,h⟩=0
  outside_exit : ∀ i, i.val+1=v+q → exit i=n
  consecutive : ∀ i (hi : i.val+1<v+q), enter ⟨i.val+1,hi⟩=exit i+1
  predecessor : ∀ i, i.val≠0 → 0<enter i ∧ P.at (enter i-1) = .inl (separator i)

theorem block_times (F : Incidence occ lit) (h : 0<v+q) {n : ℕ}
    (P : SimpleTrack (Undirected (g := g) F) n)
    (hStart : P.at 0 = .inr (separator ⟨0,h⟩))
    (hEnd : P.at n = .inl (separator ⟨0,h⟩))
    (hWire : ∀ i≤n, ¬ onWire (P.at i)) :
    Nonempty (BlockTimes F P h) := by
  obtain ⟨k,hk,hPath⟩ := path_crosses_all_separators F h P hStart hEnd hWire
  let prev (i : Fin (v+q)) (hi : i.val≠0) : Fin (v+q-1) :=
    ⟨i.val-1,by have := i.isLt; omega⟩
  let curr (i : Fin (v+q)) (hi : i.val+1<v+q) : Fin (v+q-1) :=
    ⟨i.val,by omega⟩
  let ent (i : Fin (v+q)) := if hi : i.val=0 then 0 else k (prev i hi)+1
  let out (i : Fin (v+q)) := if hi : i.val+1<v+q then k (curr i hi) else n
  have hPrev (i : Fin (v+q)) (hi : i.val≠0) : separatorNumber (prev i hi)=i :=
    Fin.ext (by dsimp [separatorNumber,prev]; omega)
  have hCurr (i : Fin (v+q)) (hi : i.val+1<v+q) :
      separatorNumber (curr i hi)=following i := Fin.ext (by simp [separatorNumber,curr,following,Nat.mod_eq_of_lt hi])
  have he (i : Fin (v+q)) : P.at (ent i) = .inr (separator i) := by
    by_cases hi : i.val=0
    · have hEq : i=⟨0,h⟩ := Fin.ext hi
      simpa [ent,hi,hEq] using hStart
    · simpa [ent,hi,hPrev] using (hPath (prev i hi)).2.2
  have ho (i : Fin (v+q)) : P.at (out i) = .inl (separator (following i)) := by
    by_cases hi : i.val+1<v+q
    · simpa [out,hi,hCurr] using (hPath (curr i hi)).2.1
    · have hEq : i.val+1=v+q := by have := i.isLt; omega
      have hFollow : following i=⟨0,h⟩ := Fin.ext (by simp [following,hEq])
      simpa [out,hi,hFollow] using hEnd
  have hLe (i : Fin (v+q)) : ent i≤out i := by
    by_cases hi : i.val=0
    · simp [ent,hi]
    rw [show ent i=k (prev i hi)+1 by simp [ent,hi]]
    by_cases hj : i.val+1<v+q
    · have hLt : prev i hi < curr i hj := by change i.val-1<i.val; omega
      have hK := hk hLt
      simpa [out,hj] using Nat.succ_le_of_lt hK
    · simpa [out,hj] using Nat.succ_le_of_lt (hPath (prev i hi)).1
  have hLt (i : Fin (v+q)) : ent i<out i := by
    apply lt_of_le_of_ne (hLe i)
    intro hh
    have hf := (he i).symm.trans (hh.symm ▸ ho i)
    exact Sum.noConfusion hf
  refine ⟨⟨ent,out,hLt,?_,he,ho,by simp [ent],?_,?_,?_⟩⟩
  · intro i
    by_cases hi : i.val+1<v+q
    · simpa [out,hi] using (hPath (curr i hi)).1.le
    · simp [out,hi]
  · intro i hi
    simp [out,hi]
  · intro i hi
    have hIdx : prev ⟨i.val+1,hi⟩ (by omega) = curr i hi := Fin.ext (by simp [prev,curr])
    simp [ent,out,hi,show i.val+1 ≠ 0 by omega,hIdx]
  · intro i hi
    refine ⟨by simp [ent,hi],?_⟩
    simpa [ent,hi,hPrev] using (hPath (prev i hi)).2.1

theorem short_entry_neighbor (F : Incidence occ lit) (i : Fin (v+q))
    (x : Vertex (g := g)) (he : ShortAdj F (.inr (separator i)) x) :
    (i.val≠0 ∧ x=.inl (separator i)) ∨
      (∃ j : Fin v, variableBlock j=i ∧ ∃ a : Bool, ∃ u : Fin (max 1 (occ j)),
        u.val=0 ∧ x=.inl (variablePair j a u)) ∨
      ∃ j : Fin q, clauseBlock j=i ∧ ∃ a : Option (Fin (lit j)), x=.inl (clause j a) := by
  cases x with
  | inr x => exact he.1.elim
  | inl x =>
    have hx := he.2.2
    generalize h : separator i = y
    have hs : Edge F x y := h ▸ he.1
    cases hs <;> simp [separator,variablePair,clause,skipPair,wirePair] at h
    · rename_i j hj
      subst j
      exact Or.inl ⟨hj,rfl⟩
    · rename_i j a u hu
      exact Or.inr (Or.inl ⟨j,h.symm,a,u,hu,rfl⟩)
    · rename_i j a
      exact Or.inr (Or.inr ⟨j,h.symm,a,rfl⟩)
    · exact (hx ⟨_,_,_,Or.inl rfl⟩).elim

theorem position_after_block_entry (F : Incidence occ lit) (h : 0<v+q) {n : ℕ}
    (P : SimpleTrack (Undirected (g := g) F) n)
    (T : BlockTimes F P h) (hWire : ∀ k≤n, ¬ onWire (P.at k)) (i : Fin (v+q)) :
    (∃ j : Fin v, variableBlock j=i ∧ ∃ a : Bool, ∃ u : Fin (max 1 (occ j)),
      u.val=0 ∧ P.at (T.enter i+1)=.inl (variablePair j a u)) ∨
    (∃ j : Fin q, clauseBlock j=i ∧ ∃ a : Option (Fin (lit j)),
      P.at (T.enter i+1)=.inl (clause j a)) := by
  have hT := T.ordered i
  have hBound := T.bounded i
  have hAdj : ShortAdj F (P.at (T.enter i)) (P.at (T.enter i+1)) :=
    ⟨P.step _ (by omega),hWire _ (by omega),hWire _ (by omega)⟩
  rw [T.entry_vertex] at hAdj
  rcases short_entry_neighbor F i _ hAdj with ⟨hi,hBack⟩ | hOptions
  · obtain ⟨hPos,hBefore⟩ := T.predecessor i hi
    have hSame := P.injectiveOn (T.enter i+1) (T.enter i-1)
      (by omega) (by omega) (hBack.trans hBefore.symm)
    omega
  · exact hOptions

/-- Each clause interval in the real short path has precisely the
length of its one chosen option. The separator before it excludes a
return step, and the private interior excludes changing options. -/
theorem clause_block_interval (F : Incidence occ lit) (h : 0<v+q) {n : ℕ}
    (P : SimpleTrack (Undirected (g := g) F) n)
    (T : BlockTimes F P h) (hWire : ∀ k≤n, ¬ onWire (P.at k)) (j : Fin q) :
    ∃ a : Option (Fin (lit j)), T.exit (clauseBlock j)=T.enter (clauseBlock j)+clauseLength a g ∧
      ∀ k≤clauseLength a g, P.at (T.enter (clauseBlock j)+k)=clauseAt j a k := by
  obtain hEntry | ⟨j',hj',a,hFirst⟩ :=
    position_after_block_entry F h P T hWire (clauseBlock j)
  · obtain ⟨i,hi,_⟩ := hEntry
    have he := congrArg Fin.val hi
    have := i.isLt
    simp [variableBlock,clauseBlock] at he
    omega
  · have hj : j'=j := Fin.ext (by
      have he := congrArg Fin.val hj'
      simp [clauseBlock] at he
      omega)
    subst j'
    let i := clauseBlock j
    let s := T.enter i
    let t := T.exit i
    have hT : s<t := T.ordered i
    have hN : t≤n := T.bounded i
    let P' : SimpleTrack (ShortAdj (g := g) F) n :=
      ⟨P.at,P.injectiveOn,fun k hk => ⟨P.step k hk,hWire k hk.le,hWire (k+1) (by omega)⟩⟩
    let Q := P'.segment s t hN
    have hEnt : Q.at 0 = .inr (separator i) := by
      simpa [Q,SimpleTrack.segment,P',s] using T.entry_vertex i
    have hF : Q.at (0+1)=.inl (clause j a) := hFirst
    have hEx : Q.at (t-s)=.inl (separator (following i)) := by
      change P.at (s+(t-s))=_
      rw [Nat.add_sub_of_le hT.le]
      exact T.exit_vertex i
    obtain ⟨he,hMatch⟩ := clause_option_segment F j a Q 0 (by omega) hEnt hF hEx
    exact ⟨a,by omega,fun k hk => by
      simpa [Q,SimpleTrack.segment,P',s] using hMatch k hk⟩

/-- The analogous variable interval traverses exactly its selected
truth track. The output retains the selected value of the variable. -/
theorem variable_block_interval (F : Incidence occ lit) (h : 0<v+q) {n : ℕ}
    (P : SimpleTrack (Undirected (g := g) F) n)
    (T : BlockTimes F P h) (hWire : ∀ k≤n, ¬ onWire (P.at k)) (j : Fin v) :
    ∃ a : Bool, T.exit (variableBlock j)=T.enter (variableBlock j)+(2*max 1 (occ j)+1) ∧
      ∀ k≤2*max 1 (occ j)+1, P.at (T.enter (variableBlock j)+k)=variableAt j a k := by
  rcases position_after_block_entry F h P T hWire (variableBlock j) with
    ⟨j',hj',a,u,hu,hFirst⟩ | ⟨i,hi,_⟩
  · have hj : j'=j := Fin.ext (congrArg Fin.val hj')
    subst j'
    let i := variableBlock j
    let s := T.enter i
    let t := T.exit i
    have hT : s<t := T.ordered i
    have hN : t≤n := T.bounded i
    let P' : SimpleTrack (ShortAdj (g := g) F) n :=
      ⟨P.at,P.injectiveOn,fun k hk => ⟨P.step k hk,hWire k hk.le,hWire (k+1) (by omega)⟩⟩
    -- The segment has a separator endpoint regardless of the later blocks.
    let Q := P'.segment s t hN
    have hEx : Q.at (t-s)=.inl (separator (following i)) := by
      change P.at (s+(t-s))=_
      rw [Nat.add_sub_of_le hT.le]
      exact T.exit_vertex i
    have hOutside (k : ℕ) (hk : 0<k) (hl : k<2*max 1 (occ j)+1) :
        Q.at (t-s) ≠ (variableOptionTrack (g := g) F j a).at k := by
      rw [hEx]
      have ha : (k-1)/2 < max 1 (occ j) := by omega
      simp [variableOptionTrack,variableAt,show k≠0 by omega,ha]
      split <;> simp [separator,variablePair]
    have hEnt : Q.at 0 = (variableOptionTrack (g := g) F j a).at 0 := by
      simpa [Q,SimpleTrack.segment,P',s,variableOptionTrack] using T.entry_vertex i
    have hFirst' : Q.at (0+1) = (variableOptionTrack (g := g) F j a).at 1 := by
      change P.at (s+1)=variableAt j a 1
      rw [show 1=2*u.val+1 by omega,variableAt_left]
      exact hFirst
    obtain ⟨hFit,hMatch⟩ := wire_follow_segment Q (variableOptionTrack F j a) hOutside
      0 (by omega) (by omega) hEnt hFirst'
    have hLast : Q.at (2*max 1 (occ j)+1)=.inl (separator (following i)) := by
      simpa [variableOptionTrack,i] using hMatch (2*max 1 (occ j)+1) le_rfl
    have hEq := Q.injectiveOn (t-s) (2*max 1 (occ j)+1) le_rfl
      (by omega) (hEx.trans hLast.symm)
    exact ⟨a,by omega,fun k hk => by
      simpa [Q,SimpleTrack.segment,P',s,variableOptionTrack] using hMatch k hk⟩
  · have he := congrArg Fin.val hi
    have := j.isLt
    simp [clauseBlock,variableBlock] at he
    omega

end Core
end PmrLogGap.Affine
