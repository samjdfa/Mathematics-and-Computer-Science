import PmrLogGap.ComplementGlobal

open scoped BigOperators

namespace PmrLogGap.Affine.Core

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

theorem chosenBlock_variable_at (F : Incidence occ lit) (truth : Fin v → Bool)
    (a : (j : Fin q) → Option (Fin (lit j))) (i : Fin v) (k : ℕ) :
    (chosenBlock (g := g) F truth a (variableBlock i)).track.at k=variableAt i (truth i) k := by
  unfold chosenBlock
  simp [variableBlock,i.isLt,variableSimpleTrack]

theorem chosenBlock_clause_at (F : Incidence occ lit) (truth : Fin v → Bool)
    (a : (j : Fin q) → Option (Fin (lit j))) (i : Fin q) (k : ℕ) :
    (chosenBlock (g := g) F truth a (clauseBlock i)).track.at k=clauseAt i (a i) k := by
  unfold chosenBlock
  simp [clauseBlock,clauseSimpleTrack,show ¬ v+i.val<v by omega]

theorem clauseAt_first_option (i : Fin q) (a : Option (Fin (lit i))) :
    clauseAt (occ := occ) (g := g) i a 1=.inl (clause i a) := by
  cases a <;> simp [clauseAt,literalAt]

/-- The simple route assembled from the prescribed options uses
exactly those options when its labelled path positions are read
back through the separator decomposition. -/
theorem realize_prescribed_route (F : Incidence occ lit) (h : 0<v+q)
    (truth : Fin v → Bool) (a : (j : Fin q) → Option (Fin (lit j))) :
    ∃ n, ∃ P : SimpleTrack (Undirected (g := g) F) n, ∃ T : BlockTimes F P h,
      P.at 0=.inr (separator ⟨0,h⟩) ∧ P.at n=.inl (separator ⟨0,h⟩) ∧
      (∀ k≤n, ¬ onWire (P.at k)) ∧
      ∃ C : RouteChoices T, C.truth=truth ∧ C.clause=a := by
  obtain ⟨n,P,hStart,hEnd,hFree,hPart⟩ := chosen_terminal_route F h truth a
  obtain ⟨T⟩ := block_times F h P hStart hEnd hFree
  obtain ⟨C⟩ := route_choices T hFree
  have hAlign (i : Fin (v+q)) : ∀ k≤routeLengths occ lit a g i,
      P.at (T.enter i+k)=(chosenBlock F truth a i).track.at k := by
    obtain ⟨s,hs,hTrack⟩ := hPart i
    have hFirst := hTrack 0 (Nat.zero_le _)
    rw [Nat.add_zero,(chosenBlock F truth a i).first] at hFirst
    have he := P.injectiveOn (T.enter i) s ((T.ordered i).le.trans (T.bounded i))
      (by omega) ((T.entry_vertex i).trans hFirst.symm)
    simpa [he] using hTrack
  refine ⟨n,P,T,hStart,hEnd,hFree,C,?_,?_⟩
  · funext i
    let u : Fin (max 1 (occ i)) := ⟨0,by omega⟩
    have hK : 1≤2*max 1 (occ i)+1 := by omega
    have hP := C.variablePosition i 1 hK
    have hQ := hAlign (variableBlock i) 1 (by rw [routeLengths_variable]; exact hK)
    rw [chosenBlock_variable_at] at hQ
    have hEq := hP.symm.trans hQ
    rw [show 1=2*u.val+1 by rfl,variableAt_left,variableAt_left] at hEq
    simpa [variablePair] using hEq
  · funext j
    have hK (a : Option (Fin (lit j))) : 1≤clauseLength a g := by
      cases a <;> simp [clauseLength] <;> omega
    have hP := C.clausePosition j 1 (hK _)
    have hQ := hAlign (clauseBlock j) 1 (by rw [routeLengths_clause]; exact hK _)
    rw [chosenBlock_clause_at] at hQ
    have hEq := hP.symm.trans hQ
    rw [clauseAt_first_option,clauseAt_first_option] at hEq
    simpa [clause] using hEq

theorem RouteChoices.exact_length {F : Incidence occ lit} {n : ℕ}
    {P : SimpleTrack (Undirected (g := g) F) n} {h : 0<v+q} {T : BlockTimes F P h}
    (C : RouteChoices T) :
    n=baseline occ q+2*g*((Finset.univ : Finset (Fin q)).filter (fun j => C.clause j=none)).card := by
  have hLength (i : Fin (v+q)) : T.exit i=T.enter i+routeLengths occ lit C.clause g i := by
    by_cases hi : i.val<v
    · let j : Fin v := ⟨i.val,hi⟩
      have he : i=variableBlock j := Fin.ext rfl
      rw [he,routeLengths_variable,C.variableLength]
    · let j : Fin q := ⟨i.val-v,by have := i.isLt; omega⟩
      have he : i=clauseBlock j := Fin.ext (by dsimp [j,clauseBlock]; omega)
      rw [he,routeLengths_clause,C.clauseLength_eq]
  rw [T.length_sum _ hLength,Fin.sum_univ_add]
  have hA (j : Fin q) : clauseLength (C.clause j) g=3+(if C.clause j=none then 2*g else 0) := by
    cases C.clause j <;> simp [clauseLength]
  have hCsum : (∑ j : Fin q, clauseLength (C.clause j) g) =
      3*q+2*g*((Finset.univ : Finset (Fin q)).filter (fun j => C.clause j=none)).card := by
    simp_rw [hA,Finset.sum_add_distrib,← Finset.sum_filter]
    simp [mul_comm]
  have hVsum : (∑ i : Fin v, 2*max 1 (occ i)+1) = 2*variablePairs occ+v := by
    simp [Finset.sum_add_distrib,Finset.mul_sum,variablePairs]
  simp only [show ∀ i : Fin v, Fin.castAdd q i=variableBlock i from fun _ => Fin.ext rfl,
    show ∀ j : Fin q, Fin.natAdd v j=clauseBlock j from fun _ => Fin.ext rfl,
    routeLengths_variable,routeLengths_clause,hVsum,hCsum]
  unfold baseline
  omega

theorem prescribed_compatible_path (F : Incidence occ lit) (h : 0<v+q)
    (truth : Fin v → Bool) (a : (j : Fin q) → Option (Fin (lit j)))
    (hCompat : ∀ b : Occurrence lit, a b.1=some b.2 → truth (F.positions b).1=F.positive b) :
    let d := baseline occ q+2*g*((Finset.univ : Finset (Fin q)).filter (fun j => a j=none)).card
    ∃ P : SimpleTrack (Undirected (g := g) F) d,
      P.at 0=.inr (separator ⟨0,h⟩) ∧ P.at d=.inl (separator ⟨0,h⟩) ∧
      Nonempty (CoverMatching (Undirected F) (fun x => ¬ Seen P x)) := by
  obtain ⟨n,P,T,hStart,hEnd,hFree,C,hTruth,hClause⟩ := realize_prescribed_route F h truth a
  have hC := C.compatible_route_has_cover hFree (by
    intro b hb
    rw [hTruth]
    apply hCompat b
    simpa [hClause] using hb)
  have hLen := C.exact_length
  rw [hClause] at hLen
  subst n
  exact ⟨P,hStart,hEnd,hC⟩

end PmrLogGap.Affine.Core
