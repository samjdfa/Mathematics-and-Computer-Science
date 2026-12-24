import PmrLogGap.BlockTraversal

open scoped BigOperators

namespace PmrLogGap.Affine.Core

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

private theorem sum_fin_initial (m : ℕ) (f : Fin m → ℕ) :
    ∀ k (hk : k≤m), ∑ i : Fin k, f ⟨i.val,i.isLt.trans_le hk⟩ =
      ∑ i ∈ Finset.range k, if hi : i<m then f ⟨i,hi⟩ else 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    rw [Fin.sum_univ_castSucc,Finset.sum_range_succ]
    have hKm : k<m := by omega
    simpa [Fin.castSucc,Fin.last,hKm] using
      congrArg (fun x => x+f ⟨k,hKm⟩) (ih (by omega))

theorem BlockTimes.length_sum {F : Incidence occ lit} {n : ℕ}
    {P : SimpleTrack (Undirected (g := g) F) n} {h : 0<v+q} (T : BlockTimes F P h)
    (length : Fin (v+q) → ℕ) (hLength : ∀ i, T.exit i=T.enter i+length i) :
    n=(v+q-1)+∑ i, length i := by
  let len (k : ℕ) := if h : k<v+q then length ⟨k,h⟩ else 0
  have hPrefix (k : ℕ) : ∀ hk : k<v+q,
      T.enter ⟨k,hk⟩ = k+∑ j ∈ Finset.range k, len j := by
    induction k with
    | zero => intro hk; simpa using T.entry_zero
    | succ k ih =>
      intro hk
      have hNow : k<v+q := by omega
      have hEnter := T.consecutive ⟨k,hNow⟩ hk
      rw [hLength,ih hNow,Finset.sum_range_succ]
      simp [len,hNow] at *
      omega
  let k := v+q-1
  have hk : k<v+q := by dsimp [k]; omega
  have hLast : k+1=v+q := by dsimp [k]; omega
  have hEnd := T.outside_exit ⟨k,hk⟩ hLast
  rw [hLength,hPrefix k hk] at hEnd
  have hSum : (∑ i : Fin (v+q), length i) = ∑ j ∈ Finset.range (k+1), len j := by
    rw [hLast]
    exact sum_fin_initial (v+q) length (v+q) le_rfl
  rw [hSum,Finset.sum_range_succ]
  simp [len,hk]
  omega

noncomputable def routeLengths (occ : Fin v → ℕ) (lit : Fin q → ℕ)
    (a : (j : Fin q) → Option (Fin (lit j))) (g : ℕ) (i : Fin (v+q)) : ℕ :=
  if hi : i.val<v then 2*max 1 (occ ⟨i.val,hi⟩)+1
  else clauseLength (a ⟨i.val-v,by have := i.isLt; omega⟩) g

theorem routeLengths_variable (a : (j : Fin q) → Option (Fin (lit j))) (i : Fin v) :
    routeLengths occ lit a g (variableBlock i)=2*max 1 (occ i)+1 := by
  simp [routeLengths,variableBlock,i.isLt]

theorem routeLengths_clause (a : (j : Fin q) → Option (Fin (lit j))) (i : Fin q) :
    routeLengths occ lit a g (clauseBlock i)=clauseLength (a i) g := by
  simp [routeLengths,clauseBlock,show ¬ v+i.val<v by omega]

private theorem all_blocks (i : Fin (v+q)) :
    (∃ j : Fin v, variableBlock j=i) ∨ (∃ j : Fin q, clauseBlock j=i) := by
  by_cases hi : i.val<v
  · exact Or.inl ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
  · exact Or.inr ⟨⟨i.val-v,by have := i.isLt; omega⟩,Fin.ext (by simp [clauseBlock]; omega)⟩

/-- The total length of any wire-free simple terminal path is the
manuscript baseline plus exactly two g edges for each selected skip.
All the positions of its chosen variable and clause tracks are
retained for the complementary matching argument. -/
theorem short_route_length (F : Incidence occ lit) (h : 0<v+q) {n : ℕ}
    (P : SimpleTrack (Undirected (g := g) F) n)
    (hStart : P.at 0 = .inr (separator ⟨0,h⟩))
    (hEnd : P.at n = .inl (separator ⟨0,h⟩))
    (hWire : ∀ k≤n, ¬ onWire (P.at k)) :
    ∃ (T : BlockTimes F P h) (truth : Fin v → Bool) (a : (j : Fin q) → Option (Fin (lit j))),
      n=baseline occ q+2*g*((Finset.univ : Finset (Fin q)).filter (fun j => a j=none)).card ∧
      (∀ i k, k≤2*max 1 (occ i)+1 →
        P.at (T.enter (variableBlock i)+k)=variableAt i (truth i) k) ∧
      (∀ j k, k≤clauseLength (a j) g →
        P.at (T.enter (clauseBlock j)+k)=clauseAt j (a j) k) := by
  classical
  obtain ⟨T⟩ := block_times F h P hStart hEnd hWire
  have hV := variable_block_interval F h P T hWire
  have hC := clause_block_interval F h P T hWire
  choose truth hVLength hVP using hV
  choose a hCLength hCP using hC
  have hLength (i : Fin (v+q)) : T.exit i=T.enter i+routeLengths occ lit a g i := by
    rcases all_blocks i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [routeLengths_variable]
      exact hVLength j
    · rw [routeLengths_clause]
      exact hCLength j
  refine ⟨T,truth,a,?_,hVP,hCP⟩
  rw [T.length_sum _ hLength,Fin.sum_univ_add]
  have hA (j : Fin q) : clauseLength (a j) g=3+(if a j=none then 2*g else 0) := by
    cases a j <;> simp [clauseLength]
  have hCsum : (∑ j : Fin q, clauseLength (a j) g) =
      3*q+2*g*((Finset.univ : Finset (Fin q)).filter (fun j => a j=none)).card := by
    simp_rw [hA,Finset.sum_add_distrib,← Finset.sum_filter]
    simp [mul_comm]
  have hVsum : (∑ i : Fin v, 2*max 1 (occ i)+1) = 2*variablePairs occ+v := by
    simp [Finset.sum_add_distrib,Finset.mul_sum,variablePairs]
  simp only [show ∀ i : Fin v, Fin.castAdd q i=variableBlock i from fun _ => Fin.ext rfl,
    show ∀ i : Fin q, Fin.natAdd v i=clauseBlock i from fun _ => Fin.ext rfl,
    routeLengths_variable,routeLengths_clause,hVsum,hCsum]
  unfold baseline
  omega

end PmrLogGap.Affine.Core
