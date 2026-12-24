import SmoothEntropyRelease.FiberSATCorrect
import SmoothEntropyRelease.RationalOracleDecision

namespace SmoothEntropyRelease

open scoped Classical

def clauseSlots {V : Type*} (Q : List (BitClause V)) := (Q.map fun c => c.length+1).sum

@[simp] theorem slots_append {V : Type*} (Q R : List (BitClause V)) :
    clauseSlots (Q++R)=clauseSlots Q+clauseSlots R := by simp [clauseSlots]

private theorem slots_loop {V : Type*} (n K : ℕ) (f : Fin n → List (BitClause V))
    (h : ∀ i, clauseSlots (f i)≤K) : clauseSlots ((List.finRange n).flatMap f)≤n*K := by
  have hs (l : List (Fin n)) : clauseSlots (l.flatMap f)≤l.length*K := by
    induction l with
    | nil => simp [clauseSlots]
    | cons i l ih =>
      rw [List.flatMap_cons,slots_append,List.length_cons,Nat.succ_mul]
      have := h i
      omega
  simpa using hs (List.finRange n)

theorem gateClauses_slots {V : Type*} (a b : Option V) (z : V) (f : F₂ → F₂ → F₂) :
    clauseSlots (gateClauses a b z f)≤16 := by
  cases a <;> cases b <;> norm_num [gateClauses,clauseSlots,forbid]

theorem emitGate_slots {N i j G : ℕ} (a : Fin j) (t : Fin G) (g : BinaryGate) :
    clauseSlots (emitGate (N := N) (i := i) a t g)≤16 := by
  cases g with
  | one => decide
  | sum _ _ | product _ _ => exact gateClauses_slots _ _ _ _

theorem parityClauses_slots {N i j G : ℕ} (a : Fin j) (u : Fin i) (A : AffineSeed N i) :
    clauseSlots (parityClauses (G := G) a u A)≤4+N*16 := by
  unfold parityClauses
  rw [slots_append]
  exact Nat.add_le_add_left (slots_loop N 16 _ (fun _ => gateClauses_slots _ _ _ _)) _

theorem unequalClauses_slots {N i j G : ℕ} (a b : Fin j) :
    clauseSlots (unequalClauses (N := N) (i := i) (G := G) a b)≤N+1+N*16 := by
  unfold unequalClauses
  change (List.ofFn _).length+1+clauseSlots _≤_
  rw [List.length_ofFn]
  exact Nat.add_le_add_left (slots_loop N 16 _ (fun _ => gateClauses_slots _ _ _ _)) _

theorem wireEquals_slots {V : Type*} (w : Option V) (b : F₂) : clauseSlots (wireEquals w b)≤2 := by
  cases w with
  | none => by_cases hb : b=0 <;> simp [wireEquals,hb,clauseSlots]
  | some x => simp [wireEquals,clauseSlots]

def satSlotBudget (N m i j G : ℕ) := j*(G*16+m*2+i*(4+N*16)+j*(N+1+N*16))

theorem FiberQuery.formula_slots (q : FiberQuery) :
    clauseSlots q.formula≤satSlotBudget q.N q.m q.i q.j q.sampler.gates.length := by
  apply slots_loop
  intro a
  simp only [slots_append]
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · exact Nat.add_le_add (slots_loop _ _ _ (fun _ => emitGate_slots _ _ _))
        (slots_loop _ _ _ (fun _ => wireEquals_slots _ _))
    · exact slots_loop _ _ _ (fun _ => parityClauses_slots _ _ _)
  · apply slots_loop
    intro b
    split
    · simp [clauseSlots]
    · exact unequalClauses_slots a b

def variableBudget (N i j G : ℕ) := j*N+(j*G+(j*(i*(N+1))+j*(j*N)))

def taggedVariables (N i j G : ℕ) :
    FiberWire N i j G ≃ (Fin (j*N) ⊕ Fin (j*G) ⊕ Fin (j*(i*(N+1))) ⊕ Fin (j*(j*N))) where
  toFun
    | .seed a k => .inl (finProdFinEquiv (a,k))
    | .gate a t => .inr (.inl (finProdFinEquiv (a,t)))
    | .parity a u t => .inr (.inr (.inl (finProdFinEquiv (a,finProdFinEquiv (u,t)))))
    | .difference a b k => .inr (.inr (.inr (finProdFinEquiv (a,finProdFinEquiv (b,k)))))
  invFun
    | .inl n => .seed (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2
    | .inr (.inl n) => .gate (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2
    | .inr (.inr (.inl n)) =>
      let p := finProdFinEquiv.symm n
      let v := finProdFinEquiv.symm p.2
      .parity p.1 v.1 v.2
    | .inr (.inr (.inr n)) =>
      let p := finProdFinEquiv.symm n
      let v := finProdFinEquiv.symm p.2
      .difference p.1 v.1 v.2
  left_inv := by intro q; cases q <;> simp
  right_inv := by rintro (i|i|i|i) <;> simp

def wireNumber (N i j G : ℕ) : FiberWire N i j G ≃ Fin (variableBudget N i j G) :=
  (taggedVariables N i j G).trans ((Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv)

abbrev NumberedCNF := List (List (ℕ × Bool))

def FiberQuery.numbered (q : FiberQuery) : NumberedCNF :=
  q.formula.map (fun c => c.map (fun l =>
    ((wireNumber q.N q.i q.j q.sampler.gates.length l.1).val,pathBit l.2)))

def SatisfiableCNF (Q : NumberedCNF) := ∃ s : ℕ → Bool, ∀ c∈Q, ∃ l∈c, s l.1=l.2

theorem FiberQuery.numbered_sat (q : FiberQuery) : SatisfiableCNF q.numbered ↔ q.yes := by
  rw [←q.satisfiable_iff]
  let E := wireNumber q.N q.i q.j q.sampler.gates.length
  let conv := fun p : QueryWire q × F₂ => ((E p.1).val,pathBit p.2)
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨fun z => pathBit.symm (s (E z).val),?_⟩
    intro c hc
    obtain ⟨l,hl,hv⟩ := hs (c.map conv) (List.mem_map.mpr ⟨c,hc,rfl⟩)
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
    exact ⟨p,hp,(congrArg pathBit.symm hv).trans (pathBit.symm_apply_apply p.2)⟩
  · rintro ⟨s,hs⟩
    let b (n : ℕ) := if h : n<variableBudget q.N q.i q.j q.sampler.gates.length then
      pathBit (s (E.symm ⟨n,h⟩)) else false
    refine ⟨b,?_⟩
    intro c hc
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hc
    obtain ⟨p,hp,hv⟩ := hs l hl
    refine ⟨conv p,List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
    simp [b,conv,(E p.1).isLt,E.symm_apply_apply,hv]

/-- A single ordinary SAT query for each encoded oracle invocation. -/
noncomputable def askSAT (bits : List Bool) : Bool := by
  classical
  exact match getQuery bits with
    | some (q,[]) => decide (SatisfiableCNF q.numbered)
    | _ => false

theorem askSAT_eq : askSAT=fiberAnswer := by
  funext bits
  cases h : getQuery bits with
  | none => simp [askSAT,fiberAnswer,h]
  | some p =>
    rcases p with ⟨q,rest⟩
    cases rest <;> simp [askSAT,fiberAnswer,h,q.numbered_sat]

theorem sat_estimator_correct {N m n B fuel : ℕ} (C : GateSampler N m) (x : BitStrings m)
    (hn : 0<n) (hf : 8*B+1≤2^fuel) (tape : FiberTapes N n) :
    runFiberEstimator askSAT C x B fuel tape =
      truncatedFiberEstimate (B := B) (labeledFiber C.result x) hn tape := by
  rw [askSAT_eq,runFiberEstimator_spec C x B fuel hn hf]

end SmoothEntropyRelease
