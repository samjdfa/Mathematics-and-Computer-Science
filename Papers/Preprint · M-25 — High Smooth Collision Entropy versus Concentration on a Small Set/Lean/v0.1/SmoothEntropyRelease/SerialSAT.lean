import SmoothEntropyRelease.IntegerSampleDecision

namespace SmoothEntropyRelease

def putLiteral (l : ℕ × Bool) := l.2 :: putUnary l.1
def getLiteral : BitReader (ℕ × Bool) :=
  readerBind getBit fun s => readerBind getUnary fun i => readerPure (i,s)

theorem getLiteral_put (l : ℕ × Bool) (s : List Bool) : getLiteral (putLiteral l++s)=some (l,s) := by
  cases l; simp [putLiteral,getLiteral,getBit,readerBind,readerPure]

def putClause (c : List (ℕ × Bool)) := putUnary c.length++c.flatMap putLiteral
def getClause : BitReader (List (ℕ × Bool)) := readerBind getUnary (getList getLiteral)

theorem getClause_put (c : List (ℕ × Bool)) (s : List Bool) : getClause (putClause c++s)=some (c,s) := by
  simp [getClause,putClause,readerBind,List.append_assoc,getList_put getLiteral putLiteral getLiteral_put]

def putSAT (v : ℕ) (Q : NumberedCNF) :=
  putUnary v++(putUnary Q.length++Q.flatMap putClause)

def getSATBody : BitReader NumberedCNF := readerBind getUnary (getList getClause)

theorem getSATBody_put (Q : NumberedCNF) (s : List Bool) :
    getSATBody (putUnary Q.length++(Q.flatMap putClause++s))=some (Q,s) := by
  simp [getSATBody,readerBind,getList_put getClause putClause getClause_put]

def clauseTest (a : List Bool) (c : List (ℕ × Bool)) :=
  c.any fun l => decide (a[l.1]?=some l.2)

def satVerifier (bits a : List Bool) :=
  match getUnary bits with
  | none => false
  | some (n,s) =>
    match getSATBody s with
    | some (Q,[]) => decide (a.length=n) && Q.all (clauseTest a)
    | _ => false

def serialSAT (bits : List Bool) := ∃ a : List Bool, satVerifier bits a=true

theorem satVerifier_witness_bound {bits a : List Bool} (h : satVerifier bits a=true) :
    a.length<bits.length := by
  unfold satVerifier at h
  cases hs : getUnary bits with
  | none => simp [hs] at h
  | some p =>
    rcases p with ⟨v,s⟩
    rw [hs] at h
    cases hc : getSATBody s with
    | none => simp [hc] at h
    | some p =>
      rcases p with ⟨Q,t⟩
      cases t with
      | cons _ _ => simp [hc] at h
      | nil =>
        have hl := getUnary_length hs
        have ha : a.length=v := of_decide_eq_true ((Bool.and_eq_true.mp (by simpa [hc] using h)).1)
        omega

def boundedNames (v : ℕ) (Q : NumberedCNF) := ∀ c∈Q, ∀ l∈c, l.1<v

theorem serialSAT_put (v : ℕ) (Q : NumberedCNF) (h : boundedNames v Q) :
    serialSAT (putSAT v Q) ↔ SatisfiableCNF Q := by
  have hb : getSATBody (putUnary Q.length++Q.flatMap putClause)=some (Q,[]) := by
    simpa using getSATBody_put Q []
  simp only [serialSAT,satVerifier,putSAT,getUnary_put,hb,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,clauseTest,List.any_eq_true]
  constructor
  · rintro ⟨a,_,hs⟩
    refine ⟨fun i => a[i]?.getD false,?_⟩
    intro c hc
    obtain ⟨l,hl,ha⟩ := hs c hc
    exact ⟨l,hl,by simp [ha]⟩
  · rintro ⟨s,hs⟩
    refine ⟨List.ofFn (fun i : Fin v => s i.val),List.length_ofFn,?_⟩
    intro c hc
    obtain ⟨l,hl,he⟩ := hs c hc
    have hv := h c hc l hl
    refine ⟨l,hl,?_⟩
    simp [List.getElem?_eq_getElem,hv,he]

theorem FiberQuery.numbered_bounded (q : FiberQuery) :
    boundedNames (variableBudget q.N q.i q.j q.sampler.gates.length) q.numbered := by
  intro c hc l hl
  obtain ⟨c',hc',rfl⟩ := List.mem_map.mp hc
  obtain ⟨l',hl',rfl⟩ := List.mem_map.mp hl
  exact (wireNumber _ _ _ _ l'.1).isLt

private theorem putClause_length (v : ℕ) (c : List (ℕ × Bool)) (h : ∀ l∈c, l.1<v) :
    (putClause c).length≤1+c.length*(v+3) := by
  have bound (l : List (ℕ × Bool)) (hl : ∀ z∈l,z.1<v) :
      (l.flatMap putLiteral).length≤l.length*(v+2) := by
    induction l with
    | nil => simp
    | cons z l ih =>
      have hz := hl z (List.mem_cons_self ..)
      have ht := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
      simp [putLiteral,putUnary,Nat.succ_mul] at *
      omega
  have ht := bound c h
  simp [putClause,putUnary]
  rw [show v+3=(v+2)+1 by omega,Nat.mul_add,mul_one]
  omega

def numberedSlots (Q : NumberedCNF) := (Q.map (fun c => c.length+1)).sum

theorem putSAT_length (v : ℕ) (Q : NumberedCNF) (h : boundedNames v Q) :
    (putSAT v Q).length≤v+2+numberedSlots Q*(v+3) := by
  have aux (l : NumberedCNF) (hl : boundedNames v l) :
      l.length+(l.flatMap putClause).length≤numberedSlots l*(v+3) := by
    induction l with
    | nil => simp [numberedSlots]
    | cons c l ih =>
      have ht := ih (fun _ hc => hl _ (List.mem_cons_of_mem _ hc))
      have ha := putClause_length v c (hl _ (List.mem_cons_self ..))
      change _≤((c.length+1)+numberedSlots l)*(v+3)
      simp only [List.length_cons,List.flatMap_cons,List.length_append,Nat.add_mul,Nat.one_mul]
      omega
  have := aux Q h
  simp [putSAT,putUnary]
  omega

theorem FiberQuery.numbered_slots (q : FiberQuery) : numberedSlots q.numbered=clauseSlots q.formula := by
  simp [FiberQuery.numbered,clauseSlots,numberedSlots,List.map_map,Function.comp_def]

def FiberQuery.satBits (q : FiberQuery) :=
  putSAT (variableBudget q.N q.i q.j q.sampler.gates.length) q.numbered

theorem FiberQuery.satBits_length (q : FiberQuery) :
    let V := variableBudget q.N q.i q.j q.sampler.gates.length
    q.satBits.length≤V+2+satSlotBudget q.N q.m q.i q.j q.sampler.gates.length*(V+3) := by
  intro V
  apply (putSAT_length V _ q.numbered_bounded).trans
  rw [q.numbered_slots]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ q.formula_slots) _

def toSATBits (bits : List Bool) :=
  match getQuery bits with
  | some (q,[]) => q.satBits
  | _ => putSAT 0 [[]]

noncomputable def satAnswer (bits : List Bool) : Bool := by classical exact decide (serialSAT bits)

theorem satAnswer_toSATBits (s : List Bool) : satAnswer (toSATBits s)=fiberAnswer s := by
  have bad : ¬serialSAT (putSAT 0 [[]]) := by
    rw [serialSAT_put 0 [[]] (by simp [boundedNames])]
    simp [SatisfiableCNF]
  cases h : getQuery s with
  | none => simp [satAnswer,toSATBits,fiberAnswer,h,bad]
  | some p =>
    rcases p with ⟨q,t⟩
    cases t with
    | cons _ _ => simp [satAnswer,toSATBits,fiberAnswer,h,bad]
    | nil =>
      simp [satAnswer,toSATBits,fiberAnswer,h,FiberQuery.satBits,
        serialSAT_put _ _ q.numbered_bounded,q.numbered_sat]

/-- The procedure sends actual CNF strings to the oracle, in order. -/
noncomputable def doubledSerialRun {N m : ℕ} (oracle : List Bool → Bool) (C : GateSampler N m) (t : ℕ)
    (s : SampledDecisionTape N (fiberTapeBits N (doubledRepeats N)) (doubledDraws N)) :=
  let run := sampledTranscript (oracle ∘ toSATBits) C (doubledCapBase N) (doubledFuel N)
    (N^2) t (3/(2*(N:ℚ)^2)) s
  (run.1,run.2.map toSATBits)

theorem doubledSerialRun_value {N m : ℕ} (C : GateSampler N m) (t : ℕ)
    (s : SampledDecisionTape N (fiberTapeBits N (doubledRepeats N)) (doubledDraws N)) :
    (doubledSerialRun satAnswer C t s).1=(doubledSATRun C t s).1 := by
  have he : satAnswer ∘ toSATBits=askSAT := by
    rw [askSAT_eq]; exact funext satAnswer_toSATBits
  simp only [doubledSerialRun,doubledSATRun,he]

end SmoothEntropyRelease
