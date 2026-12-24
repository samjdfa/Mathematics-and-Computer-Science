import SmoothEntropyRelease.FiberQueryEncoding

namespace SmoothEntropyRelease

theorem readWire_past_end (s : List F₂) (i : ℕ) (h : s.length≤i) :
    readWire s i=(0,s.length+1) := by
  induction s generalizing i with
  | nil => rfl
  | cons b s ih =>
    cases i with
    | zero => simp at h
    | succ i => simp [readWire,ih i (by simpa using h)]

theorem readWire_clip (s : List F₂) (i : ℕ) :
    readWire s (min i s.length)=readWire s i := by
  rcases le_total i s.length with h | h
  · simp [h]
  · rw [min_eq_right h,readWire_past_end s s.length le_rfl,readWire_past_end s i h]

def BinaryGate.clip (n : ℕ) : BinaryGate → BinaryGate
  | .one => .one
  | .sum a b => .sum (min a n) (min b n)
  | .product a b => .product (min a n) (min b n)

theorem clippedGate_step (s : List F₂) (g : BinaryGate) :
    gateStep s (g.clip s.length)=gateStep s g := by
  cases g <;> simp [BinaryGate.clip,gateStep,readWire_clip]

def clipGates : ℕ → List BinaryGate → List BinaryGate
  | _,[] => []
  | n,g::t => g.clip n :: clipGates (n+1) t

@[simp] theorem clipGates_length (n : ℕ) (gs : List BinaryGate) :
    (clipGates n gs).length=gs.length := by
  induction gs generalizing n <;> simp_all [clipGates]

theorem clipGates_exec (s : List F₂) (gs : List BinaryGate) :
    executeGates (clipGates s.length gs) s=executeGates gs s := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    simp only [clipGates,executeGates,clippedGate_step]
    rw [show s.length+1=((gateStep s g).1::s).length by rfl,ih]

def GateSampler.clipAddresses {n m : ℕ} (C : GateSampler n m) : GateSampler n m :=
  ⟨clipGates n C.gates,fun j => min (C.output j) (n+C.gates.length)⟩

theorem GateSampler.clipAddresses_result {n m : ℕ} (C : GateSampler n m) :
    C.clipAddresses.result=C.result := by
  funext x i
  let s := List.ofFn x
  have hs : s.length=n := List.length_ofFn
  have he := clipGates_exec s C.gates
  rw [hs] at he
  have hl := (executeGates_size_cost C.gates s).1
  rw [hs] at hl
  change (readWire (executeGates (clipGates n C.gates) s).1 (min (C.output i) (n+C.gates.length))).1=_
  rw [he,←hl,readWire_clip]
  rfl

theorem clipGate_code_length (n : ℕ) (g : BinaryGate) :
    (putGate (g.clip n)).length≤2*n+4 := by
  cases g <;> simp [BinaryGate.clip,putGate,putUnary] <;> omega

theorem clipGates_code_length (n : ℕ) (gs : List BinaryGate) :
    ((clipGates n gs).flatMap putGate).length≤gs.length*(2*(n+gs.length)+4) := by
  induction gs generalizing n with
  | nil => simp [clipGates]
  | cons g gs ih =>
    have hg := clipGate_code_length n g
    have hr := ih (n+1)
    simp only [clipGates,List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    rw [show n+1+gs.length=n+(gs.length+1) by omega] at hr
    omega

theorem putVector_bound {A : Type} (put : A → List Bool) (n K : ℕ)
    (f : Fin n → A) (h : ∀ i, (put (f i)).length≤K) : (putVector put n f).length≤n*K := by
  induction n with
  | zero => simp [putVector]
  | succ n ih =>
    have h₀ := h 0
    have ht := ih (fun i => f i.succ) (fun i => h i.succ)
    rw [putVector,List.length_append,Nat.succ_mul]
    omega

@[simp] theorem putSeed_length (n : ℕ) (x : BitStrings n) : (putSeed n x).length=n := by
  simpa using putVector_width putSeedDigit 1 (fun _ => rfl) n x

def FiberQuery.clipped (q : FiberQuery) : FiberQuery := {q with sampler:=q.sampler.clipAddresses}

theorem FiberQuery.clipped_yes (q : FiberQuery) : q.clipped.yes ↔ q.yes := by
  simp [clipped,yes,GateSampler.clipAddresses_result]

/-- Unary wire addresses cost at most the number of wires already
available. Invalid large addresses are all represented by the same
past-the-end address, which preserves the original zero read. -/
theorem clippedQuery_bit_budget (q : FiberQuery) :
    let G := q.sampler.gates.length
    (putQuery q.clipped).length ≤
      q.N+q.m+q.i+q.j+G+5+G*(2*(q.N+G)+4)+
      q.m*(q.N+G+1)+q.m+q.i*q.N+q.i := by
  intro G
  have hg := clipGates_code_length q.N q.sampler.gates
  have ho := putVector_bound putUnary q.m (q.N+G+1) q.sampler.clipAddresses.output (by
    intro i; simp [GateSampler.clipAddresses,putUnary,G]; omega)
  have hh := putVector_width (putSeed q.N) q.N (putSeed_length q.N) q.i q.hash.1
  simp only [putQuery,FiberQuery.clipped,List.length_append,putSeed_length,hh]
  change _ ≤ _
  simp only [putUnary,List.length_append,List.length_replicate,List.length_cons,List.length_nil,
    GateSampler.clipAddresses,clipGates_length] at *
  dsimp [G] at *
  omega

theorem input_match_budget (q : FiberQuery) :
    q.sampler.matchBudget≤(putQuery q).length*(3*(putQuery q).length+8) := by
  let L := (putQuery q).length
  let G := q.sampler.gates.length
  have h : q.N+G+q.m≤L := by simp [L,G,putQuery,putUnary]; omega
  have hg := Nat.mul_le_mul_left G (show 2*(q.N+G)+4≤2*L+4 by omega)
  have hm := Nat.mul_le_mul_left q.m (show q.N+G+3≤2*L+4 by omega)
  have hsum := Nat.mul_le_mul_right (2*L+4) (show G+q.m≤L by omega)
  rw [Nat.add_mul] at hsum
  change q.N+G*(2*(q.N+G)+4)+q.m*(q.N+G+3)≤L*(3*L+8)
  nlinarith only [hg,hm,hsum,h,Nat.zero_le (L^2),Nat.zero_le G,Nat.zero_le q.m]

theorem checkTuple_encoded_budget (q : FiberQuery) (w : Fin q.j → BitStrings q.N) :
    (checkTuple q.sampler q.label q.hash w).2 ≤
      18*((putQuery q).length+1)^3 := by
  let L := (putQuery q).length
  have hn : q.N≤L := by simp [L,putQuery,putUnary]; omega
  have hi : q.i≤L := by simp [L,putQuery,putUnary]; omega
  have hj : q.j≤L := by simp [L,putQuery,putUnary]; omega
  have hc := input_match_budget q
  have ha := Nat.mul_le_mul hi (show 2*q.N+3≤2*L+3 by omega)
  have hb := Nat.mul_le_mul hj (show 2*q.N+3≤2*L+3 by omega)
  apply (checkTuple_cost _ _ _ _).trans
  have hbuf : q.sampler.matchBudget+q.i*(2*q.N+3)+q.j*(2*q.N+3)+3 ≤
      L*(3*L+8)+2*(L*(2*L+3))+3 := by change _≤L*(3*L+8) at hc; omega
  exact (Nat.mul_le_mul hj hbuf).trans (by change _≤18*(L+1)^3; nlinarith)

end SmoothEntropyRelease
