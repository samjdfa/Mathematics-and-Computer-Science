import SmoothEntropyRelease.UniformFiberBudget

namespace SmoothEntropyRelease

open scoped Classical

inductive FiberWire (N i j G : ℕ) where
  | seed (a : Fin j) (k : Fin N)
  | gate (a : Fin j) (t : Fin G)
  | parity (a : Fin j) (row : Fin i) (t : Fin (N+1))
  | difference (a b : Fin j) (k : Fin N)
  deriving DecidableEq

abbrev SatAssignment (V : Type*) := V → F₂
abbrev SignedBit (V : Type*) := V × F₂
abbrev BitClause (V : Type*) := List (SignedBit V)

def clauseTrue {V : Type*} (s : SatAssignment V) (c : BitClause V) :=
  ∃ l∈c, s l.1=l.2

def cnfTrue {V : Type*} (s : SatAssignment V) (Q : List (BitClause V)) :=
  ∀ c∈Q, clauseTrue s c

/-- A constant zero stands for reading outside the circuit store. -/
def wireValue {V : Type*} (s : SatAssignment V) (w : Option V) :=
  w.elim 0 s

def forbid {V : Type*} : Option V → F₂ → BitClause V
  | none,_ => []
  | some x,b => [(x,b+1)]

/-- For each feasible pair of input values, forbid the contrary output.
This directly produces clauses of at most three literals, also when
both operands alias or an input address is out of range. -/
def gateClauses {V : Type*} (u v : Option V) (out : V) (f : F₂ → F₂ → F₂) :
    List (BitClause V) :=
  ([0,1] : List F₂).flatMap fun a => ([0,1] : List F₂).flatMap fun b =>
    if (u.isSome || decide (a=0)) && (v.isSome || decide (b=0)) then
      [forbid u a ++ forbid v b ++ [(out,f a b)]]
    else []

private theorem forbid_true {V : Type*} (s : SatAssignment V) (u : Option V) (a : F₂)
    (h : u.isSome=true ∨ a=0) : clauseTrue s (forbid u a) ↔ wireValue s u≠a := by
  cases u with
  | none =>
    have ha : a=0 := by simpa using h
    simp [clauseTrue,forbid,wireValue,ha]
  | some u =>
    have he : ∀ x y : F₂, x=y+1 ↔ x≠y := by decide
    simp [clauseTrue,forbid,wireValue,he]

private theorem both_values (a : F₂) : a∈([0,1] : List F₂) := by revert a; decide

private theorem clause_append {V : Type*} (s : SatAssignment V) (a b : BitClause V) :
    clauseTrue s (a++b) ↔ clauseTrue s a ∨ clauseTrue s b := by
  simp only [clauseTrue,List.mem_append]
  aesop

theorem gateClauses_spec {V : Type*} (s : SatAssignment V) (u v : Option V) (out : V)
    (f : F₂ → F₂ → F₂) :
    cnfTrue s (gateClauses u v out f) ↔ s out=f (wireValue s u) (wireValue s v) := by
  have legal (w : Option V) : w.isSome=true ∨ wireValue s w=0 := by cases w <;> simp [wireValue]
  constructor
  · intro h
    let a := wireValue s u
    let b := wireValue s v
    have hu := legal u
    have hv := legal v
    let c := forbid u a++forbid v b++[(out,f a b)]
    have hc : c∈gateClauses u v out f := by
      refine List.mem_flatMap.mpr ⟨a,both_values _,List.mem_flatMap.mpr ⟨b,both_values _,?_⟩⟩
      have hh : (u.isSome || decide (a=0)) && (v.isSome || decide (b=0))=true := by
        simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]; exact ⟨hu,hv⟩
      simp [hh,c]
    simpa [c,clause_append,forbid_true s u a hu,forbid_true s v b hv,clauseTrue,a,b] using h c hc
  · intro hs c hc
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hc
    obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp ha
    split at hz
    case isFalse => simp at hz
    rename_i h
    rw [List.mem_singleton] at hz
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    subst c
    rw [clause_append,clause_append,forbid_true s u a h.1,forbid_true s v z h.2]
    by_cases ha : wireValue s u=a <;> by_cases hb : wireValue s v=z <;> simp_all [clauseTrue]

def wireStore {N i j G : ℕ} (a : Fin j) (t : Fin (G+1)) : List (FiberWire N i j G) :=
  (List.ofFn (fun k : Fin t.val => FiberWire.gate a (k.castLE (by have := t.isLt; omega)))).reverse ++
    List.ofFn (fun k : Fin N => FiberWire.seed a k)

def emitGate {N i j G : ℕ} (a : Fin j) (t : Fin G) (g : BinaryGate) :
    List (BitClause (FiberWire N i j G)) :=
  let R := wireStore (i := i) a t.castSucc
  match g with
  | .one => [[(.gate a t,1)]]
  | .sum x y => gateClauses R[x]? R[y]? (.gate a t) (·+·)
  | .product x y => gateClauses R[x]? R[y]? (.gate a t) (·*·)

theorem store_wire_read {V : Type*} (s : SatAssignment V) (l : List V) (i : ℕ) :
    wireValue s l[i]?=(readWire (l.map s) i).1 := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => exact ih i

theorem emitGate_spec {N i j G : ℕ} (s : SatAssignment (FiberWire N i j G))
    (a : Fin j) (t : Fin G) (g : BinaryGate) :
    cnfTrue s (emitGate a t g) ↔
      s (.gate a t)=(gateStep ((wireStore a t.castSucc).map s) g).1 := by
  cases g <;> simp [emitGate,gateStep,gateClauses_spec,store_wire_read,cnfTrue,clauseTrue]

def parityClauses {N i j G : ℕ} (a : Fin j) (u : Fin i) (A : AffineSeed N i) :
    List (BitClause (FiberWire N i j G)) :=
  [[(.parity a u 0,A.2 u)],[(.parity a u (Fin.last N),0)]] ++
    (List.finRange N).flatMap fun k => gateClauses (.some (.parity a u k.castSucc))
      (.some (.seed a k)) (.parity a u k.succ) (fun p b => p+A.1 u k*b)

theorem parityClauses_spec {N i j G : ℕ} (s : SatAssignment (FiberWire N i j G))
    (a : Fin j) (u : Fin i) (A : AffineSeed N i) :
    cnfTrue s (parityClauses a u A) ↔
      s (.parity a u 0)=A.2 u ∧ s (.parity a u (Fin.last N))=0 ∧ ∀ k : Fin N,
        s (.parity a u k.succ)=s (.parity a u k.castSucc)+A.1 u k*s (.seed a k) := by
  have H (c : BitClause (FiberWire N i j G)) : cnfTrue s [c] ↔ clauseTrue s c := by simp [cnfTrue]
  have ha (x y : List (BitClause (FiberWire N i j G))) :
      cnfTrue s (x++y) ↔ cnfTrue s x ∧ cnfTrue s y := by simp [cnfTrue]
  rw [parityClauses,ha]
  have hf (f : Fin N → List (BitClause (FiberWire N i j G))) :
      cnfTrue s ((List.finRange N).flatMap f) ↔ ∀ k, cnfTrue s (f k) := by simp [cnfTrue]
  rw [hf]
  simp [gateClauses_spec,wireValue,cnfTrue,clauseTrue,and_assoc]

def unequalClauses {N i j G : ℕ} (a b : Fin j) : List (BitClause (FiberWire N i j G)) :=
  (List.ofFn fun k : Fin N => (FiberWire.difference a b k,1)) ::
    (List.finRange N).flatMap fun k => gateClauses (.some (.seed a k)) (.some (.seed b k))
      (.difference a b k) (·+·)

theorem unequalClauses_spec {N i j G : ℕ} (s : SatAssignment (FiberWire N i j G))
    (a b : Fin j) : cnfTrue s (unequalClauses a b) ↔
      (∃ k, s (.difference a b k)=1) ∧
      ∀ k, s (.difference a b k)=s (.seed a k)+s (.seed b k) := by
  have flat (f : Fin N → List (BitClause (FiberWire N i j G))) :
      cnfTrue s ((List.finRange N).flatMap f) ↔ ∀ k, cnfTrue s (f k) := by simp [cnfTrue]
  have cons (c : BitClause (FiberWire N i j G)) l : cnfTrue s (c::l) ↔ clauseTrue s c ∧ cnfTrue s l := by
    simp [cnfTrue]
  rw [unequalClauses,cons,flat]
  simp [clauseTrue,List.mem_ofFn,gateClauses_spec,wireValue]

def wireEquals {V : Type*} (w : Option V) (b : F₂) : List (BitClause V) :=
  match w with
  | some v => [[(v,b)]]
  | none => if b=0 then [] else [[]]

theorem wireEquals_spec {V : Type*} (s : SatAssignment V) (w : Option V) (b : F₂) :
    cnfTrue s (wireEquals w b) ↔ wireValue s w=b := by
  cases w <;> by_cases h : b=0 <;> simp [cnfTrue,clauseTrue,wireEquals,wireValue,h,eq_comm]

def FiberQuery.formula (q : FiberQuery) :
    List (BitClause (FiberWire q.N q.i q.j q.sampler.gates.length)) :=
  (List.finRange q.j).flatMap fun a =>
    ((List.finRange q.sampler.gates.length).flatMap fun t => emitGate a t (q.sampler.gates.get t)) ++
    ((List.finRange q.m).flatMap fun k =>
      wireEquals (wireStore (i := q.i) a (Fin.last q.sampler.gates.length))[q.sampler.output k]? (q.label k)) ++
    ((List.finRange q.i).flatMap fun u => parityClauses a u q.hash) ++
    ((List.finRange q.j).flatMap fun b => if a=b then [] else unequalClauses a b)

end SmoothEntropyRelease
