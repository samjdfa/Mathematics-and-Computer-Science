import SmoothEntropyRelease.SeparatedFiniteDecision

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

/-- Addresses count back from the front of a sequential bit store. -/
inductive BinaryGate where
  | one
  | sum (a b : ℕ)
  | product (a b : ℕ)

def readWire : List F₂ → ℕ → F₂ × ℕ
  | [], _ => (0,1)
  | b::_, 0 => (b,1)
  | _::l, n+1 =>
    let r := readWire l n
    (r.1,r.2+1)

theorem readWire_cost (s : List F₂) (a : ℕ) : (readWire s a).2 ≤ s.length+1 := by
  induction s generalizing a with
  | nil => simp [readWire]
  | cons b s ih =>
    cases a with
    | zero => simp [readWire]
    | succ a => simpa [readWire] using Nat.succ_le_succ (ih a)

def gateStep (s : List F₂) : BinaryGate → F₂ × ℕ
  | .one => (1,1)
  | .sum i j =>
    let a := readWire s i
    let b := readWire s j
    (a.1+b.1,a.2+b.2+1)
  | .product i j =>
    let a := readWire s i
    let b := readWire s j
    (a.1*b.1,a.2+b.2+1)

theorem gateStep_cost (s : List F₂) (g : BinaryGate) : (gateStep s g).2 ≤ 2*s.length+3 := by
  cases g with
  | one => simp [gateStep]
  | sum a b | product a b =>
    have h := readWire_cost s a
    have h' := readWire_cost s b
    simp only [gateStep]
    omega

def executeGates : List BinaryGate → List F₂ → List F₂ × ℕ
  | [], s => (s,0)
  | g::gs, s =>
    let r := gateStep s g
    let t := executeGates gs (r.1::s)
    (t.1,r.2+1+t.2)

theorem executeGates_size_cost (gs : List BinaryGate) (s : List F₂) :
    (executeGates gs s).1.length=s.length+gs.length ∧
      (executeGates gs s).2 ≤ gs.length*(2*(s.length+gs.length)+4) := by
  induction gs generalizing s with
  | nil => simp [executeGates]
  | cons g gs ih =>
    obtain ⟨hlen,hc⟩ := ih ((gateStep s g).1::s)
    have hg := gateStep_cost s g
    simp only [executeGates,List.length_cons] at *
    constructor
    · omega
    · rw [Nat.succ_mul]
      rw [show s.length+1+gs.length=s.length+(gs.length+1) by omega] at hc
      omega

structure GateSampler (N m : ℕ) where
  gates : List BinaryGate
  output : Fin m → ℕ

def GateSampler.result {N m : ℕ} (C : GateSampler N m) (s : BitStrings N) : BitStrings m :=
  let store := (executeGates C.gates (List.ofFn s)).1
  fun j => (readWire store (C.output j)).1

/-- Evaluate every predicate in order. The counter includes each Boolean
combination and each cost reported by the predicate it actually calls. -/
def allTests : (n : ℕ) → (Fin n → Bool × ℕ) → Bool × ℕ
  | 0, _ => (true,0)
  | n+1, f =>
    let a := f 0
    let b := allTests n (fun i => f i.succ)
    (a.1 && b.1,a.2+b.2+1)

theorem allTests_true (n : ℕ) (f : Fin n → Bool × ℕ) :
    (allTests n f).1=true ↔ ∀ i, (f i).1=true := by
  induction n with
  | zero => simp [allTests]
  | succ n ih => simp [allTests,ih,Fin.forall_fin_succ]

theorem allTests_cost (n b : ℕ) (f : Fin n → Bool × ℕ) (hb : ∀ i, (f i).2 ≤ b) :
    (allTests n f).2 ≤ n*(b+1) := by
  induction n with
  | zero => simp [allTests]
  | succ n ih =>
    have h := ih (fun i => f i.succ) (fun i => hb i.succ)
    have h' := hb 0
    simp only [allTests,Nat.succ_mul]
    omega

def GateSampler.matches {N m : ℕ} (C : GateSampler N m) (s : BitStrings N) (x : BitStrings m) :
    Bool × ℕ :=
  let r := executeGates C.gates (List.ofFn s)
  let v := allTests m fun j =>
    let bit := readWire r.1 (C.output j)
    (decide (bit.1=x j),bit.2+1)
  (v.1,N+r.2+v.2)

def GateSampler.matchBudget {N m : ℕ} (C : GateSampler N m) :=
  N+C.gates.length*(2*(N+C.gates.length)+4)+m*(N+C.gates.length+3)

theorem GateSampler.matches_spec {N m : ℕ} (C : GateSampler N m) (s : BitStrings N) (x : BitStrings m) :
    ((C.matches s x).1=true ↔ C.result s=x) ∧ (C.matches s x).2 ≤ C.matchBudget := by
  let r := executeGates C.gates (List.ofFn s)
  let test (j : Fin m) := (decide ((readWire r.1 (C.output j)).1=x j),(readWire r.1 (C.output j)).2+1)
  have hr := executeGates_size_cost C.gates (List.ofFn s)
  change r.1.length=_ ∧ r.2≤_ at hr
  simp only [List.length_ofFn] at hr
  constructor
  · change (allTests m test).1=true ↔ _
    rw [allTests_true,funext_iff]
    simp [test,result,r]
  · have ht := allTests_cost m (N+C.gates.length+2) test (fun j => by
      have h := readWire_cost r.1 (C.output j)
      dsimp [test]
      omega)
    change N+r.2+(allTests m test).2 ≤ _
    unfold matchBudget
    omega

def affineDot : (n : ℕ) → (Fin n → F₂) → BitStrings n → F₂
  | 0, _, _ => 0
  | n+1, a, s => a 0*s 0+affineDot n (fun i => a i.succ) (fun i => s i.succ)

theorem affineDot_eq (n : ℕ) (a : Fin n → F₂) (s : BitStrings n) :
    affineDot n a s = ∑ j, a j*s j := by
  induction n with
  | zero => simp [affineDot]
  | succ n ih => rw [affineDot,Fin.sum_univ_succ,ih]

def hashZeroTest {N i : ℕ} (A : AffineSeed N i) (s : BitStrings N) :=
  allTests i fun j =>
    (decide (affineDot N (A.1 j) s + A.2 j = 0),2*N+2)

theorem hashZeroTest_spec {N i : ℕ} (A : AffineSeed N i) (s : BitStrings N) :
    ((hashZeroTest A s).1=true ↔ affineHash A s=0) ∧
      (hashZeroTest A s).2 ≤ i*(2*N+3) := by
  constructor
  · rw [hashZeroTest,allTests_true,funext_iff]
    simp [affineHash,affineDot_eq]
  · exact allTests_cost i (2*N+2) _ (fun _ => le_rfl)

def sameSeed {N : ℕ} (s t : BitStrings N) :=
  allTests N fun j => (decide (s j=t j),1)

theorem sameSeed_spec {N : ℕ} (s t : BitStrings N) :
    ((sameSeed s t).1=true ↔ s=t) ∧ (sameSeed s t).2 ≤ 2*N := by
  constructor
  · rw [sameSeed,allTests_true,funext_iff]
    simp
  · simpa [Nat.mul_comm] using allTests_cost N 1
      (fun j => (decide (s j=t j),1)) (fun _ => le_rfl)

def checkTuple {N m i j : ℕ} (C : GateSampler N m) (x : BitStrings m) (A : AffineSeed N i)
    (w : Fin j → BitStrings N) : Bool × ℕ :=
  allTests j fun a =>
    let f := C.matches (w a) x
    let h := hashZeroTest A (w a)
    let p := allTests j fun b =>
      if a=b then (true,1) else
        let v := sameSeed (w a) (w b)
        (!v.1,v.2+2)
    (f.1 && h.1 && p.1,f.2+h.2+p.2+2)

theorem checkTuple_spec {N m i j : ℕ} (C : GateSampler N m) (x : BitStrings m) (A : AffineSeed N i)
    (w : Fin j → BitStrings N) :
    (checkTuple C x A w).1=true ↔ Function.Injective w ∧
      ∀ a, C.result (w a)=x ∧ affineHash A (w a)=0 := by
  have hp (a b : Fin j) :
      (if a=b then true else !(sameSeed (w a) (w b)).1)=true ↔ (w a=w b → a=b) := by
    by_cases h : a=b
    · simp [h]
    · have ha := (sameSeed_spec (w a) (w b)).1
      cases hv : (sameSeed (w a) (w b)).1 <;> simp_all
  unfold checkTuple
  simp only [allTests_true,Bool.and_eq_true,Prod.fst_ite,(C.matches_spec _ _).1,
    (hashZeroTest_spec _ _).1,hp]
  unfold Function.Injective
  aesop

theorem checkTuple_cost {N m i j : ℕ} (C : GateSampler N m) (x : BitStrings m)
    (A : AffineSeed N i) (w : Fin j → BitStrings N) :
    (checkTuple C x A w).2 ≤ j*(C.matchBudget+i*(2*N+3)+j*(2*N+3)+3) := by
  apply allTests_cost j (C.matchBudget+i*(2*N+3)+j*(2*N+3)+2)
  intro a
  have h₁ := (C.matches_spec (w a) x).2
  have h₂ := (hashZeroTest_spec A (w a)).2
  have hp := allTests_cost j (2*N+2) (fun b : Fin j =>
    if a=b then (true,1) else (!(sameSeed (w a) (w b)).1,(sameSeed (w a) (w b)).2+2)) (by
      intro b
      split
      · simp
      · have := (sameSeed_spec (w a) (w b)).2
        simp only
        omega)
  dsimp only
  omega

theorem fiber_threshold_machine_iff {N m i : ℕ} (C : GateSampler N m) (x : BitStrings m)
    (A : AffineSeed N i) (j : ℕ) :
    j ≤ hashFiberCount (labeledFiber C.result x) A ↔
      ∃ w : Fin j → BitStrings N, (checkTuple C x A w).1=true := by
  classical
  rw [hashFiberCount,distinct_witness_count_iff]
  apply exists_congr
  intro w
  rw [checkTuple_spec]
  simp [labeledFiber]

end SmoothEntropyRelease
