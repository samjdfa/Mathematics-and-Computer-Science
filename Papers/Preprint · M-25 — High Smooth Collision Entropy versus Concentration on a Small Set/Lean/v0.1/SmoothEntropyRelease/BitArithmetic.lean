import SmoothEntropyRelease.FamilyCutoff

namespace SmoothEntropyRelease.BinaryArithmetic

abbrev Word := List Bool

def digit (b : Bool) : ℕ := if b then 1 else 0

def value : Word → ℕ
  | [] => 0
  | b::s => digit b+2*value s

def carryBit (a b c : Bool) := (a && b) || (a && c) || (b && c)

theorem fullAdder_identity (a b c : Bool) :
    digit (xor (xor a b) c)+2*digit (carryBit a b c)=digit a+digit b+digit c := by
  cases a <;> cases b <;> cases c <;> decide

/-- Ripple all digits, including a possible final carry. Zero padding is
permitted, so the lengths of intermediate addition words are predictable. -/
def addWith : Word → Word → Bool → Word
  | [], [], c => [c]
  | [], b::v, c => xor b c :: addWith [] v (b && c)
  | a::u, [], c => xor a c :: addWith u [] (a && c)
  | a::u,b::v,c => xor (xor a b) c :: addWith u v (carryBit a b c)
termination_by u v _ => u.length+v.length

theorem addWith_spec (u v : Word) (c : Bool) :
    value (addWith u v c)=value u+value v+digit c ∧
      (addWith u v c).length=max u.length v.length+1 := by
  induction u generalizing v c with
  | nil =>
    induction v generalizing c with
    | nil => simp [addWith,value]
    | cons b v ih =>
      obtain ⟨hv,hl⟩ := ih (b && c)
      constructor
      · simp only [addWith,value,hv]; cases b <;> cases c <;> simp [digit] <;> omega
      · simp [addWith,hl]
  | cons a u ih =>
    cases v with
    | nil =>
      obtain ⟨hv,hl⟩ := ih [] (a && c)
      constructor
      · simp only [addWith,value,hv]; cases a <;> cases c <;> simp [digit,value] <;> omega
      · simp [addWith,hl]
    | cons b v =>
      obtain ⟨hv,hl⟩ := ih v (carryBit a b c)
      have ha := fullAdder_identity a b c
      constructor
      · simp only [addWith,value,hv]; omega
      · simp only [addWith,List.length_cons,hl]; omega

def plus (u v : Word) := addWith u v false

@[simp] theorem plus_value (u v : Word) : value (plus u v)=value u+value v := by
  simpa [plus,digit] using (addWith_spec u v false).1

@[simp] theorem plus_width (u v : Word) : (plus u v).length=max u.length v.length+1 :=
  (addWith_spec u v false).2

/-- Each stage shifts the partial product and adds at most one multiplicand. -/
def times (u : Word) : Word → Word
  | [] => []
  | b::v =>
    let w := false::times u v
    if b then plus u w else w

@[simp] theorem times_value (u v : Word) : value (times u v)=value u*value v := by
  induction v with
  | nil => simp [times,value]
  | cons b v ih => cases b <;> simp [times,value,digit,ih,Nat.mul_add] <;> ring

theorem times_width (u v : Word) : (times u v).length≤u.length+2*v.length := by
  induction v with
  | nil => simp [times]
  | cons b v ih => cases b <;> simp [times] <;> omega

def timesVisits (u : Word) : Word → ℕ
  | [] => 1
  | b::v => 2+timesVisits u v+
    (if b then max u.length ((times u v).length+1)+1 else 0)

theorem timesVisits_bound (u v : Word) :
    timesVisits u v ≤ 1+v.length*(u.length+2*v.length+4) := by
  induction v with
  | nil => simp [timesVisits]
  | cons b v ih =>
    have hw := times_width u v
    have inc : v.length*(u.length+2*v.length+4) ≤
        v.length*(u.length+2*(v.length+1)+4) := Nat.mul_le_mul_left _ (by omega)
    cases b <;> simp only [timesVisits,Bool.false_eq_true,if_false,if_true,List.length_cons,Nat.succ_mul]
      <;> omega

/-- Unsigned comparison threads the current decision from low to high.
A differing higher digit overwrites the decision on the lower digits. -/
def atMostFrom : Word → Word → Bool → Bool
  | [],[],c => c
  | [],b::v,c => atMostFrom [] v (b || c)
  | a::u,[],c => atMostFrom u [] (!a && c)
  | a::u,b::v,c => atMostFrom u v (if a=b then c else b)
termination_by u v _ => u.length+v.length

theorem atMostFrom_spec (u v : Word) (c : Bool) :
    atMostFrom u v c=true ↔ value u<value v ∨ (value u=value v ∧ c=true) := by
  induction u generalizing v c with
  | nil =>
    induction v generalizing c with
    | nil => simp [atMostFrom,value]
    | cons b v ih =>
      rw [atMostFrom,ih]; cases b <;> simp [value,digit] <;> omega
  | cons a u ih =>
    cases v with
    | nil => rw [atMostFrom,ih]; cases a <;> simp [value,digit] <;> omega
    | cons b v => rw [atMostFrom,ih]; cases a <;> cases b <;> simp [value,digit] <;> omega

def atMost (u v : Word) := atMostFrom u v true

@[simp] theorem atMost_spec (u v : Word) : atMost u v=true ↔ value u≤value v := by
  simp only [atMost,atMostFrom_spec,and_true]
  omega

def borrowBit (a b c : Bool) := carryBit (!a) b c

/-- Subtract with a propagated borrow; a final borrow means underflow. -/
def subWith : Word → Word → Bool → Word × Bool
  | [],[],c => ([],c)
  | [],b::v,c =>
    let r := subWith [] v (b || c)
    (xor b c :: r.1,r.2)
  | a::u,[],c =>
    let r := subWith u [] (!a && c)
    (xor a c :: r.1,r.2)
  | a::u,b::v,c =>
    let r := subWith u v (borrowBit a b c)
    (xor (xor a b) c :: r.1,r.2)
termination_by u v _ => u.length+v.length

theorem subWith_spec (u v : Word) (c : Bool) :
    let r := subWith u v c
    r.1.length=max u.length v.length ∧
      value r.1+value v+digit c=value u+2^r.1.length*digit r.2 := by
  induction u generalizing v c with
  | nil =>
    induction v generalizing c with
    | nil => simp [subWith,value]
    | cons b v ih =>
      obtain ⟨hl,he⟩ := ih (b || c)
      simp only [subWith,List.length_cons,List.length_nil,Nat.zero_max,value,pow_succ] at *
      refine ⟨by omega,?_⟩
      cases b <;> cases c <;> simp [digit] at * <;> nlinarith
  | cons a u ih =>
    cases v with
    | nil =>
      obtain ⟨hl,he⟩ := ih [] (!a && c)
      simp only [subWith,List.length_cons,List.length_nil,Nat.max_zero,value,pow_succ] at *
      refine ⟨by omega,?_⟩
      cases a <;> cases c <;> simp [digit] at * <;> nlinarith
    | cons b v =>
      obtain ⟨hl,he⟩ := ih v (borrowBit a b c)
      simp only [subWith,List.length_cons,value,pow_succ] at *
      refine ⟨by omega,?_⟩
      cases a <;> cases b <;> cases c <;> simp [digit,borrowBit,carryBit] at * <;>
        nlinarith

theorem value_lt (u : Word) : value u<2^u.length := by
  induction u with
  | nil => decide
  | cons a u ih => cases a <;> simp [value,digit,pow_succ] <;> omega

def minus (u v : Word) :=
  let r := subWith u v false
  if r.2 then [] else r.1

@[simp] theorem minus_value (u v : Word) : value (minus u v)=value u-value v := by
  obtain ⟨_,he⟩ := subWith_spec u v false
  have h := value_lt (subWith u v false).1
  unfold minus
  cases hb : (subWith u v false).2 <;> simp [hb,digit,value] at * <;> omega

def powerOfTwo : ℕ → Word
  | 0 => [true]
  | n+1 => false :: powerOfTwo n

@[simp] theorem powerOfTwo_value (n : ℕ) : value (powerOfTwo n)=2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [powerOfTwo,value,digit,ih,pow_succ,Nat.mul_comm]

@[simp] theorem powerOfTwo_width (n : ℕ) : (powerOfTwo n).length=n+1 := by
  induction n <;> simp_all [powerOfTwo]

end SmoothEntropyRelease.BinaryArithmetic
