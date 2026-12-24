import QuantumPath.PerturbedCosts

namespace QuantumPath.BinaryController

def digit : Bool → ℕ
  | false => 0
  | true => 1

def value : List Bool → ℕ
  | [] => 0
  | b::bs => digit b+2*value bs

def fullSubtract (a b carry : Bool) : Bool × Bool :=
  (xor (xor a b) carry, (!a && b) || (!(xor a b) && carry))

theorem fullSubtract_correct (a b c : Bool) :
    (digit a : ℤ)-digit b-digit c =
      (digit (fullSubtract a b c).1 : ℤ)-2*digit (fullSubtract a b c).2 := by
  cases a <;> cases b <;> cases c <;> norm_num [fullSubtract,digit,xor]

def subtract : List Bool → List Bool → Bool → List Bool × Bool
  | a::as,b::bs,c =>
    let lo := fullSubtract a b c
    let hi := subtract as bs lo.2
    (lo.1::hi.1,hi.2)
  | _,_,c => ([],c)

theorem value_lt (xs : List Bool) : value xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    change digit x+2*value xs < 2^(xs.length+1)
    rw [pow_succ]
    cases x <;> simp only [digit] <;> omega

theorem subtract_length {xs ys : List Bool} (h : xs.length=ys.length) (carry : Bool) :
    (subtract xs ys carry).1.length=xs.length := by
  induction xs generalizing ys carry with
  | nil => simp [subtract]
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have tail : xs.length=ys.length := by simpa using h
      simp [subtract,ih tail]

theorem subtract_correct {xs ys : List Bool} (len : xs.length=ys.length) (c : Bool) :
    (value xs : ℤ)-value ys-digit c =
      (value (subtract xs ys c).1 : ℤ) - 2^xs.length*digit (subtract xs ys c).2 := by
  induction xs generalizing ys c with
  | nil =>
    cases ys with
    | nil => simp [subtract,value]
    | cons b ys => simp at len
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      have lengths : xs.length=ys.length := by simpa using len
      let lo := fullSubtract a b c
      let hi := subtract xs ys lo.2
      have h := ih lengths lo.2
      have l := fullSubtract_correct a b c
      change (value xs : ℤ)-value ys-digit lo.2 =
          (value hi.1 : ℤ)-2^xs.length*digit hi.2 at h
      change (digit a : ℤ)-digit b-digit c=(digit lo.1 : ℤ)-2*digit lo.2 at l
      simp only [subtract,value,List.length_cons,pow_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      change (digit a : ℤ)+2*value xs-((digit b : ℤ)+2*value ys)-digit c =
        (digit lo.1 : ℤ)+2*value hi.1-2^xs.length*2*digit hi.2
      rw [show (digit a : ℤ)+2*value xs-((digit b : ℤ)+2*value ys)-digit c =
        ((digit a : ℤ)-digit b-digit c)+2*((value xs : ℤ)-value ys-digit lo.2)+2*digit lo.2 by ring,
        h,l]
      ring

theorem borrow_iff_lt {xs ys : List Bool} (len : xs.length=ys.length) :
    (subtract xs ys false).2=true ↔ value xs<value ys := by
  have h := subtract_correct len false
  have bound := value_lt (subtract xs ys false).1
  rw [subtract_length len false] at bound
  have cast : (value (subtract xs ys false).1 : ℤ) < 2^xs.length := by exact_mod_cast bound
  cases e : (subtract xs ys false).2 with
  | false =>
    simp only [e,digit,Nat.cast_zero,mul_zero,sub_zero] at h
    have nonneg : 0 ≤ (value (subtract xs ys false).1 : ℤ) := by positivity
    constructor <;> intro a
    · contradiction
    · omega
  | true =>
    simp only [e,digit,Nat.cast_zero,Nat.cast_one,mul_one,sub_zero] at h
    constructor
    · intro _
      omega
    · intro _
      rfl

theorem subtract_value_of_le {xs ys : List Bool} (len : xs.length=ys.length)
    (h : value ys≤value xs) :
    value (subtract xs ys false).1=value xs-value ys := by
  have no : (subtract xs ys false).2=false :=
    Bool.eq_false_of_not_eq_true (fun hh => (not_lt_of_ge h) ((borrow_iff_lt len).mp hh))
  have eq := subtract_correct len false
  simp only [no,digit,Nat.cast_zero,mul_zero,sub_zero] at eq
  omega

def distanceWord (xs ys : List Bool) : List Bool :=
  let forward := subtract xs ys false
  if forward.2 then (subtract ys xs false).1 else forward.1

theorem distanceWord_correct {xs ys : List Bool} (len : xs.length=ys.length) :
    value (distanceWord xs ys)=((value xs : ℤ)-value ys).natAbs := by
  unfold distanceWord
  split
  · rename_i h
    have lt := (borrow_iff_lt len).mp h
    rw [subtract_value_of_le len.symm lt.le]
    omega
  · rename_i h
    have le : value ys≤value xs := le_of_not_gt (fun lt => h ((borrow_iff_lt len).mpr lt))
    rw [subtract_value_of_le len le]
    omega

def zeroExtend (n : ℕ) (v : List Bool) : List Bool := List.replicate n false++v

theorem zeroExtend_value (n : ℕ) (v : List Bool) : value (zeroExtend n v)=2^n*value v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [zeroExtend,List.replicate_succ,List.cons_append,value,digit,Nat.zero_add,pow_succ]
    rw [show value (List.replicate n false++v)=2^n*value v from ih]
    ac_rfl

/-- The long wait is an exact four-bit left shift of the distance,
and the short wait is one tick. -/
theorem tick_charge_word {N : ℕ} (target from : Site N) (xs ys : List Bool)
    (len : xs.length=ys.length) (x : value xs=from.val) (y : value ys=target.val)
    (ne : from≠target) :
    tickCharge target from =
      if value (distanceWord xs ys)≤15 then 1 else value (zeroExtend 4 (distanceWord xs ys)) := by
  rw [distanceWord_correct len,x,y,zeroExtend_value]
  simp [tickCharge,ne]

theorem bits_budget {N L h H : ℕ} (Nlt : N<2^L) (hlt : h+1<2^H) :
    (h+1)*(2^31+16)*N < 2^(L+H+32) ∧
      2^26*(h+1+(L+1)/2)<2^(L+H+27) := by
  have hH : h+1≤2^H := hlt.le
  have c : (2 : ℕ)^31+16<2^32 := by decide
  have p : 0 < (2 : ℕ)^L * 2^H := by positivity
  constructor
  · calc
      _ = (N*(h+1))*(2^31+16) := by ac_rfl
      _ ≤ (2^L*2^H)*(2^31+16) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul Nlt.le hH)
      _ < (2^L*2^H)*2^32 := Nat.mul_lt_mul_of_pos_left c p
      _ = _ := by rw [pow_add,pow_add]
  · have a : L+1≤2^L := by
      induction L with
      | zero => decide
      | succ L ih => rw [pow_succ]; omega
    have v : (L+1)/2≤2^L := by omega
    have u : h+1+(L+1)/2 < 2^H+2^L := by omega
    have each₁ : (2 : ℕ)^H≤2^H*2^L := by
      simpa only [mul_one] using Nat.mul_le_mul_left (2^H) (show 1≤2^L by positivity)
    have each₂ : (2 : ℕ)^L≤2^H*2^L := by
      simpa only [one_mul] using Nat.mul_le_mul_right (2^L) (show 1≤2^H by positivity)
    calc
      _ < 2^26*(2^H+2^L) := Nat.mul_lt_mul_of_pos_left u (by decide)
      _ ≤ 2^26*(2^H*2^L*2) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [pow_add,pow_add,pow_succ 2 26]; ac_rfl

end QuantumPath.BinaryController
