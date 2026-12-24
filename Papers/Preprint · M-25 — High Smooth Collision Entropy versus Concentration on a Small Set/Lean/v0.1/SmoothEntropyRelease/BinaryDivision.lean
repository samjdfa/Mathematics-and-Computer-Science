import SmoothEntropyRelease.BinaryCutoffSearch
import SmoothEntropyRelease.ThresholdOverlap

namespace SmoothEntropyRelease.BinaryArithmetic

structure DivisionResult where
  quotient : Word
  remainder : Word
  visits : ℕ

/-- On returning from the more significant bits, bring down one bit.
The subtraction's final borrow determines the quotient digit. -/
def divide (d : Word) : Word → DivisionResult
  | [] => ⟨[],[],0⟩
  | bit::rest =>
    let z := divide d rest
    let candidate := bit::z.remainder
    let diff := subWith candidate d false
    ⟨!diff.2::z.quotient,if diff.2 then candidate else diff.1,
      z.visits+max candidate.length d.length+3⟩

theorem divide_spec (d u : Word) (hd : 0<value d) :
    let z := divide d u
    value u=value z.quotient*value d+value z.remainder ∧ value z.remainder<value d := by
  induction u with
  | nil => simp [divide,value,hd]
  | cons bit rest ih =>
    let z := divide d rest
    let b := bit::z.remainder
    let diff := subWith b d false
    have hu : value rest=value z.quotient*value d+value z.remainder := ih.1
    have hr : value z.remainder<value d := ih.2
    have hw := subWith_spec b d false
    change diff.1.length=max b.length d.length ∧
      value diff.1+value d+digit false=value b+2^diff.1.length*digit diff.2 at hw
    have hlim := value_lt diff.1
    have hdgt : digit bit≤1 := by cases bit <;> decide
    have hb : value b=digit bit+2*value z.remainder := rfl
    change value (bit::rest)=value ((!diff.2)::z.quotient)*value d+
      value (if diff.2 then b else diff.1) ∧ value (if diff.2 then b else diff.1)<value d
    cases hf : diff.2 with
    | false =>
      have he : value diff.1+value d=value b := by simpa [hf,digit] using hw.2
      simp only [Bool.not_false,if_false,value,show digit true=1 from rfl]
      constructor <;> nlinarith only [hu,hr,he,hb,hdgt]
    | true =>
      have he : value diff.1+value d=value b+2^diff.1.length := by simpa [hf,digit] using hw.2
      have hsmall : value b<value d := by omega
      simp only [Bool.not_true,if_true,value,show digit false=0 from rfl,zero_add]
      constructor
      · nlinarith only [hb,hu]
      · exact hsmall

theorem divide_quot_rem (d u : Word) (hd : 0<value d) :
    value (divide d u).quotient=value u/value d ∧ value (divide d u).remainder=value u%value d := by
  obtain ⟨he,hr⟩ := divide_spec d u hd
  let q := value (divide d u).quotient
  let r := value (divide d u).remainder
  change value u=q*value d+r at he
  rw [he,Nat.add_comm (q*value d) r,Nat.add_mul_div_right _ _ hd,Nat.div_eq_of_lt hr]
  simp [q,r,Nat.add_mod,Nat.mod_eq_of_lt hr]

theorem divide_widths (d u : Word) :
    (divide d u).quotient.length=u.length ∧ (divide d u).remainder.length≤d.length+u.length := by
  induction u with
  | nil => simp [divide]
  | cons bit rest ih =>
    let b := bit::(divide d rest).remainder
    have hh := (subWith_spec b d false).1
    change _ ∧ (if (subWith b d false).2 then b else (subWith b d false).1).length≤_
    constructor
    · simp [divide,ih.1]
    · dsimp [b] at *
      split <;> simp only [List.length_cons] at * <;> omega

theorem divide_visits (d u : Word) :
    (divide d u).visits≤u.length*(d.length+u.length+3) := by
  induction u with
  | nil => simp [divide]
  | cons bit rest ih =>
    have hr := (divide_widths d rest).2
    have hmax : max ((divide d rest).remainder.length+1) d.length≤d.length+(rest.length+1) := by omega
    have h := Nat.mul_le_mul_left rest.length (show d.length+rest.length+3≤d.length+(rest.length+1)+3 by omega)
    simp only [divide,List.length_cons,Nat.succ_mul]
    omega

def ceilQuotient (u d : Word) : Word :=
  let z := divide d u
  if atMost z.remainder [] then z.quotient else plus z.quotient [true]

theorem ceilQuotient_spec (u d : Word) (hd : 0<value d) :
    value (ceilQuotient u d)=⌈(value u:ℝ)/(value d:ℝ)⌉₊ := by
  let z := divide d u
  let q := value z.quotient
  let r := value z.remainder
  have he : value u=q*value d+r := (divide_spec d u hd).1
  have hr : r<value d := (divide_spec d u hd).2
  have hD : (0:ℝ)<value d := by exact_mod_cast hd
  have he' : (value u:ℝ)=(q:ℝ)*value d+r := by exact_mod_cast he
  have h₀ : 0≤(value u:ℝ)/(value d:ℝ) := by positivity
  have lo := Nat.le_ceil ((value u:ℝ)/(value d:ℝ))
  have hi := Nat.ceil_lt_add_one h₀
  have test : atMost z.remainder []=true ↔ r=0 := by simp [r,atMost_spec,value]
  by_cases hz : r=0
  · have hc : (value u:ℝ)/(value d:ℝ)=(q:ℝ) := (div_eq_iff hD.ne').mpr (by simpa [hz] using he')
    change value (if atMost z.remainder [] then z.quotient else _) = _
    rw [if_pos (test.mpr hz),hc,Nat.ceil_natCast]
  · have hr₁ : (0:ℝ)<r := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hr₂ : (r:ℝ)<value d := by exact_mod_cast hr
    have qlo : (q:ℝ)<(value u:ℝ)/(value d:ℝ) := (lt_div_iff₀ hD).mpr (by linarith)
    have qhi : (value u:ℝ)/(value d:ℝ)≤(q:ℝ)+1 :=
      (div_le_iff₀ hD).mpr (by nlinarith only [hr₂,he'])
    have a : q<⌈(value u:ℝ)/(value d:ℝ)⌉₊ := by exact_mod_cast qlo.trans_le lo
    have b : ⌈(value u:ℝ)/(value d:ℝ)⌉₊<q+2 := by
      exact_mod_cast (show (⌈(value u:ℝ)/(value d:ℝ)⌉₊:ℝ)<(q:ℝ)+2 by linarith)
    change value (if atMost z.remainder [] then z.quotient else plus z.quotient [true]) = _
    rw [if_neg (fun h => hz (test.mp h)),plus_value]
    change q+1=_
    omega

def marginThreshold (N : ℕ) (a b : Word) : Word :=
  ceilQuotient (times (plus b (false::a)) (powerOfTwo N)) (false::b)

theorem marginThreshold_spec (N : ℕ) (a b : Word) (hb : 0<value b) :
    value (marginThreshold N a b)=⌈(1/2+(value a:ℝ)/value b)*(2:ℝ)^N⌉₊ := by
  have h : (0:ℝ)<value b := by exact_mod_cast hb
  rw [marginThreshold,ceilQuotient_spec _ _ (by simp [value,digit]; omega)]
  congr 1
  simp [value,digit]
  push_cast
  field_simp [h.ne']
  ring

def balancedLabel (x s k l : Word) : Word :=
  if atMost s x then plus k (divide l (minus x s)).remainder else (divide k x).remainder

theorem balancedLabel_spec (x s k l : Word) (hk : 0<value k) (hl : 0<value l) :
    value (balancedLabel x s k l)=if value x<value s then value x%value k else
      value k+(value x-value s)%value l := by
  by_cases h : value x<value s
  · simp [balancedLabel,h,show ¬atMost s x=true by simpa using Nat.not_le.mpr h,
      (divide_quot_rem k x hk).2]
  · simp [balancedLabel,h,atMost_spec.mpr (Nat.le_of_not_gt h),(divide_quot_rem l (minus x s) hl).2]

end SmoothEntropyRelease.BinaryArithmetic
