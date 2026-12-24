import SmoothEntropyRelease.BinaryDivision
import SmoothEntropyRelease.IntegerSampleDecision

namespace SmoothEntropyRelease.BinaryArithmetic

open scoped BigOperators

def fixedDigits : ℕ → ℕ → Word
  | 0,_ => []
  | w+1,n => decide (n%2=1)::fixedDigits w (n/2)

@[simp] theorem fixedDigits_length (w n : ℕ) : (fixedDigits w n).length=w := by
  induction w generalizing n <;> simp_all [fixedDigits]

theorem fixedDigits_value (w n : ℕ) (h : n<2^w) : value (fixedDigits w n)=n := by
  induction w generalizing n with
  | zero => simp [fixedDigits,value] at *; omega
  | succ w ih =>
    have hd : n/2<2^w := by rw [pow_succ] at h; omega
    have hmod := Nat.mod_lt n (by decide : 0<2)
    have he := Nat.mod_add_div n 2
    by_cases hm : n%2=1 <;> simp [fixedDigits,value,digit,hm,ih _ hd] <;> omega

def natWord (n : ℕ) := fixedDigits (n.log2+1) n

@[simp] theorem natWord_value (n : ℕ) : value (natWord n)=n :=
  fixedDigits_value _ _ (Nat.lt_two_pow_succ_log2 n)

def powThreeWord : ℕ → Word
  | 0 => oneWord
  | j+1 => times (powThreeWord j) [true,true]

@[simp] theorem powThreeWord_value (j : ℕ) : value (powThreeWord j)=3^j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [powThreeWord,times_value,ih,pow_succ]; rfl

theorem powThreeWord_length (j : ℕ) : (powThreeWord j).length≤4*j+1 := by
  induction j with
  | zero => decide
  | succ j ih => exact (times_width _ _).trans (by change (powThreeWord j).length+2*2≤_; omega)

structure Fraction where
  num : Word
  den : Word

def Fraction.rat (a : Fraction) : ℚ := (value a.num:ℚ)/value a.den
def Fraction.width (a : Fraction) := max a.num.length a.den.length

def scoreFraction (N j : ℕ) (raw : Word) : Fraction :=
  let x := if atMost raw (powerOfTwo N) then raw else powerOfTwo N
  let a := times x (powThreeWord j)
  let b := powerOfTwo (N+j)
  if atMost a b then ⟨a,b⟩ else ⟨minus (false::a) b,a⟩

theorem scoreFraction_spec (N j : ℕ) (raw : Word) :
    0<value (scoreFraction N j raw).den ∧
    (scoreFraction N j raw).rat=rationalScore
      ((min 1 ((value raw:ℚ)/(2:ℚ)^N))/(2/3:ℚ)^j) := by
  let x := if atMost raw (powerOfTwo N) then raw else powerOfTwo N
  have hx : value x=min (value raw) (2^N) := by
    by_cases h : value raw≤2^N <;> simp [x,atMost_spec,h,min_def]
  let a := times x (powThreeWord j)
  let b := powerOfTwo (N+j)
  have ha : value a=min (value raw) (2^N)*3^j := by simp [a,hx]
  have hb : value b=2^(N+j) := powerOfTwo_value _
  have hbpos : 0<value b := by rw [hb]; positivity
  have hm : min 1 ((value raw:ℚ)/(2:ℚ)^N)=((min (value raw) (2^N):ℕ):ℚ)/(2:ℚ)^N := by
    by_cases h : value raw≤2^N
    · have hh : (value raw:ℚ)/(2:ℚ)^N≤1 := (div_le_one (by positivity)).mpr (by exact_mod_cast h)
      simp [min_eq_right hh,min_eq_left h]
    · have hh : 1≤(value raw:ℚ)/(2:ℚ)^N := (one_le_div (by positivity)).mpr (by exact_mod_cast (le_of_not_ge h))
      simp [min_eq_left hh,min_eq_right (le_of_not_ge h)]
  have hz : (min 1 ((value raw:ℚ)/(2:ℚ)^N))/(2/3:ℚ)^j=(value a:ℚ)/value b := by
    rw [hm,ha,hb]; push_cast; rw [div_pow,pow_add]; field_simp; ring
  have hp : (0:ℚ)<value b := by exact_mod_cast hbpos
  rw [hz]
  change 0<value (if atMost a b then (⟨a,b⟩ : Fraction) else ⟨minus (false::a) b,a⟩).den ∧ _
  by_cases h : value a≤value b
  · have hc : (value a:ℚ)/value b≤1 := (div_le_one hp).mpr (by exact_mod_cast h)
    simpa [scoreFraction,a,b,x,atMost_spec,h,rationalScore,hc,Fraction.rat] using hbpos
  · have ht := Nat.lt_of_not_ge h
    have hg : ¬(value a:ℚ)/value b≤1 := by rw [div_le_one hp]; exact_mod_cast h
    have he : value b≤2*value a := by omega
    have ha' : (0:ℚ)<value a := by exact_mod_cast hbpos.trans ht
    change 0<value (if atMost a b then (⟨a,b⟩ : Fraction) else ⟨minus (false::a) b,a⟩).den ∧
      (if atMost a b then (⟨a,b⟩ : Fraction) else ⟨minus (false::a) b,a⟩).rat=rationalScore _
    simp only [if_neg (fun hh => h (atMost_spec.mp hh)),rationalScore,if_neg hg,Fraction.rat]
    refine ⟨hbpos.trans ht,?_⟩
    rw [minus_value]
    simp only [value,digit,if_false,zero_add]
    rw [Nat.cast_sub he]
    push_cast
    field_simp [ha'.ne',hp.ne']
    ring

def mergeFraction (s z : Fraction) : Fraction :=
  ⟨plus (times s.num z.den) (times s.den z.num),times s.den z.den⟩

theorem mergeFraction_spec (s z : Fraction) (hs : 0<value s.den) (hz : 0<value z.den) :
    0<value (mergeFraction s z).den ∧ (mergeFraction s z).rat=s.rat+z.rat := by
  simp only [mergeFraction,Fraction.rat,plus_value,times_value]
  refine ⟨Nat.mul_pos hs hz,?_⟩
  push_cast
  field_simp [(by exact_mod_cast hs.ne' : (value s.den:ℚ)≠0),(by exact_mod_cast hz.ne' : (value z.den:ℚ)≠0)]
  ring

def sumFraction : (k : ℕ) → (Fin k → Fraction) → Fraction
  | 0,_ => ⟨[],oneWord⟩
  | k+1,f => mergeFraction (sumFraction k (fun i => f i.succ)) (f 0)

theorem sumFraction_spec (k : ℕ) (f : Fin k → Fraction) (h : ∀ i, 0<value (f i).den) :
    0<value (sumFraction k f).den ∧ (sumFraction k f).rat=∑ i, (f i).rat := by
  induction k with
  | zero => simp [sumFraction,Fraction.rat,value]
  | succ k ih =>
    have ht := ih (fun i => f i.succ) (fun i => h i.succ)
    have hm := mergeFraction_spec _ _ ht.1 (h 0)
    simpa [sumFraction,ht.2,Fin.sum_univ_succ,add_comm] using hm

theorem mergeFraction_width (s z : Fraction) :
    (mergeFraction s z).width≤s.width+2*z.width+1 := by
  have h₁ := times_width s.num z.den
  have h₂ := times_width s.den z.num
  have h₃ := times_width s.den z.den
  simp only [Fraction.width,mergeFraction,plus_width]
  omega

theorem sumFraction_width (k W : ℕ) (f : Fin k → Fraction) (h : ∀ i, (f i).width≤W) :
    (sumFraction k f).width≤1+k*(2*W+1) := by
  induction k with
  | zero => simp [sumFraction,Fraction.width,oneWord]
  | succ k ih =>
    have hr := ih (fun i => f i.succ) (fun i => h i.succ)
    have hm := mergeFraction_width (sumFraction k fun i => f i.succ) (f 0)
    have h₀ := h 0
    rw [sumFraction,Nat.succ_mul]; omega

/-- Test the empirical dual directly on digit words. R/D is the
midpoint radius and 2^j/3^j the candidate height. -/
def binaryGridTest {k : ℕ} (N t j : ℕ) (R D : Word) (raw : Fin k → Word) : Bool :=
  let s := sumFraction k (fun i => scoreFraction N j (raw i))
  let power := powerOfTwo (j+t)
  let left := times (times s.num D) power
  let coeff := plus (times D (powThreeWord j)) (times (false::R) power)
  let right := times (times s.den (natWord k)) coeff
  !(atMost left right)

theorem binaryGridTest_spec {k : ℕ} (hk : 0<k) (N t j : ℕ) (R D : Word) (hd : 0<value D)
    (raw : Fin k → Word) :
    binaryGridTest N t j R D raw=true ↔ 1/(2:ℚ)^t<rationalEmpirical
      (fun i => min 1 ((value (raw i):ℚ)/(2:ℚ)^N)) ((value R:ℚ)/value D) ((2/3:ℚ)^j) := by
  let f := fun i => scoreFraction N j (raw i)
  let s := sumFraction k f
  obtain ⟨hden,hs⟩ := sumFraction_spec k f (fun i => (scoreFraction_spec N j (raw i)).1)
  change s.rat=∑ i,(f i).rat at hs
  have he (i) := (scoreFraction_spec N j (raw i)).2
  change ∀ i : Fin k, (f i).rat=_ at he
  simp_rw [he] at hs
  have hsum : (∑ i, rationalScore ((min 1 ((value (raw i):ℚ)/(2:ℚ)^N))/(2/3:ℚ)^j))=
      (value s.num:ℚ)/value s.den := hs.symm
  unfold rationalEmpirical
  rw [hsum]
  have hD : (0:ℚ)<value D := by exact_mod_cast hd
  have hK : (0:ℚ)<k := by exact_mod_cast hk
  have hS : (0:ℚ)<value s.den := by exact_mod_cast hden
  change (!(atMost (times (times s.num D) (powerOfTwo (j+t)))
    (times (times s.den (natWord k)) (plus (times D (powThreeWord j))
      (times (false::R) (powerOfTwo (j+t)))))))=true ↔ _
  simp only [Bool.not_eq_true',Bool.eq_false_iff,atMost_spec,not_le,times_value,plus_value,
    powerOfTwo_value,natWord_value,powThreeWord_value,value,digit,if_false,zero_add]
  have hc : (value s.den*k*(value D*3^j+2*value R*2^(j+t))<value s.num*value D*2^(j+t)) ↔
      (value s.den:ℚ)*k*(value D*3^j+2*value R*2^(j+t))<(value s.num:ℚ)*value D*2^(j+t) := by
    exact_mod_cast Iff.rfl
  rw [hc,pow_add,div_pow]
  field_simp [hD,hK,hS]
  constructor <;> intro h <;> nlinarith only [h]

end SmoothEntropyRelease.BinaryArithmetic
