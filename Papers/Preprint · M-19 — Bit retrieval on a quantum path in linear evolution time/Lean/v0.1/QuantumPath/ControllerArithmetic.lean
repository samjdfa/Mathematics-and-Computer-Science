import QuantumPath.PathwiseTime

namespace QuantumPath.BinaryController

def fullAdd (a b carry : Bool) : Bool × Bool :=
  (xor (xor a b) carry,(a && b) || (xor a b && carry))

theorem fullAdd_correct (a b c : Bool) :
    digit (fullAdd a b c).1+2*digit (fullAdd a b c).2=digit a+digit b+digit c := by
  cases a <;> cases b <;> cases c <;> decide

def rippleAdd : List Bool → List Bool → Bool → List Bool × Bool
  | a::as,b::bs,c =>
    let low := fullAdd a b c
    let high := rippleAdd as bs low.2
    (low.1::high.1,high.2)
  | _,_,c => ([],c)

theorem rippleAdd_length {xs ys : List Bool} (same : xs.length=ys.length) (carry : Bool) :
    (rippleAdd xs ys carry).1.length=xs.length := by
  induction xs generalizing ys carry with
  | nil => simp [rippleAdd]
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      have s : xs.length=ys.length := by simpa using same
      simp [rippleAdd,ih s]

theorem rippleAdd_correct {xs ys : List Bool} (same : xs.length=ys.length) (carry : Bool) :
    value (rippleAdd xs ys carry).1+2^xs.length*digit (rippleAdd xs ys carry).2 =
      value xs+value ys+digit carry := by
  induction xs generalizing ys carry with
  | nil =>
    cases ys with
    | nil => simp [rippleAdd,value]
    | cons _ _ => simp at same
  | cons a xs ih =>
    cases ys with
    | nil => simp at same
    | cons b ys =>
      have h : xs.length=ys.length := by simpa using same
      let low := fullAdd a b carry
      let high := rippleAdd xs ys low.2
      have rec := ih h low.2
      have first := fullAdd_correct a b carry
      change digit low.1+2*digit low.2=digit a+digit b+digit carry at first
      change value high.1+2^xs.length*digit high.2=value xs+value ys+digit low.2 at rec
      change digit low.1+2*value high.1+2^(xs.length+1)*digit high.2=
        (digit a+2*value xs)+(digit b+2*value ys)+digit carry
      rw [pow_succ]
      have eq : 2^xs.length*2*digit high.2=2*(2^xs.length*digit high.2) := by ac_rfl
      rw [eq]
      omega

def padHigh (width : ℕ) (xs : List Bool) : List Bool :=
  xs++List.replicate (width-xs.length) false

theorem padHigh_width (width : ℕ) (xs : List Bool) (valid : xs.length≤width) :
    (padHigh width xs).length=width := by
  simp [padHigh]
  omega

private theorem trailing_zero_value (xs : List Bool) (n : ℕ) :
    value (xs++List.replicate n false)=value xs := by
  induction xs with
  | nil =>
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,value,digit,ih]
  | cons a xs ih => simp [value,ih]

theorem padHigh_value (width : ℕ) (xs : List Bool) : value (padHigh width xs)=value xs :=
  trailing_zero_value xs _

private theorem append_bit_value (xs : List Bool) (b : Bool) :
    value (xs++[b])=value xs+2^xs.length*digit b := by
  induction xs with
  | nil => simp [value]
  | cons a xs ih => simp [value,ih,pow_succ]; ring

def addWord (xs ys : List Bool) : List Bool :=
  let width := max xs.length ys.length
  let p := rippleAdd (padHigh width xs) (padHigh width ys) false
  p.1++[p.2]

theorem addWord_value (xs ys : List Bool) : value (addWord xs ys)=value xs+value ys := by
  let w := max xs.length ys.length
  have xl := padHigh_width w xs (le_max_left _ _)
  have yl := padHigh_width w ys (le_max_right _ _)
  have same := xl.trans yl.symm
  unfold addWord
  change value ((rippleAdd (padHigh w xs) (padHigh w ys) false).1++
    [(rippleAdd (padHigh w xs) (padHigh w ys) false).2])=_
  rw [append_bit_value,rippleAdd_length same,rippleAdd_correct same,padHigh_value,padHigh_value,digit,add_zero]

theorem addWord_width (xs ys : List Bool) :
    (addWord xs ys).length=max xs.length ys.length+1 := by
  let w := max xs.length ys.length
  have xl := padHigh_width w xs (le_max_left _ _)
  have yl := padHigh_width w ys (le_max_right _ _)
  simp [addWord,rippleAdd_length (xl.trans yl.symm),xl]

/-- Shift-and-add with a fixed product width. The discarded carry
is zero since a product of L-bit and M-bit integers fits L+M
bits. Fixed width keeps every elementary addition linear. -/
def multiplyWord (ys : List Bool) : List Bool → List Bool
  | [] => List.replicate ys.length false
  | b::xs =>
    let high := false::multiplyWord ys xs
    if b then (rippleAdd high (padHigh (high.length) ys) false).1 else high

theorem multiplyWord_width (xs ys : List Bool) :
    (multiplyWord ys xs).length=xs.length+ys.length := by
  induction xs with
  | nil => simp [multiplyWord]
  | cons b xs ih =>
    have fits : ys.length≤(false::multiplyWord ys xs).length := by simp [ih]; omega
    have same := (padHigh_width _ ys fits).symm
    cases b <;> simp [multiplyWord,rippleAdd_length same,ih] <;> omega

theorem multiplyWord_value (xs ys : List Bool) :
    value (multiplyWord ys xs)=value xs*value ys := by
  induction xs with
  | nil => simpa [multiplyWord,value] using trailing_zero_value ([] : List Bool) ys.length
  | cons b xs ih =>
    let h := false::multiplyWord ys xs
    have hval : value h=2*(value xs*value ys) := by simp [h,value,ih,digit]
    have hlen : h.length=(b::xs).length+ys.length := by
      simp [h,multiplyWord_width]
      omega
    have fits : ys.length≤h.length := by omega
    have same := (padHigh_width _ ys fits).symm
    have add := rippleAdd_correct same false
    rw [padHigh_value,digit,add_zero] at add
    cases b with
    | false => simpa [multiplyWord,h,value,digit,mul_assoc] using hval
    | true =>
      have exact : value h+value ys=value (true::xs)*value ys := by
        rw [hval]
        simp only [value,digit]
        ring
      have noOverflow : value h+value ys<2^h.length := by
        rw [exact,hlen,pow_add]
        have L := value_lt (true::xs)
        have M := value_lt ys
        have h₁ := Nat.mul_le_mul_right (value ys) L.le
        have h₂ := Nat.mul_lt_mul_of_pos_left M (show 0<2^(true::xs).length by positivity)
        exact h₁.trans_lt h₂
      have out : (rippleAdd h (padHigh h.length ys) false).2=false := by
        cases c : (rippleAdd h (padHigh h.length ys) false).2 with
        | false => rfl
        | true =>
          simp only [c,digit,if_true,mul_one] at add
          omega
      simpa [multiplyWord,h,out,digit,exact] using add

/-- A schoolbook multiplication can perform one ripple addition
per multiplier bit, using a six-gate budget per cell including
the conditional addition. -/
def multiplicationGates (L M : ℕ) : ℕ := 6*L*(L+M)

theorem multiplicationGates_le (L M : ℕ) :
    multiplicationGates L M≤6*(L+M)^2 := by
  unfold multiplicationGates
  rw [pow_two,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right (L+M) (Nat.mul_le_mul_left 6 (Nat.le_add_right L M))

theorem exact_controller_expected_gates (a δ : ℝ) (N L K : ℕ) (target start : Site N)
    (addr : displacement start.val target.val≤(2 : ℝ)^K) :
    (12*(L+4) : ℝ)*(∑' n, remainingProbability N target start n) ≤
      (12*(L+4) : ℝ)*(2 : ℝ)^26*((K+1)/2+1 : ℕ) := by
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (feedback_measurements_distance N target start K addr) (by positivity : 0≤(12*(L+4) : ℝ))

end QuantumPath.BinaryController
