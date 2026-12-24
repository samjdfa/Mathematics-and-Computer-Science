import QuantumPath.ControllerArithmetic

namespace QuantumPath.BinaryController

/-- Store the lowest `width` bits, with least significant bit first. -/
def encodeWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | width+1, n => decide (n%2=1)::encodeWord width (n/2)

@[simp] theorem encodeWord_length (width n : ℕ) : (encodeWord width n).length=width := by
  induction width generalizing n with
  | zero => rfl
  | succ width ih => simp [encodeWord,ih]

theorem encodeWord_value (width n : ℕ) (fits : n<2^width) :
    value (encodeWord width n)=n := by
  induction width generalizing n with
  | zero =>
    simp at fits
    have : n=0 := by omega
    simp [encodeWord,value,this]
  | succ width ih =>
    have half : n/2<2^width := by rw [pow_succ] at fits; omega
    have parity : digit (decide (n%2=1))=n%2 := by
      by_cases odd : n%2=1
      · simp [digit,odd]
      · have even : n%2=0 := by omega
        simp [digit,even]
    simp only [encodeWord,value,ih _ half,parity]
    omega

def zeroWord (xs : List Bool) : Bool := xs.all (! ·)

@[simp] theorem zeroWord_iff (xs : List Bool) : zeroWord xs=true ↔ value xs=0 := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    cases b
    · simp only [zeroWord,List.all_cons,Bool.not_false,Bool.true_and,value,digit,Nat.zero_add] at ih ⊢
      rw [ih]
      omega
    · simp [zeroWord,value,digit]

theorem distanceWord_length {xs ys : List Bool} (len : xs.length=ys.length) :
    (distanceWord xs ys).length=xs.length := by
  unfold distanceWord
  split
  · exact (subtract_length len.symm false).trans len.symm
  · exact subtract_length len false

/-- The small-distance test examines only bits at index four or
above, and the long wait is obtained by adjoining four zero bits. -/
def makeCharge (distance : List Bool) : List Bool :=
  if zeroWord (distance.drop 4) then encodeWord (distance.length+4) 1
  else zeroExtend 4 distance

theorem value_split (xs : List Bool) (k : ℕ) :
    value xs=value (xs.take k)+2^k*value (xs.drop k) := by
  induction k generalizing xs with
  | zero => simp [value]
  | succ k ih =>
    cases xs with
    | nil => simp [value]
    | cons b xs =>
      have hv := ih xs
      simp only [List.take_succ_cons,List.drop_succ_cons,value,pow_succ]
      rw [hv]
      ring

theorem charge_short_test (distance : List Bool) :
    zeroWord (distance.drop 4)=true ↔ value distance≤15 := by
  rw [zeroWord_iff]
  have h := value_split distance 4
  have low := value_lt (distance.take 4)
  have pow : 2^(distance.take 4).length ≤ (16 : ℕ) := by
    rw [show (16 : ℕ)=2^4 by decide]
    exact Nat.pow_le_pow_right (by decide) (by simp)
  norm_num at h
  omega

theorem makeCharge_length (distance : List Bool) :
    (makeCharge distance).length=distance.length+4 := by
  unfold makeCharge
  split
  · simp
  · simp [zeroExtend,Nat.add_comm]

theorem makeCharge_value (distance : List Bool) :
    value (makeCharge distance)=if value distance≤15 then 1 else 16*value distance := by
  by_cases h : zeroWord (distance.drop 4)=true
  · rw [makeCharge,if_pos h,if_pos ((charge_short_test distance).mp h)]
    apply encodeWord_value
    rw [pow_add]
    have p : 0<(2 : ℕ)^distance.length := by positivity
    norm_num
    omega
  · have g := fun yes => h ((charge_short_test distance).mpr yes)
    rw [makeCharge,if_neg h,if_neg g,zeroExtend_value]
    norm_num

inductive BinaryStep
  | hit
  | failure
  | wait (ticks tickBalance countBalance : List Bool)

inductive DecodedStep
  | hit
  | failure
  | wait (ticks tickBalance countBalance : ℕ)

/-- One iteration of the budgeted controller, using exact binary
borrows for the tick guard and both counter updates. -/
def binaryStep (from target ticks count : List Bool) : BinaryStep :=
  let distance := distanceWord from target
  if zeroWord distance then .hit
  else if zeroWord count then .failure
  else
    let charge := padHigh ticks.length (makeCharge distance)
    let tickSub := subtract ticks charge false
    if tickSub.2 then .failure
    else .wait charge tickSub.1 (subtract count (encodeWord count.length 1) false).1

def decodeStep : BinaryStep → DecodedStep
  | .hit => .hit
  | .failure => .failure
  | .wait q b r => .wait (value q) (value b) (value r)

theorem binaryStep_exact {N : ℕ} (target from : Site N)
    (x y ticks count : List Bool) (xy : x.length=y.length)
    (sx : value x=from.val) (sy : value y=target.val)
    (wide : x.length+4≤ticks.length) :
    decodeStep (binaryStep x y ticks count) =
      if from=target then .hit
      else if value count=0 ∨ value ticks<tickCharge target from then .failure
      else .wait (tickCharge target from) (value ticks-tickCharge target from) (value count-1) := by
  let d := distanceWord x y
  let q := padHigh ticks.length (makeCharge d)
  have qlen : q.length=ticks.length := padHigh_width _ _ (by
    rwa [makeCharge_length,distanceWord_length xy])
  have val : value d=((from.val : ℤ)-target.val).natAbs := by
    rw [distanceWord_correct xy,sx,sy]
  have hit : zeroWord d=true ↔ from=target := by
    rw [zeroWord_iff,val]
    constructor
    · intro h; exact Fin.ext (by omega)
    · rintro rfl; simp
  by_cases sw : from=target
  · simp [binaryStep,d,hit.mpr sw,sw,decodeStep]
  · have z : ¬ zeroWord d=true := fun e => sw (hit.mp e)
    have cq : value q=tickCharge target from := by
      rw [padHigh_value,makeCharge_value,val,tickCharge,if_neg sw]
    by_cases cz : value count=0
    · simp [binaryStep,z,decodeStep,sw,cz,(zeroWord_iff count).mpr cz]
    · have nz : ¬ zeroWord count=true := fun e => cz ((zeroWord_iff _).mp e)
      have goodLen : ticks.length=q.length := qlen.symm
      have borrow : (subtract ticks q false).2=true ↔ value ticks<tickCharge target from := by
        rw [borrow_iff_lt goodLen,cq]
      have one : 1<2^count.length := (show 1≤value count by omega).trans_lt (value_lt count)
      have unitVal := encodeWord_value count.length 1 one
      have unitLen : count.length=(encodeWord count.length 1).length := by simp
      by_cases small : value ticks<tickCharge target from
      · simp [binaryStep,z,nz,sw,cz,small,decodeStep,show
          (subtract ticks q false).2=true from borrow.mpr small,q,d]
      · have goodTick := subtract_value_of_le goodLen (by rw [cq]; exact le_of_not_gt small)
        have goodCount := subtract_value_of_le unitLen (by rw [unitVal]; omega)
        have noBorrow : ¬ (subtract ticks q false).2=true := fun e => small (borrow.mp e)
        simp [binaryStep,z,nz,sw,cz,small,decodeStep,noBorrow,goodTick,goodCount,unitVal,cq,q,d]

end QuantumPath.BinaryController
