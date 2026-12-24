import QuantumPath.BinaryGuard

namespace QuantumPath.BinaryController

/-- The binary loop stores only the address, the current observation
and both remaining budgets. The supplied list is the external
observation stream used to specify its execution. -/
def runBinaryGuard {N : ℕ} (width : ℕ) (target : List Bool) :
    List (Site N) → List Bool → List Bool → List Bool → GuardTrace
  | [], from, ticks, count =>
    match binaryStep from target ticks count with
    | .hit => ⟨.hit,0,0⟩
    | .failure => ⟨.failure,0,0⟩
    | .wait _ _ _ => ⟨.unfinished,0,0⟩
  | y::ys, from, ticks, count =>
    match binaryStep from target ticks count with
    | .hit => ⟨.hit,0,0⟩
    | .failure => ⟨.failure,0,0⟩
    | .wait q b r =>
      let tail := runBinaryGuard width target ys (encodeWord width y.val) b r
      ⟨tail.result,value q+tail.charged,tail.measurements+1⟩

theorem binaryStep_wait_width (x y ticks count q b r : List Bool)
    (Wide : x.length+4≤ticks.length) (h : binaryStep x y ticks count=.wait q b r)
    (same : x.length=y.length) :
    q.length=ticks.length ∧ b.length=ticks.length ∧ r.length=count.length := by
  let d := distanceWord x y
  let charge := padHigh ticks.length (makeCharge d)
  have qLen : charge.length=ticks.length := padHigh_width _ _ (by
    rwa [makeCharge_length,distanceWord_length same])
  unfold binaryStep at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · have pair := BinaryStep.wait.inj h
        obtain ⟨common,eqB,eqR⟩ := pair
        constructor
        · exact common ▸ qLen
        · rw [← eqB,subtract_length qLen.symm]
        · rw [← eqR,subtract_length (by simp : count.length=(encodeWord count.length 1).length)]

/-- Running the actual binary loop is exactly the guarded history
policy, including failure before a disallowed observation and the
acceptance of the last permitted hit. -/
theorem runBinaryGuard_exact {N : ℕ} (width : ℕ) (address : N<2^width)
    (target from : Site N) (ys : List (Site N))
    (x y ticks count : List Bool) (xLen : x.length=width) (yLen : y.length=width)
    (xVal : value x=from.val) (yVal : value y=target.val) (bLen : width+4≤ticks.length) :
    runBinaryGuard width y ys x ticks count=
      runGuardTrace target from ys (value ticks) (value count) := by
  have fits (u : Site N) : u.val<2^width :=
    (Nat.le_of_lt_succ u.isLt).trans_lt address
  induction ys generalizing from x ticks count with
  | nil =>
    have same := xLen.trans yLen.symm
    have wide : x.length+4≤ticks.length := by rwa [xLen]
    have h := binaryStep_exact target from x y ticks count same xVal yVal wide
    cases s : binaryStep x y ticks count with
    | hit =>
      have e : from=target := by
        by_contra hn
        simp only [s,decodeStep,if_neg hn] at h
        split at h <;> contradiction
      simp [runBinaryGuard,runGuardTrace,s,e]
    | failure =>
      have e : from≠target := by intro ha; simp [s,decodeStep,ha] at h
      have stop : value count=0 ∨ value ticks<tickCharge target from := by
        by_contra hf
        simp [s,decodeStep,e,hf] at h
      simp [runBinaryGuard,runGuardTrace,s,e,stop]
    | wait q b r =>
      have e : from≠target := by intro ha; simp [s,decodeStep,ha] at h
      have stop : ¬(value count=0 ∨ value ticks<tickCharge target from) := by
        intro hf
        simp [s,decodeStep,e,hf] at h
      simp [runBinaryGuard,runGuardTrace,s,e,stop]
  | cons z ys ih =>
    have same := xLen.trans yLen.symm
    have wide : x.length+4≤ticks.length := by rwa [xLen]
    have h := binaryStep_exact target from x y ticks count same xVal yVal wide
    cases s : binaryStep x y ticks count with
    | hit =>
      have e : from=target := by
        by_contra hn
        simp only [s,decodeStep,if_neg hn] at h
        split at h <;> contradiction
      simp [runBinaryGuard,runGuardTrace,s,e]
    | failure =>
      have e : from≠target := by intro ha; simp [s,decodeStep,ha] at h
      have stop : value count=0 ∨ value ticks<tickCharge target from := by
        by_contra hf
        simp [s,decodeStep,e,hf] at h
      simp [runBinaryGuard,runGuardTrace,s,e,stop]
    | wait q b r =>
      have e : from≠target := by intro ha; simp [s,decodeStep,ha] at h
      have stop : ¬(value count=0 ∨ value ticks<tickCharge target from) := by
        intro hf
        simp [s,decodeStep,e,hf] at h
      obtain ⟨cq,cb,cr⟩ := DecodedStep.wait.inj
        (by simpa only [s,decodeStep,if_neg e,if_neg stop] using h)
      have balance : width+4≤b.length := by
        rw [(binaryStep_wait_width x y ticks count q b r wide s same).2.1]
        exact bLen
      rw [runBinaryGuard,s,runGuardTrace,if_neg e,if_neg stop,
        ih z (encodeWord width z.val) b r (encodeWord_length _ _) (encodeWord_value _ _ (fits z)) balance,
        cq,cb,cr]

/-- The constant tick factor is loaded in 32 bits. Only ordinary
binary addition, multiplication, and shifts are used. -/
def initTickWord (lengthWord failureWord : List Bool) : List Bool :=
  let times := multiplyWord lengthWord (addWord failureWord [true])
  multiplyWord (encodeWord 32 (2^31+16)) times

def initMeasurementWord (L : ℕ) (failureWord : List Bool) : List Bool :=
  zeroExtend 26 (addWord (addWord failureWord [true]) (encodeWord (L+1) ((L+1)/2)))

theorem initTickWord_value (lengthWord failureWord : List Bool) :
    value (initTickWord lengthWord failureWord)=
      (value failureWord+1)*(2^31+16)*value lengthWord := by
  unfold initTickWord
  rw [multiplyWord_value,multiplyWord_value,addWord_value,
    encodeWord_value 32 (2^31+16) (by decide)]
  change (value failureWord+1)*value lengthWord*(2^31+16)=_
  ac_rfl

theorem initMeasurementWord_value (L : ℕ) (failureWord : List Bool) :
    value (initMeasurementWord L failureWord)=2^26*(value failureWord+1+(L+1)/2) := by
  have bound (n : ℕ) : n+1≤(2 : ℕ)^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  unfold initMeasurementWord
  rw [zeroExtend_value,addWord_value,addWord_value,encodeWord_value (L+1) ((L+1)/2)
    (by have := bound (L+1); omega)]
  rfl

theorem initTickWord_width (lengthWord failureWord : List Bool) :
    (initTickWord lengthWord failureWord).length=
      lengthWord.length+max failureWord.length 1+33 := by
  unfold initTickWord
  rw [multiplyWord_width,multiplyWord_width,addWord_width,encodeWord_length]
  simp only [List.length_cons,List.length_nil]
  omega

end QuantumPath.BinaryController
