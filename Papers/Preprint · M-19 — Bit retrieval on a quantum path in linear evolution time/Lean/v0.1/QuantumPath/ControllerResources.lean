import QuantumPath.BinaryExecution

namespace QuantumPath.BinaryController

/-- Remove high zero digits while retaining the exact budget. -/
def trimHigh : List Bool → List Bool
  | [] => []
  | b::bs => match trimHigh bs with
    | [] => if b then [true] else []
    | c::cs => b::c::cs

@[simp] theorem trimHigh_value (xs : List Bool) : value (trimHigh xs)=value xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases e : trimHigh xs with
    | nil =>
      have z : value xs=0 := ih.symm
      cases b <;> simp [trimHigh,e,value,digit,z]
    | cons c cs => simpa only [trimHigh,e,value,ih]

theorem trimHigh_lower (xs : List Bool) (nonempty : trimHigh xs≠[]) :
    2^((trimHigh xs).length-1)≤value xs := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    cases e : trimHigh xs with
    | nil =>
      cases b
      · exact False.elim (nonempty (by simp [trimHigh,e]))
      · simp [trimHigh,e,value,digit]
    | cons c cs =>
      have h := ih (by simp [e])
      simp only [e,trimHigh,List.length_cons,Nat.add_sub_cancel,value] at h ⊢
      rw [pow_succ]
      omega

theorem trimHigh_width (xs : List Bool) (w : ℕ) (fit : value xs<2^w) :
    (trimHigh xs).length≤w := by
  by_contra! h
  have hn : trimHigh xs≠[] := by intro z; simp [z] at h
  have e : w≤(trimHigh xs).length-1 := by omega
  exact (not_le_of_gt fit) ((Nat.pow_le_pow_right (by decide) e).trans (trimHigh_lower xs hn))

def compactMeasurementBudget (L : ℕ) (failureWord : List Bool) : List Bool :=
  trimHigh (initMeasurementWord L failureWord)

theorem compactMeasurementBudget_width (L H : ℕ) (failureWord : List Bool)
    (small : value failureWord+1+(L+1)/2<2^H) :
    (compactMeasurementBudget L failureWord).length≤26+H := by
  unfold compactMeasurementBudget
  apply trimHigh_width
  rw [initMeasurementWord_value,pow_add]
  exact Nat.mul_lt_mul_of_pos_left small (by decide)

/-- Each subtractor cell uses two XORs, two negations, two ANDs,
and one OR. A zero test uses one negation and one AND per bit. -/
def subtractOperations : List Bool → List Bool → ℕ
  | _::xs, _::ys => 7+subtractOperations xs ys
  | _, _ => 0

def zeroOperations (x : List Bool) : ℕ := 2*x.length

theorem subtractOperations_exact (x y : List Bool) (same : x.length=y.length) :
    subtractOperations x y=7*x.length := by
  induction x generalizing y with
  | nil => rfl
  | cons a x ih =>
    cases y with
    | nil => simp at same
    | cons b y =>
      have eq : x.length=y.length := by simpa using same
      simp [subtractOperations,ih y eq,Nat.mul_add,Nat.add_comm]

def distanceOperations (x y : List Bool) : ℕ :=
  subtractOperations x y+1+(if (subtract x y false).2 then subtractOperations y x else 0)

theorem distanceOperations_upper (x y : List Bool) (same : x.length=y.length) :
    distanceOperations x y≤14*x.length+1 := by
  unfold distanceOperations
  rw [subtractOperations_exact _ _ same,subtractOperations_exact _ _ same.symm,← same]
  split <;> omega

/-- Arithmetic charged at the actual branches of `binaryStep`.
The budget includes inspections and word writes for one iteration,
including a terminating guard. -/
def binaryStepOperations (x y ticks count : List Bool) : ℕ :=
  let d := distanceWord x y
  let before := distanceOperations x y+zeroOperations d+1
  if zeroWord d then before
  else
    let before := before+zeroOperations count+1
    if zeroWord count then before
    else
      let charge := padHigh ticks.length (makeCharge d)
      let before := before+zeroOperations (d.drop 4)+1+charge.length+
        subtractOperations ticks charge+1
      if (subtract ticks charge false).2 then before
      else before+subtractOperations count (encodeWord count.length 1)+x.length

theorem binaryStepOperations_upper (x y ticks count : List Bool) (same : x.length=y.length)
    (fit : x.length+4≤ticks.length) :
    binaryStepOperations x y ticks count≤19*x.length+8*ticks.length+9*count.length+5 := by
  let d := distanceWord x y
  let q := padHigh ticks.length (makeCharge d)
  have dLen : d.length=x.length := distanceWord_length same
  have qLen : q.length=ticks.length := padHigh_width _ _ (by rwa [makeCharge_length,dLen])
  have drop : (d.drop 4).length≤x.length := by simp [dLen]
  have a := distanceOperations_upper x y same
  have tick := subtractOperations_exact ticks q qLen.symm
  have countEq := subtractOperations_exact count (encodeWord count.length 1) (by simp)
  unfold binaryStepOperations zeroOperations
  change (if zeroWord d then _ else _)≤_
  split
  · omega
  · split
    · omega
    · change (if (subtract ticks q false).2 then _ else _)≤_
      split <;> omega

/-- Count all arithmetic on the executed observation prefix, with
one final guard test even when the outcome stream ends there. -/
def runBinaryOperations {N : ℕ} (width : ℕ) (target : List Bool) :
    List (Site N) → List Bool → List Bool → List Bool → ℕ
  | [], x, b, r => binaryStepOperations x target b r
  | y::ys, x, b, r =>
    binaryStepOperations x target b r +
      match binaryStep x target b r with
      | .hit | .failure => 0
      | .wait _ ticks count => runBinaryOperations width target ys (encodeWord width y.val) ticks count

theorem runBinaryOperations_upper {N : ℕ} (width : ℕ) (target : List Bool)
    (targetWidth : target.length=width) (ys : List (Site N)) (x b r : List Bool)
    (xWidth : x.length=width) (fit : width+4≤b.length) :
    runBinaryOperations width target ys x b r ≤
      (19*width+8*b.length+9*r.length+5)*
        ((runBinaryGuard width target ys x b r).measurements+1) := by
  induction ys generalizing x b r with
  | nil =>
    have op := binaryStepOperations_upper x target b r (xWidth.trans targetWidth.symm) (by rwa [xWidth])
    rw [xWidth] at op
    cases e : binaryStep x target b r <;> simpa [runBinaryOperations,runBinaryGuard,e] using op
  | cons y ys ih =>
    have same := xWidth.trans targetWidth.symm
    have wide : x.length+4≤b.length := by rwa [xWidth]
    have op := binaryStepOperations_upper x target b r same wide
    rw [xWidth] at op
    cases e : binaryStep x target b r with
    | hit => simpa [runBinaryOperations,runBinaryGuard,e] using op
    | failure => simpa [runBinaryOperations,runBinaryGuard,e] using op
    | wait q ticks count =>
      obtain ⟨_,tb,cr⟩ := binaryStep_wait_width x target b r q ticks count wide e same
      have rest := ih (encodeWord width y.val) ticks count (encodeWord_length _ _) (by rwa [tb])
      rw [tb,cr] at rest
      simp only [runBinaryOperations,runBinaryGuard,e]
      rw [Nat.mul_add,Nat.mul_one,add_comm _ (19*width+8*b.length+9*r.length+5)]
      exact add_le_add op rest

end QuantumPath.BinaryController
