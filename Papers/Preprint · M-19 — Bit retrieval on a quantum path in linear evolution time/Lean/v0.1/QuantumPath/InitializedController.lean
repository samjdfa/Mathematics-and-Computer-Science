import QuantumPath.ControllerResources

namespace QuantumPath.BinaryController

/-- The stored counter words are computed from the binary path
length and failure exponent. The two address words are the
controller input and the first observed position. -/
def initializedTrace {N : ℕ} (L : ℕ) (target start : Site N)
    (failureWord : List Bool) (ys : List (Site N)) : GuardTrace :=
  runBinaryGuard L (encodeWord L target.val) ys (encodeWord L start.val)
    (initTickWord (encodeWord L N) failureWord)
    (compactMeasurementBudget L failureWord)

theorem initializedTrace_exact {N L : ℕ} (address : N<2^L) (target start : Site N)
    (failureWord : List Bool) (ys : List (Site N)) :
    initializedTrace L target start failureWord ys =
      runGuardTrace target start ys
        ((value failureWord+1)*(2^31+16)*N)
        (2^26*(value failureWord+1+(L+1)/2)) := by
  have encode (x : Site N) : value (encodeWord L x.val)=x.val :=
    encodeWord_value L x.val ((Nat.le_of_lt_succ x.isLt).trans_lt address)
  have width : L+4≤(initTickWord (encodeWord L N) failureWord).length := by
    rw [initTickWord_width,encodeWord_length]
    omega
  unfold initializedTrace
  rw [runBinaryGuard_exact L address target start ys _ _ _ _ (encodeWord_length _ _)
    (encodeWord_length _ _) (encode start) (encode target) width,
    initTickWord_value,encodeWord_value L N address]
  simp [compactMeasurementBudget,initMeasurementWord_value]

theorem initializedTrace_caps {N L : ℕ} (address : N<2^L) (target start : Site N)
    (failureWord : List Bool) (ys : List (Site N)) :
    let H := value failureWord
    let B := (H+1)*(2^31+16)*N
    let M := 2^26*(H+1+(L+1)/2)
    (initializedTrace L target start failureWord ys).charged≤B ∧
      (initializedTrace L target start failureWord ys).measurements≤M := by
  intro H B M
  rw [initializedTrace_exact address target start failureWord ys]
  exact ⟨(runGuardTrace_cost target start ys B M).2.1,(runGuardTrace_cost target start ys B M).2.2.1⟩

theorem initializedTrace_operations {N L K : ℕ} (address : N<2^L) (target start : Site N)
    (failureWord : List Bool) (ys : List (Site N))
    (fit : value failureWord+1+(L+1)/2<2^K) :
    let H := max failureWord.length 1
    let M := 2^26*(value failureWord+1+(L+1)/2)
    runBinaryOperations L (encodeWord L target.val) ys (encodeWord L start.val)
      (initTickWord (encodeWord L N) failureWord) (compactMeasurementBudget L failureWord)
      ≤ (19*L+8*(L+H+33)+9*(26+K)+5)*(M+1) := by
  intro H M
  let b := initTickWord (encodeWord L N) failureWord
  let r := compactMeasurementBudget L failureWord
  have bEq : b.length=L+H+33 := by rw [initTickWord_width,encodeWord_length]
  have wide : L+4≤b.length := by rw [bEq]; omega
  have bound := runBinaryOperations_upper L (encodeWord L target.val) (encodeWord_length _ _) ys
    (encodeWord L start.val) b r (encodeWord_length _ _) wide
  have width : r.length≤26+K := compactMeasurementBudget_width L K failureWord fit
  have opsWidth : 19*L+8*b.length+9*r.length+5≤19*L+8*(L+H+33)+9*(26+K)+5 := by
    rw [bEq]
    omega
  have count : (runBinaryGuard L (encodeWord L target.val) ys (encodeWord L start.val) b r).measurements≤M :=
    (initializedTrace_caps address target start failureWord ys).2
  exact bound.trans (Nat.mul_le_mul opsWidth (Nat.add_le_add_right count 1))

/-- A fixed upper budget for initializing both counters by the
specified ripple and shift-and-add operations. -/
def initializationOperations (L H : ℕ) : ℕ :=
  6*(H+1) + multiplicationGates (max H 1+1) L +
    multiplicationGates (max H 1+1+L) 32 + 6*(H+L+3) + 2*(H+L+30)

theorem initializationOperations_quadratic (L H : ℕ) :
    initializationOperations L H ≤ 40*(L+H+35)^2 := by
  let K := L+H+35
  have h : max H 1≤H+1 := max_le (Nat.le_succ H) (by omega)
  have b₀ : max H 1+1+L≤K := by unfold K; omega
  have b₁ : max H 1+1+L+32≤K := by unfold K; omega
  have square (x : ℕ) (hx : x≤K) : x^2≤K^2 := by
    rw [pow_two,pow_two]
    exact Nat.mul_le_mul hx hx
  have main := (multiplicationGates_le (max H 1+1) L).trans
    (Nat.mul_le_mul_left 6 (square _ b₀))
  have next := (multiplicationGates_le (max H 1+1+L) 32).trans
    (Nat.mul_le_mul_left 6 (square _ b₁))
  have Ksq : K≤K^2 := by
    rw [pow_two]
    have positive : 1≤K := by unfold K; omega
    simpa only [one_mul] using Nat.mul_le_mul_right K positive
  unfold initializationOperations
  change _≤40*K^2
  have a : H+1≤K := by unfold K; omega
  have c : H+L+3≤K := by unfold K; omega
  have d : H+L+30≤K := by unfold K; omega
  omega

end QuantumPath.BinaryController
