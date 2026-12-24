import SmoothEntropyRelease.BinarySampleGrid
import SmoothEntropyRelease.SerialSAT

namespace SmoothEntropyRelease.BinaryArithmetic

open scoped Classical

/-- The test before the last admissible grid point compares d 2^(m+j-1)
to 3^(j-1). The first point is always admissible. -/
def includeHeight (d m j : ℕ) : Bool :=
  decide (j=0) || !(atMost (times (natWord d) (powerOfTwo (m+(j-1)))) (powThreeWord (j-1)))

theorem includeHeight_spec {d : ℕ} (hd : 0<d) (m j : ℕ) :
    includeHeight d m j=true ↔ j=0 ∨ 1/((d:ℚ)*2^m)<(2/3:ℚ)^(j-1) := by
  have hD : (0:ℚ)<d := by exact_mod_cast hd
  have ht : (3^(j-1)<d*2^(m+(j-1))) ↔ (3:ℚ)^(j-1)<(d:ℚ)*2^(m+(j-1)) := by
    exact_mod_cast Iff.rfl
  simp only [includeHeight,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff,
    atMost_spec,not_le,times_value,natWord_value,powerOfTwo_value,powThreeWord_value]
  apply or_congr Iff.rfl
  rw [ht,pow_add,div_pow]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  ring_nf

def binaryGrid {k : ℕ} (d N m t : ℕ) (R D : Word) (raw : Fin k → Word) :=
  (List.range (2*(m+(d.log2+1))+1)).any fun j =>
    includeHeight d m j && binaryGridTest N t j R D raw

theorem binaryGrid_eq {k d : ℕ} (hk : 0<k) (hd : 0<d) (N m t : ℕ) (R D : Word)
    (hD : 0<value D) (raw : Fin k → Word) :
    binaryGrid d N m t R D raw=scanDualGrid d m t ((value R:ℚ)/value D)
      (fun i => min 1 ((value (raw i):ℚ)/(2:ℚ)^N)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [binaryGrid,scanDualGrid,List.any_eq_true,Bool.and_eq_true,includeHeight_spec hd,
    binaryGridTest_spec hk _ _ _ _ _ hD,decide_eq_true_eq]

noncomputable def binaryDoubledRun {N m : ℕ} (oracle : List Bool → Bool) (C : GateSampler N m)
    (t : ℕ) (s : SampledDecisionTape N (fiberTapeBits N (doubledRepeats N)) (doubledDraws N)) :
    Bool × OracleTrace :=
  let table := collectReplies (doubledDraws N) fun j =>
    estimatorTranscript (oracle ∘ toSATBits) C (C.result (s.1 j)) (doubledCapBase N) (doubledFuel N)
      (fiberTapeEncoding N (doubledRepeats N) (s.2 j))
  (binaryGrid (N^2) N m t (natWord 3) (natWord (2*N^2)) (fun i => natWord (table.atIndex i)),
    table.trace.map toSATBits)

theorem binaryDoubledRun_eq {N m : ℕ} (hN : 0<N) (oracle : List Bool → Bool) (C : GateSampler N m)
    (t : ℕ) (s : SampledDecisionTape N (fiberTapeBits N (doubledRepeats N)) (doubledDraws N)) :
    binaryDoubledRun oracle C t s=doubledSerialRun oracle C t s := by
  have hk : 0<doubledDraws N := by dsimp [doubledDraws]; positivity
  have hd : 0<N^2 := by positivity
  have hD : 0<value (natWord (2*N^2)) := by simp; positivity
  simp only [binaryDoubledRun,doubledSerialRun,sampledTranscript,binaryGrid_eq hk hd _ _ _ _ _ hD,
    natWord_value,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem binaryDoubledRun_error {N m t : ℕ} (C : GateSampler N m) (hN : 2≤N) (ht : t<m) :
    let δ := inverseSquare N
    let τ := 1/(2:ℝ)^t
    (collisionPromiseHigh (circuitLaw C.result) δ τ →
      finiteEventMass sampledDecisionLaw (fun s => (binaryDoubledRun satAnswer C t s).1=true)≤1/3) ∧
    (collisionPromiseLow (circuitLaw C.result) (2*δ) τ →
      finiteEventMass sampledDecisionLaw (fun s => (binaryDoubledRun satAnswer C t s).1=false)≤1/3) := by
  have hN₀ : 0<N := by omega
  simpa only [binaryDoubledRun_eq hN₀,doubledSerialRun_value] using doubledSATRun_error C hN ht

theorem scoreFraction_width (N j : ℕ) (raw : Word) :
    (scoreFraction N j raw).width≤raw.length+2*N+9*j+5 := by
  let x := if atMost raw (powerOfTwo N) then raw else powerOfTwo N
  have hx : x.length≤raw.length+N+1 := by unfold x; split <;> simp <;> omega
  let a := times x (powThreeWord j)
  let b := powerOfTwo (N+j)
  have ha := times_width x (powThreeWord j)
  have h3 := powThreeWord_length j
  have hb : b.length=N+j+1 := powerOfTwo_width _
  have hminus := minus_width (false::a) b
  change a.length≤_ at ha
  change (minus (false::a) b).length≤max (a.length+1) b.length at hminus
  change (if atMost a b then (⟨a,b⟩ : Fraction) else ⟨minus (false::a) b,a⟩).width≤_
  split <;> simp only [Fraction.width] <;> omega

def mergeVisits (s z : Fraction) :=
  timesVisits s.num z.den+timesVisits s.den z.num+timesVisits s.den z.den+
    max (times s.num z.den).length (times s.den z.num).length+1

theorem mergeVisits_bound (s z : Fraction) (H W : ℕ) (hs : s.width≤H) (hz : z.width≤W) :
    mergeVisits s z≤(3*W+2)*(H+2*W+4) := by
  have ha : s.num.length≤H := (le_max_left _ _).trans hs
  have hb : s.den.length≤H := (le_max_right _ _).trans hs
  have hc : z.num.length≤W := (le_max_left _ _).trans hz
  have hd : z.den.length≤W := (le_max_right _ _).trans hz
  have mulBound (a b : Word) (hu : a.length≤H) (hv : b.length≤W) :
      timesVisits a b≤1+W*(H+2*W+4) := by
    apply (timesVisits_bound a b).trans
    exact Nat.add_le_add_left (Nat.mul_le_mul hv (by omega)) _
  have h₁ := mulBound _ _ ha hd
  have h₂ := mulBound _ _ hb hc
  have h₃ := mulBound _ _ hb hd
  have h₄ := times_width s.num z.den
  have h₅ := times_width s.den z.num
  unfold mergeVisits
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

def sumVisits : (k : ℕ) → (Fin k → Fraction) → ℕ
  | 0,_ => 1
  | k+1,f =>
    let tail := fun i : Fin k => f i.succ
    sumVisits k tail+mergeVisits (sumFraction k tail) (f 0)

theorem sumVisits_bound (k W : ℕ) (f : Fin k → Fraction) (hf : ∀ i,(f i).width≤W) :
    sumVisits k f≤1+k*((3*W+2)*(1+k*(2*W+1)+2*W+4)) := by
  induction k with
  | zero => simp [sumVisits]
  | succ k ih =>
    let tail := fun i : Fin k => f i.succ
    have ht := ih tail (fun i => hf i.succ)
    have hm := mergeVisits_bound (sumFraction k tail) (f 0) _ W
      (sumFraction_width k W tail (fun i => hf i.succ)) (hf 0)
    let cost := fun a => (3*W+2)*(1+a*(2*W+1)+2*W+4)
    have hinc : cost k≤cost (k+1) := by unfold cost; gcongr; omega
    have hRep := Nat.mul_le_mul_left k hinc
    change sumVisits k tail+mergeVisits (sumFraction k tail) (f 0)≤1+(k+1)*cost (k+1)
    change sumVisits k tail≤1+k*cost k at ht
    change mergeVisits (sumFraction k tail) (f 0)≤cost k at hm
    rw [Nat.succ_mul]; omega

end SmoothEntropyRelease.BinaryArithmetic
