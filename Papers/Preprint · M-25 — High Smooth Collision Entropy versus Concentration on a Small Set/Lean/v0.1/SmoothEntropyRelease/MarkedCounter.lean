import SmoothEntropyRelease.MarkedOraclePaths

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

def fiberTapeBits (N n : ℕ) : ℕ := ∑ i : Fin N, n * (i.val+1) * (N+1)

theorem affineSeed_card (N i : ℕ) : Fintype.card (AffineSeed N i) = 2^(i*(N+1)) := by
  simp [AffineSeed,BitStrings,Fintype.card_pi,Fintype.card_prod,← pow_mul,← pow_add,Nat.mul_add,Nat.mul_comm]

theorem fiberTapes_card (N n : ℕ) : Fintype.card (FiberTapes N n) = 2^fiberTapeBits N n := by
  unfold FiberTapes fiberTapeBits
  rw [Fintype.card_pi]
  simp_rw [Fintype.card_fun,affineSeed_card,← pow_mul]
  rw [← Finset.prod_pow_eq_pow_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem fiberTapeBits_bound (N n : ℕ) : fiberTapeBits N n ≤ n*N^2*(N+1) := by
  unfold fiberTapeBits
  calc
    _ ≤ ∑ _i : Fin N, n*N*(N+1) := by
      apply sum_le_sum
      intro i _
      gcongr
      exact i.isLt
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem fiberTapeLaw_uniform (N n : ℕ) :
    fiberTapeLaw (N := N) (n := n) = uniformLaw (FiberTapes N n) := by
  funext tape
  rw [show uniformLaw (FiberTapes N n) tape = 1/(2 : ℝ)^fiberTapeBits N n by
    simp [uniformLaw,uniformHeight,fiberTapes_card]]
  unfold fiberTapeLaw tensorLaw
  simp_rw [uniformLaw,uniformHeight,affineSeed_card, Nat.cast_pow,Nat.cast_ofNat,← div_pow,
    prod_const,card_univ,Fintype.card_fin,← pow_mul]
  rw [← Finset.prod_pow_eq_pow_sum,div_pow,one_pow]
  congr 2
  unfold fiberTapeBits
  apply sum_congr rfl
  intro i _
  ring

def castPath {a b : ℕ} (h : a=b) : BitStrings a ≃ BitStrings b :=
  Equiv.arrowCongr (finCongr h) (Equiv.refl _)

/-- Consecutive rows contain the matrix coefficients; the final i
coordinates contain the independent translation bits. -/
def affineTapeBlock (N i : ℕ) : BitStrings (i*(N+1)) ≃ AffineSeed N i :=
  (castPath (by ring : i*(N+1)=i*N+i)).trans ((splitPath (i*N) i).trans
    (Equiv.prodCongr (concatenateBits i N).symm (Equiv.refl _)))

def repeatAffineBlock (N i n : ℕ) :
    BitStrings (n*i*(N+1)) ≃ (Fin n → AffineSeed N i) :=
  (castPath (Nat.mul_assoc n i (N+1))).trans ((concatenateBits n (i*(N+1))).symm.trans
    (Equiv.piCongrRight fun _ => affineTapeBlock N i))

/-- Split a fair tape at the lengths of its components. The finite sum
and its left-to-right recursion handle levels of unequal size. -/
def splitVaryingBlocks : (n : ℕ) → (w : Fin n → ℕ) →
    BitStrings (∑ i, w i) ≃ ((i : Fin n) → BitStrings (w i))
  | 0, w =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ i => (show False by have h := i.isLt; simpa using h).elim
      left_inv := by intro t; funext i; exfalso; have h := i.isLt; simpa using h
      right_inv := fun _ => Subsingleton.elim _ _ }
  | n+1,w =>
    let tail := fun i : Fin n => w i.succ
    let join : BitStrings (w 0) × ((i : Fin n) → BitStrings (tail i)) ≃
        ((i : Fin (n+1)) → BitStrings (w i)) :=
      { toFun := fun p i => Fin.cases p.1 p.2 i
        invFun := fun f => (f 0,fun i => f i.succ)
        left_inv := fun _ => rfl
        right_inv := by intro f; funext i; exact Fin.cases rfl (fun _ => rfl) i }
    (castPath (Fin.sum_univ_succ w)).trans ((splitPath (w 0) (∑ i, tail i)).trans
      ((Equiv.prodCongr (Equiv.refl _) (splitVaryingBlocks n tail)).trans join))

def fiberTapeEncoding (N n : ℕ) : BitStrings (fiberTapeBits N n) ≃ FiberTapes N n :=
  (splitVaryingBlocks N (fun i => n*(i.val+1)*(N+1))).trans
    (Equiv.piCongrRight fun i => repeatAffineBlock N (i.val+1) n)

theorem fiberTapeEncoding_mass (N n : ℕ) (E : FiberTapes N n → Prop) :
    finiteEventMass (uniformLaw (BitStrings (fiberTapeBits N n)))
      (fun x => E (fiberTapeEncoding N n x)) = finiteEventMass fiberTapeLaw E := by
  rw [fiberTapeLaw_uniform]
  unfold finiteEventMass
  apply Fintype.sum_equiv (fiberTapeEncoding N n)
  intro x
  simp [uniformLaw,uniformHeight,Fintype.card_congr (fiberTapeEncoding N n)]

def labeledFiber {N m : ℕ} (C : BitStrings N → BitStrings m) (x : BitStrings m) :
    Finset (BitStrings N) := univ.filter fun u => C u = x

def probabilityEstimate {N m n B : ℕ} (C : BitStrings N → BitStrings m)
    (hn : 0 < n) (x : BitStrings m) (z : BitStrings (fiberTapeBits N n)) : ℝ :=
  min 1 ((truncatedFiberEstimate (B := B) (labeledFiber C x) hn (fiberTapeEncoding N n z) : ℝ)/2^N)

theorem probabilityEstimate_tail {N m n B : ℕ} (C : BitStrings N → BitStrings m)
    {λ : ℝ} (hn : 0<n) (hodd : n%2=1) (hB : 0<B) (hλ : 0<λ) (hλ' : λ≤1)
    (hnum : 128≤λ^2*(B:ℝ)) (x : BitStrings m) :
    badCoins (uniformLaw (BitStrings (fiberTapeBits N n)))
      ((fiberCount C x : ℝ)/Fintype.card (BitStrings N)) (1+λ)
      (probabilityEstimate (B := B) C hn x) ≤ (N:ℝ)*Real.exp (-(n:ℝ)/8) := by
  let A := labeledFiber C x
  let p := (fiberCount C x : ℝ)/Fintype.card (BitStrings N)
  have hcnt : A.card = fiberCount C x := rfl
  have hcard : Fintype.card (BitStrings N) = 2^N := by simp [BitStrings,Fintype.card_pi]
  have hp : p = (A.card : ℝ)/2^N := by simp [p,hcnt,hcard]
  have hp1 : p ≤ 1 := by
    unfold p
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast card_le_univ A
  let bad (tape : FiberTapes N n) :=
    ¬ ((A.card : ℝ)/(1+λ) ≤ (truncatedFiberEstimate (B := B) A hn tape : ℝ) ∧
      (truncatedFiberEstimate (B := B) A hn tape : ℝ) ≤ (1+λ)*A.card)
  have hgood (z : BitStrings (fiberTapeBits N n)) (hz : ¬ bad (fiberTapeEncoding N n z)) :
      p/(1+λ) ≤ probabilityEstimate (B := B) C hn x z ∧
        probabilityEstimate (B := B) C hn x z ≤ (1+λ)*p := by
    have hu := not_not.mp hz
    rw [hp]
    unfold probabilityEstimate
    have hl := div_le_div_of_nonneg_right hu.1 (show 0 ≤ (2 : ℝ)^N by positivity)
    have hh := div_le_div_of_nonneg_right hu.2 (show 0 ≤ (2 : ℝ)^N by positivity)
    rw [div_div_eq_div_mul,mul_comm (1+λ),← div_div_eq_div_mul] at hl
    refine ⟨le_min ?_ hl,(min_le_right _ _).trans ?_⟩
    · rw [← hp]
      exact (div_le_self (by rw [hp]; positivity) (by linarith)).trans hp1
    · exact hh.trans_eq (by ring)
  have hle : badCoins (uniformLaw (BitStrings (fiberTapeBits N n))) p (1+λ)
      (probabilityEstimate (B := B) C hn x) ≤
        finiteEventMass (uniformLaw (BitStrings (fiberTapeBits N n)))
          (fun z => bad (fiberTapeEncoding N n z)) := by
    unfold badCoins finiteEventMass
    apply sum_le_sum
    intro z _
    by_cases hz : bad (fiberTapeEncoding N n z)
    · simp only [if_pos hz]
      split
      · exact (uniformLaw_probability _).1 _
      · rfl
    · simp [hz,hgood z hz]
  rw [fiberTapeEncoding_mass] at hle
  exact hle.trans (approximate_fiber_tail A hn hodd hB hλ hλ' hnum)

theorem probabilityEstimate_badCoins {N m : ℕ} (C : BitStrings N → BitStrings m)
    {λ β : ℝ} (hλ : 0 < λ) (hλ' : λ ≤ 1) (hβ : 0 < β) (hβ' : β < 1/2) (x : BitStrings m) :
    let B := fiberSamplingB λ
    let n := fiberRepetitions N β
    let hn : 0 < n := by unfold n fiberRepetitions; omega
    badCoins (uniformLaw (BitStrings (fiberTapeBits N n)))
      ((fiberCount C x : ℝ)/Fintype.card (BitStrings N)) (1+λ)
      (probabilityEstimate (B := B) C hn x) ≤ β := by
  intro B n hn
  have hB := fiber_samplingB_spec hλ hλ'
  have ho : n%2=1 := by dsimp [n,fiberRepetitions]; omega
  exact (probabilityEstimate_tail C hn ho hB.1 hλ hλ' hB.2.1 x).trans (fiber_repetition_failure hβ hβ')

/-- A fixed random tape length for every output fiber. The tape
probabilities and the bad-tape bound are the ones used by the
fixed-height marked comparisons. -/
theorem marked_counter_budget {N m : ℕ} (C : BitStrings N → BitStrings m) :
    let β := 1/(64*((2 : ℝ)^m)^2)
    let n := fiberRepetitions N β
    let hn : 0 < n := by unfold n fiberRepetitions; omega
    let estimate := probabilityEstimate (B := fiberSamplingB (1/8)) C hn
    fiberTapeBits N n ≤ n*N^2*(N+1) ∧
      ∀ x, badCoins (uniformLaw (BitStrings (fiberTapeBits N n)))
        ((fiberCount C x : ℝ)/Fintype.card (BitStrings N)) (9/8) (estimate x) ≤ β := by
  intro β n hn estimate
  refine ⟨fiberTapeBits_bound N n,fun x => ?_⟩
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ' : β < 1/2 := by
    unfold β
    have hp : (1 : ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [hp,sq_nonneg ((2 : ℝ)^m-1)]
  have h := probabilityEstimate_badCoins C
    (by norm_num : (0 : ℝ) < 1/8) (by norm_num : (1/8 : ℝ) ≤ 1) hβ hβ' x
  norm_num at h
  exact h

end
end SmoothEntropyRelease
