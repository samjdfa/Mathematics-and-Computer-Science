import SmoothEntropyRelease.CountingPaths
import SmoothEntropyRelease.FiberQueryBudget

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

def SignedPaths.natural (a : ℕ) : SignedPaths :=
  ⟨BitCount.const (binaryCeiling a) a,BitCount.const 0 0⟩

theorem SignedPaths.natural_value (a : ℕ) : (SignedPaths.natural a).value = (a : ℤ) := by
  unfold SignedPaths.natural SignedPaths.value
  have h : a ≤ 2^binaryCeiling a := Nat.find_spec _
  rw [BitCount.const_count h,BitCount.const_count (by norm_num : (0 : ℕ) ≤ 2^0)]
  simp

def SignedPaths.sum (n : ℕ) : (Fin n → SignedPaths) → SignedPaths :=
  match n with
  | 0 => fun _ => SignedPaths.natural 0
  | k+1 => fun f => (f 0).sharedPlus (SignedPaths.sum k (fun i => f i.succ))

def SignedPaths.product (n : ℕ) : (Fin n → SignedPaths) → SignedPaths :=
  match n with
  | 0 => fun _ => SignedPaths.natural 1
  | k+1 => fun f => (f 0).sharedTimes (SignedPaths.product k (fun i => f i.succ))

theorem SignedPaths.sum_value (n : ℕ) (f : Fin n → SignedPaths) :
    (SignedPaths.sum n f).value = ∑ i, (f i).value := by
  induction n with
  | zero => simp [SignedPaths.sum,SignedPaths.natural_value]
  | succ n ih =>
      rw [SignedPaths.sum,SignedPaths.sharedPlus_value,ih,Fin.sum_univ_succ]

theorem SignedPaths.product_value (n : ℕ) (f : Fin n → SignedPaths) :
    (SignedPaths.product n f).value = ∏ i, (f i).value := by
  induction n with
  | zero => simp [SignedPaths.product,SignedPaths.natural_value]
  | succ n ih =>
      rw [SignedPaths.product,SignedPaths.sharedTimes_value,ih,Fin.prod_univ_succ]

def SignedPaths.power (f : SignedPaths) (r : ℕ) : SignedPaths :=
  SignedPaths.product r (fun _ => f)

theorem SignedPaths.power_value (f : SignedPaths) (r : ℕ) : (f.power r).value = f.value ^ r := by
  rw [SignedPaths.power,SignedPaths.product_value]
  simp

def shiftedGapPaths (g : SignedPaths) : SignedPaths :=
  ((SignedPaths.natural 2).sharedTimes g).sharedPlus (SignedPaths.natural 1).flip

def signProductPaths (b : ℕ) (z : SignedPaths) : SignedPaths :=
  SignedPaths.product (b+1) fun j =>
    (z.sharedPlus (SignedPaths.natural (2^j.val))).power 2

theorem signProductPaths_value (b : ℕ) (z : SignedPaths) :
    ((signProductPaths b z).value : ℝ) = signProduct b (z.value : ℝ) := by
  unfold signProductPaths signProduct
  rw [SignedPaths.product_value,Int.cast_prod]
  rw [← Fin.sum_univ_eq_sum_range] at *
  simp [SignedPaths.power_value,SignedPaths.sharedPlus_value,SignedPaths.natural_value,Int.cast_add]

def majorityPaths {k : ℕ} (b r : ℕ) (g : Fin k → SignedPaths) : SignedPaths :=
  let z := fun i => shiftedGapPaths (g i)
  let A := fun i => (signProductPaths b (z i)).power r
  let D := fun i => (A i).sharedPlus ((signProductPaths b (z i).flip).power r)
  let s := SignedPaths.sum k fun i =>
    (A i).sharedTimes (SignedPaths.product k fun j => if j=i then SignedPaths.natural 1 else D j)
  ((SignedPaths.natural 2).sharedTimes s).sharedPlus (SignedPaths.product k D).flip

theorem majorityPaths_value {k : ℕ} (b r : ℕ) (g : Fin k → SignedPaths) :
    ((majorityPaths b r g).value : ℝ) = majorityNumerator b r (fun i => (g i).value) := by
  let z := fun i => shiftedGapPaths (g i)
  let A := fun i => (signProductPaths b (z i)).power r
  let D := fun i => (A i).sharedPlus ((signProductPaths b (z i).flip).power r)
  have hz (i : Fin k) : (z i).value = 2*(g i).value-1 := by
    simp [z,shiftedGapPaths,SignedPaths.sharedTimes_value,SignedPaths.sharedPlus_value,
      SignedPaths.flip_value,SignedPaths.natural_value]
    ring
  have ha (i : Fin k) :
      ((A i).value : ℝ) = signProduct b ((2*(g i).value-1 : ℤ) : ℝ)^r := by
    unfold A
    rw [SignedPaths.power_value,Int.cast_pow,signProductPaths_value,hz]
  have hd (i : Fin k) :
      ((D i).value : ℝ) = signDenominator b r ((2*(g i).value-1 : ℤ) : ℝ) := by
    unfold D signDenominator
    rw [SignedPaths.sharedPlus_value,Int.cast_add,ha,SignedPaths.power_value,Int.cast_pow,
      signProductPaths_value,SignedPaths.flip_value,Int.cast_neg,hz]
  have hdelete (i : Fin k) :
      (∏ j : Fin k, if j=i then (1 : ℝ) else ((D j).value : ℝ)) =
        ∏ j ∈ (univ : Finset (Fin k)).erase i, ((D j).value : ℝ) := by
    rw [← prod_erase_mul _ _ (mem_univ i),if_pos rfl,mul_one]
    apply prod_congr rfl
    intro j hj
    rw [if_neg (mem_erase.mp hj).1]
  unfold majorityPaths majorityNumerator
  simp only [SignedPaths.sharedPlus_value,SignedPaths.sharedTimes_value,SignedPaths.sum_value,
    SignedPaths.product_value,SignedPaths.flip_value,SignedPaths.natural_value,
    Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_sum,Int.cast_prod,Int.cast_ofNat]
  have hh (i j : Fin k) :
      (((if j=i then SignedPaths.natural 1 else D j).value : ℤ) : ℝ) =
      if j=i then 1 else ((D j).value : ℝ) := by
    by_cases h : j=i <;> simp [h,SignedPaths.natural_value]
  change 2*(∑ i, ((A i).value : ℝ) * ∏ j,
    (((if j=i then SignedPaths.natural 1 else D j).value : ℤ) : ℝ)) -
      ∏ i, ((D i).value : ℝ) = _
  simp_rw [hh,hdelete,ha,hd]

theorem majorityPaths_correct {k : ℕ} (hk : 0 < k) (b r : ℕ) (g : Fin k → SignedPaths)
    (hb : ∀ i, |(2*(g i).value-1 : ℤ)| ≤ (2 : ℤ)^b) (hr : 4*k ≤ 2^r) :
    (0 < (majorityPaths b r g).value ↔ ∃ i, 0 < (g i).value) ∧
      (0 < ((SignedPaths.natural 1).sharedPlus (majorityPaths b r g).flip).value ↔
        ∀ i, (g i).value ≤ 0) := by
  haveI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have h : 0 < (majorityPaths b r g).value ↔ ∃ i, 0 < (g i).value := by
    have hsig := majority_disjunction_sign (fun i => (g i).value) hb (by simpa using hr)
    rw [← majorityPaths_value b r g] at hsig
    exact_mod_cast hsig
  refine ⟨h,?_⟩
  rw [SignedPaths.sharedPlus_value,SignedPaths.natural_value,SignedPaths.flip_value]
  have he : 0 < (1 : ℤ) + -(majorityPaths b r g).value ↔ ¬ 0 < (majorityPaths b r g).value := by omega
  rw [he,h,not_exists]
  simp

theorem majority_signed_path_bound {k : ℕ} (g : Fin k → SignedPaths) {w : ℕ}
    (hw : ∀ i, (g i).width ≤ w) :
    ∀ i, |(2*(g i).value-1 : ℤ)| ≤ (2 : ℤ)^(w+2) := by
  intro i
  have hpos : (g i).pos.count ≤ 2^w := by
    have h := Fintype.card_le_of_injective (fun x : ((g i).pos).accepting => x.val) Subtype.val_injective
    have he : (g i).pos.width ≤ w := (le_max_left _ _).trans (hw i)
    exact (by simpa [BitCount.count,BitStrings,Fintype.card_pi] using h).trans
      (pow_le_pow_right₀ (by decide) he)
  have hneg : (g i).neg.count ≤ 2^w := by
    have h := Fintype.card_le_of_injective (fun x : ((g i).neg).accepting => x.val) Subtype.val_injective
    have he : (g i).neg.width ≤ w := (le_max_right _ _).trans (hw i)
    exact (by simpa [BitCount.count,BitStrings,Fintype.card_pi] using h).trans
      (pow_le_pow_right₀ (by decide) he)
  have hp : (1 : ℤ) ≤ 2^w := le_trans (by norm_num) (one_le_pow₀ (by norm_num))
  have ha : ((g i).pos.count : ℤ) ≤ 2^w := by exact_mod_cast hpos
  have hb : ((g i).neg.count : ℤ) ≤ 2^w := by exact_mod_cast hneg
  rw [pow_add,show (2 : ℤ)^2 = 4 by norm_num]
  unfold SignedPaths.value
  exact abs_le.mpr ⟨by omega,by omega⟩

end
end SmoothEntropyRelease
