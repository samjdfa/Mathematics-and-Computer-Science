import SmoothEntropyRelease.OracleGap
import SmoothEntropyRelease.ThresholdSearch

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

def signProduct (b : ℕ) (z : ℝ) : ℝ :=
  ∏ j ∈ range (b + 1), (z + (2 : ℝ) ^ j) ^ 2

theorem signProduct_nonneg (b : ℕ) (z : ℝ) : 0 ≤ signProduct b z :=
  prod_nonneg fun _ _ => sq_nonneg _

theorem signProduct_positive {b : ℕ} {z : ℝ} (hz : 0 < z) : 0 < signProduct b z :=
  prod_pos fun _ _ => sq_pos_of_pos (add_pos_of_pos_of_nonneg hz (by positivity))

private theorem dyadic_bracket {z : ℝ} (h₀ : 1 ≤ z) (b : ℕ) (h₁ : z ≤ (2 : ℝ) ^ b) :
    ∃ j ≤ b, (2 : ℝ) ^ j ≤ z ∧ z ≤ 2 * (2 : ℝ) ^ j := by
  induction b with
  | zero =>
      simp at h₁
      exact ⟨0, le_rfl, by simpa using h₀, by simp; linarith⟩
  | succ b ih =>
      by_cases hz : z ≤ (2 : ℝ) ^ b
      · obtain ⟨j, hj, hj₁, hj₂⟩ := ih hz
        exact ⟨j, hj.trans (Nat.le_succ _), hj₁, hj₂⟩
      · refine ⟨b, Nat.le_succ _, le_of_not_ge hz, ?_⟩
        simpa [pow_succ, mul_comm] using h₁

/-- A positive integer of bounded magnitude has one factor with ratio
at least nine to the reflected factor. All remaining factors have
ratio at least one, even when a reflected factor vanishes. -/
theorem signProduct_amplifies {z : ℝ} {b : ℕ} (h₀ : 1 ≤ z) (h₁ : z ≤ (2 : ℝ) ^ b) :
    9 * signProduct b (-z) ≤ signProduct b z := by
  obtain ⟨j, hj, hq, hq'⟩ := dyadic_bracket h₀ b h₁
  let Q := (2 : ℝ) ^ j
  let S := range (b + 1)
  have hm : j ∈ S := mem_range.mpr (Nat.lt_succ_of_le hj)
  have at_j : 9 * (-z + Q) ^ 2 ≤ (z + Q) ^ 2 := by
    have hp := mul_nonneg (show 0 ≤ 2 * Q - z by linarith)
      (show 0 ≤ 2 * z - Q by linarith)
    nlinarith only [hp]
  have remaining : (∏ i ∈ S.erase j, (-z + (2 : ℝ) ^ i) ^ 2) ≤
      ∏ i ∈ S.erase j, (z + (2 : ℝ) ^ i) ^ 2 := by
    apply prod_le_prod (fun i _ => sq_nonneg _)
    intro i _
    nlinarith only [mul_nonneg (show 0 ≤ z by linarith) (show 0 ≤ (2 : ℝ) ^ i by positivity)]
  unfold signProduct
  rw [← prod_erase_mul _ _ hm, ← prod_erase_mul _ _ hm]
  rw [show 9 * ((∏ i ∈ S.erase j, (-z + (2 : ℝ) ^ i) ^ 2) * (-z + Q) ^ 2) =
      (∏ i ∈ S.erase j, (-z + (2 : ℝ) ^ i) ^ 2) * (9 * (-z + Q) ^ 2) by ring]
  exact mul_le_mul remaining at_j (by positivity) (by positivity)

def signDenominator (b r : ℕ) (z : ℝ) : ℝ :=
  signProduct b z ^ r + signProduct b (-z) ^ r

def signWeight (b r : ℕ) (z : ℝ) : ℝ :=
  signProduct b z ^ r / signDenominator b r z

theorem signDenominator_pos (b r : ℕ) {z : ℝ} (hz : z ≠ 0) :
    0 < signDenominator b r z := by
  unfold signDenominator
  rcases lt_or_gt_of_ne hz with h | h
  · exact add_pos_of_nonneg_of_pos (pow_nonneg (signProduct_nonneg _ _) _)
      (pow_pos (signProduct_positive (neg_pos.mpr h)) _)
  · exact add_pos_of_pos_of_nonneg (pow_pos (signProduct_positive h) _)
      (pow_nonneg (signProduct_nonneg _ _) _)

theorem signWeight_nonneg (b r : ℕ) (z : ℝ) : 0 ≤ signWeight b r z :=
  div_nonneg (pow_nonneg (signProduct_nonneg _ _) _) (add_nonneg
    (pow_nonneg (signProduct_nonneg _ _) _) (pow_nonneg (signProduct_nonneg _ _) _))

theorem positive_signWeight {b r : ℕ} {z K : ℝ}
    (hz : 1 ≤ z) (hz' : z ≤ (2 : ℝ) ^ b) (hK : 0 < K) (hpow : K ≤ (9 : ℝ) ^ r) :
    1 - 1 / K ≤ signWeight b r z := by
  have hzero : z ≠ 0 := by linarith
  have hd := signDenominator_pos b r hzero
  have hA := signProduct_amplifies hz hz'
  have hp := pow_le_pow_left₀ (mul_nonneg (by norm_num) (signProduct_nonneg b (-z))) hA r
  rw [mul_pow] at hp
  have hprod := mul_le_mul_of_nonneg_right hpow (pow_nonneg (signProduct_nonneg b (-z)) r)
  have hlarge := hprod.trans hp
  unfold signWeight
  apply (le_div_iff₀ hd).2
  unfold signDenominator
  have hsum : 0 ≤ signProduct b z ^ r := pow_nonneg (signProduct_nonneg _ _) _
  apply le_of_mul_le_mul_right _ hK
  field_simp [hK.ne'] <;> nlinarith only [hlarge, hsum]

theorem negative_signWeight {b r : ℕ} {z K : ℝ}
    (hz : 1 ≤ -z) (hz' : -z ≤ (2 : ℝ) ^ b) (hK : 0 < K) (hpow : K ≤ (9 : ℝ) ^ r) :
    signWeight b r z ≤ 1 / K := by
  have h := positive_signWeight hz hz' hK hpow
  have hd : signDenominator b r z ≠ 0 := (signDenominator_pos b r (by linarith)).ne'
  have hsum : signWeight b r z + signWeight b r (-z) = 1 := by
    unfold signWeight
    have he : signDenominator b r (-z) = signDenominator b r z := by
      simp [signDenominator, add_comm]
    rw [he, ← add_div]
    exact div_self hd
  linarith

/-- The signed numerator that combines all comparisons, without
performing any divisions. -/
def majorityNumerator {I : Type*} [Fintype I] [DecidableEq I]
    (b r : ℕ) (gap : I → ℤ) : ℝ :=
  let z (i : I) : ℝ := (2 * gap i - 1 : ℤ)
  2 * (∑ i, signProduct b (z i) ^ r *
      ∏ j ∈ (univ : Finset I).erase i, signDenominator b r (z j)) -
      ∏ i, signDenominator b r (z i)

/-- The numerator is positive exactly when some original integer gap
is positive. The complement can therefore be tested by the sign of
one minus its integer value. -/
theorem majority_disjunction_sign {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (gap : I → ℤ) {b r : ℕ}
    (bound : ∀ i, |(2 * gap i - 1 : ℤ)| ≤ (2 : ℤ) ^ b)
    (amplify : 4 * Fintype.card I ≤ 2 ^ r) :
    0 < majorityNumerator b r gap ↔ ∃ i, 0 < gap i := by
  classical
  let z (i : I) : ℝ := (2 * gap i - 1 : ℤ)
  let K : ℝ := 4 * Fintype.card I
  have hK : 0 < K := by dsimp [K]; positivity
  have hKpow : K ≤ (9 : ℝ) ^ r := by
    have hcast : K ≤ (2 : ℝ) ^ r := by dsimp [K]; exact_mod_cast amplify
    exact hcast.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) r)
  have hpos (i : I) (hi : 0 < gap i) : 1 - 1 / K ≤ signWeight b r (z i) := by
    have hz : 1 ≤ z i := by dsimp [z]; exact_mod_cast (show 1 ≤ 2 * gap i - 1 by omega)
    have hz' : z i ≤ (2 : ℝ) ^ b := by
      dsimp [z]
      exact_mod_cast (le_abs_self (2 * gap i - 1)).trans (bound i)
    exact positive_signWeight hz hz' hK hKpow
  have hneg (i : I) (hi : gap i ≤ 0) : signWeight b r (z i) ≤ 1 / K := by
    have hz : 1 ≤ -z i := by dsimp [z]; exact_mod_cast (show 1 ≤ -(2 * gap i - 1) by omega)
    have hz' : -z i ≤ (2 : ℝ) ^ b := by
      dsimp [z]
      exact_mod_cast (neg_le_abs (2 * gap i - 1)).trans (bound i)
    exact negative_signWeight hz hz' hK hKpow
  have hnz (i : I) : z i ≠ 0 := by
    dsimp [z]
    exact_mod_cast (show 2 * gap i - 1 ≠ 0 by omega)
  let D := ∏ i, signDenominator b r (z i)
  have hD : 0 < D := prod_pos fun i _ => signDenominator_pos b r (hnz i)
  have identity :
      majorityNumerator b r gap = (2 * (∑ i, signWeight b r (z i)) - 1) * D := by
    unfold majorityNumerator
    rw [sub_mul, one_mul, mul_assoc, sum_mul]
    congr 2
    apply sum_congr rfl
    intro i _
    unfold signWeight D
    rw [← prod_erase_mul _ _ (mem_univ i)]
    field_simp [(signDenominator_pos b r (hnz i)).ne'] <;> ring
  rw [identity, mul_pos_iff_of_pos_right hD]
  have hK4 : 4 ≤ K := by dsimp [K]; positivity
  constructor
  · intro h
    by_contra! no
    have hsum :
        (∑ i, signWeight b r (z i)) ≤ (Fintype.card I : ℝ) * (1 / K) := by
      simpa using (sum_le_sum (s := (univ : Finset I)) fun i _ => hneg i (no i))
    have hfrac : (Fintype.card I : ℝ) * (1 / K) = 1 / 4 := by
      dsimp [K]
      field_simp [show (Fintype.card I : ℝ) ≠ 0 by positivity]
    rw [hfrac] at hsum
    linarith
  · rintro ⟨i, hi⟩
    have hsingle := single_le_sum (f := fun j => signWeight b r (z j))
      (fun j _ => signWeight_nonneg b r (z j)) (mem_univ i)
    have hinv : 1 / K ≤ 1 / 4 := by
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hK4
    linarith only [hpos i hi, hsingle, hinv]

end
end SmoothEntropyRelease
