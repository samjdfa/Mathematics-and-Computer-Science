import SmoothEntropyRelease.LeakageSchedules

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

abbrev BitStrings (m : ℕ) := Fin m → F₂
abbrev PublicHashSeeds (b m t : ℕ) := BitStrings (b * m + b * t - 1)
abbrev PublicHashOutput (b m t : ℕ) := PublicHashSeeds b m t × BitStrings (b * t)

def concatenateBits (b m : ℕ) : (Fin b → BitStrings m) ≃ BitStrings (b * m) where
  toFun x i := x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun x i j := x (finProdFinEquiv (i, j))
  left_inv x := by funext i j; simp
  right_inv x := by funext i; simp

def blockToeplitz (b m t : ℕ) (seed : PublicHashSeeds b m t) (x : Fin b → BitStrings m) :
    BitStrings (b * t) :=
  toeplitz seed (concatenateBits b m x)

def hashedBlocks (b m t : ℕ) (p : BitStrings m → ℝ) : PublicHashOutput b m t → ℝ :=
  publicProductHash b (blockToeplitz b m t) p

def hashOutputLength (b m t : ℕ) : ℕ :=
  (b * m + b * t - 1) + b * t

theorem hash_output_card (b m t : ℕ) :
    Fintype.card (PublicHashOutput b m t) = 2 ^ hashOutputLength b m t := by
  simp [PublicHashOutput, PublicHashSeeds, BitStrings, F₂, Fintype.card_pi, hashOutputLength, pow_add]

private theorem block_toeplitz_off {b m t : ℕ} {x y : Fin b → BitStrings m} (h : x ≠ y) :
    (∑ s : PublicHashSeeds b m t, if blockToeplitz b m t s x = blockToeplitz b m t s y then (1 : ℝ) else 0) =
      (Fintype.card (PublicHashSeeds b m t) : ℝ) / Fintype.card (BitStrings (b * t)) := by
  exact toeplitz_collision_fraction (fun he => h ((concatenateBits b m).injective he))

private theorem bitStrings_card (d : ℕ) : Fintype.card (BitStrings d) = 2 ^ d := by
  simp [BitStrings, F₂, Fintype.card_pi]

private theorem hash_baseline (b m t : ℕ) :
    Real.logb 2 (Fintype.card (PublicHashOutput b m t) : ℝ) = hashOutputLength b m t := by
  rw [hash_output_card, Nat.cast_pow, Nat.cast_ofNat]
  unfold Real.logb
  rw [Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']

/-- The concrete concatenated Toeplitz hash and independent-copy
amplifier separate the high and low conditions with the manuscript's
threshold. The hypothesis is exactly the public numerical budget. -/
theorem toeplitz_leakage_gap {N b m t : ℕ} (hN : 0 < N) (hb : 0 < b) (ht : 0 < t)
    {η : ℝ} (hη₀ : 0 ≤ η) (hη : η ≤ 1) (budget : LeakageBudget N t b η)
    (p : BitStrings m → ℝ) (hp : probability p) :
    let W := hashedBlocks b m t p
    let amplified := tensorLaw (n := 2 ^ b) W
    let K := ((2 ^ b * hashOutputLength b m t : ℕ) : ℝ) - 5
    probability amplified ∧
    ((∃ q : BitStrings m → ℝ, probability q ∧
        totalVariationMass p q ≤ ((N : ℝ) ^ 2)⁻¹ ∧ collisionMass q ≤ (1 : ℝ) / 2 ^ (t + 1)) →
      K + 1 < shannonEntropy amplified) ∧
    ((∃ S : Finset (BitStrings m), S.card ≤ 2 ^ (t - 1) ∧ 1 - η ≤ groupMass S p) →
      shannonEntropy amplified < K - 1) := by
  intro W amplified K
  let δ := couplingDelta N b
  let z : ℝ := 1 / 2 ^ b
  let f : ℝ := (1 - η) ^ b
  let R : ℝ := 2 ^ b
  let L : ℝ := hashOutputLength b m t
  have hz : 0 < z := by dsimp [z]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hu : R * z = 1 := by dsimp [R, z]; field_simp
  have hfz : 8 * z ≤ f := by
    have h := budget.1
    rw [mul_pow] at h
    dsimp [z, f]
    rw [mul_div_assoc, mul_one]
    exact (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ b)).2 (by simpa [mul_comm] using h)
  have hW : probability W := publicLaw_probability _ (tensor_probability hp b)
  have hA : probability amplified := tensor_probability hW (2 ^ b)
  have hamp : shannonEntropy amplified = R * shannonEntropy W := by
    simpa [amplified, R] using tensor_shannon hW (2 ^ b)
  have hK : K = R * L - 5 := by push_cast; rfl
  have hY : 2 ≤ Fintype.card (BitStrings (b * t)) := by
    rw [bitStrings_card]
    exact pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (Nat.mul_pos hb ht)
  have hδ : 0 ≤ δ := by
    dsimp [δ, couplingDelta]
    have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
    have hr1 : ((N : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN1)
    exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hr1) (sub_le_self _ (by positivity)) b)
  have hL : Real.logb 2 (Fintype.card (PublicHashOutput b m t) : ℝ) = L := hash_baseline b m t
  refine ⟨hA, ?_, ?_⟩
  · rintro ⟨q, hq, htV, hqcoll⟩
    have hc := productHash_collision hq b t (blockToeplitz b m t) (bitStrings_card _)
      (fun _ _ h => block_toeplitz_off h) hqcoll
    have htv : totalVariationMass (tensorLaw (n := b) p) (tensorLaw (n := b) q) ≤ δ := by
      apply (tensor_variation_le hp hq b).trans
      have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
      have hr1 : ((N : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN1)
      apply sub_le_sub_left
      exact pow_le_pow_left₀ (sub_nonneg.mpr hr1) (sub_le_sub_left htV 1) b
    have h := high_hash_deficit_with_coupling (blockToeplitz b m t)
      (tensor_probability hp b) (tensor_probability hq b) budget.2.1 hz.le htv hY hc
    change _ - shannonEntropy W ≤ _ at h
    rw [hL] at h
    have hlog : Real.logb 2 (Fintype.card (BitStrings (b * t)) - 1 : ℕ) ≤ (b * t : ℕ) := by
      have hF : 0 < (((Fintype.card (BitStrings (b * t)) - 1 : ℕ)) : ℝ) := by
        exact_mod_cast (show 0 < Fintype.card (BitStrings (b * t)) - 1 by omega)
      have hcard := bitStrings_card (b * t)
      have hcast : (Fintype.card (BitStrings (b * t)) : ℝ) = 2 ^ (b * t) := by exact_mod_cast hcard
      have hpow : (((Fintype.card (BitStrings (b * t)) - 1 : ℕ)) : ℝ) ≤ 2 ^ (b * t) := by
        rw [← hcast]
        exact_mod_cast (Nat.sub_le _ _)
      unfold Real.logb
      apply (div_le_iff₀ (Real.log_pos (by norm_num))).2
      simpa [Real.log_pow] using Real.log_le_log hF hpow
    have hbudget := budget.2.2
    have hhigh : L - shannonEntropy W ≤ Real.logb 2 (1 + z) + z :=
      h.trans (by linarith only [mul_le_mul_of_nonneg_left hlog hδ, hbudget])
    have hgap := (leakage_amplification (z := z) (p := f) (highDef := L - shannonEntropy W)
      (lowDef := f * (Real.logb 2 (f / z) - 1 / Real.log 2)) hz hfz hR hu hhigh le_rfl hK).1
    rw [hamp]
    nlinarith only [hgap]
  · rintro ⟨S, hS, hmass⟩
    obtain ⟨E, hmassE, hsmall⟩ := productHash_event p hp ht (blockToeplitz b m t)
      (bitStrings_card _) S hS hη hmass
    have hf : 0 < f := (by positivity : 0 < 8 * z).trans_le hfz
    have hE : E.Nonempty := by
      by_contra he
      have hzero := not_nonempty_iff_eq_empty.mp he
      rw [hzero] at hmassE
      simp [groupMass] at hmassE
      linarith
    have hEc : Eᶜ.Nonempty := by
      by_contra he
      have hfull : E = univ := by simpa using congrArg Finset.compl (not_nonempty_iff_eq_empty.mp he)
      have htotal : groupMass E (fun _ => uniformHeight (PublicHashOutput b m t)) = 1 := by
        rw [hfull]
        simp [groupMass, uniformHeight, show (Fintype.card (PublicHashOutput b m t) : ℝ) ≠ 0 by positivity]
      have hlt : z < 1 := by
        have htwo : (2 : ℝ) ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hb
        dsimp [z]
        exact (div_lt_iff₀ (by positivity)).2 (by linarith)
      linarith
    have hlow := low_hash_deficit_bound hW E hE hEc hf hz hfz hmassE hsmall
    rw [hL] at hlow
    have hgap := (leakage_amplification (z := z) (p := f) (lowDef := L - shannonEntropy W)
      (highDef := Real.logb 2 (1 + z) + z) hz hfz hR hu le_rfl hlow hK).2
    rw [hamp]
    nlinarith only [hgap]

end
end SmoothEntropyRelease
