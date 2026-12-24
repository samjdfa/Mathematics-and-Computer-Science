import SmoothEntropyRelease.PositiveOrders

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

def rejectionFraction (r count : ℕ) : ℝ := (count : ℝ) / (2 : ℝ) ^ r

/-- The first rejection probability above a tie is at least one seed
step above it. -/
theorem rejection_gap {r count : ℕ} (hr : 0 < r)
    (h : 1 / 2 < rejectionFraction r count) :
    1 / 2 + ((2 : ℝ) ^ r)⁻¹ ≤ rejectionFraction r count := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  unfold rejectionFraction at h ⊢
  have hp : 0 < (2 : ℝ) ^ (k + 1) := by positivity
  have hc := (lt_div_iff₀ hp).1 h
  have hc' : (2 : ℝ) ^ k < count := by rw [pow_succ] at hc; linarith
  have hi : 2 ^ k < count := by exact_mod_cast hc'
  have hi' : (2 : ℝ) ^ k + 1 ≤ count := by exact_mod_cast Nat.succ_le_of_lt hi
  apply (le_div_iff₀ hp).2
  rw [add_mul, inv_mul_cancel₀ hp.ne', pow_succ]
  linarith

private theorem log_information_at_atom {X : Type*} (p : X → ℝ) (x : X) (e : ℕ)
    (hx : ((2 : ℝ) ^ e)⁻¹ ≤ p x) : information p x ≤ e := by
  have h0 : 0 < ((2 : ℝ) ^ e)⁻¹ := by positivity
  have hl := Real.log_le_log h0 hx
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.log_inv, Real.log_pow] at hl
  apply (div_le_iff₀ hlog).2
  linarith

/-- The uniform law has the output-length entropy for all positive
Rényi orders other than one. -/
theorem renyi_uniform_bits {m : ℕ} {α : ℝ} (hα : α ≠ 1) :
    renyiEntropy α (fun _ : Fin (2 ^ m) => uniformHeight (Fin (2 ^ m))) = (m : ℝ) := by
  let D : ℝ := (2 : ℝ) ^ m
  have hD : 0 < D := by dsimp [D]; positivity
  have hα' : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  have hlo : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hU : uniformHeight (Fin (2 ^ m)) = D⁻¹ := by
    simp [uniformHeight, D, Nat.cast_pow, one_div]
  have hsum : (∑ _x : Fin (2 ^ m), uniformHeight (Fin (2 ^ m)) ^ α) = D ^ (1 - α) := by
    simp only [hU, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    change D * (D⁻¹) ^ α = D ^ (1 - α)
    rw [Real.inv_rpow hD.le, ← div_eq_mul_inv, ← Real.rpow_one D,
      ← Real.rpow_sub hD]
  unfold renyiEntropy
  rw [hsum, Real.log_rpow hD]
  dsimp [D]
  rw [Real.log_pow]
  field_simp [hlo, hα'] <;> ring

/-- The full-support flag law maps ties and lower rejection counts to
the high condition and every strict rejection majority to the low
condition, simultaneously at both allowed low radii. -/
theorem majority_flag_gap_real_budget {r k m : ℕ} {α : ℝ} (hr : 0 < r)
    (hα : 1 < α) (pad : α / (α - 1) * (r + 2 * k : ℕ) ≤ (m : ℝ) - 2)
    (count : ℕ) (hc : count ≤ 2 ^ r) (hm : 2 ≤ m) (hk : 0 < k)
    {radius : ℝ} (hradius : radius ≤ ((2 : ℝ) ^ (2 * k))⁻¹ * (1 + ((2 : ℝ) ^ r)⁻¹)) :
    let ε := ((2 : ℝ) ^ (2 * k))⁻¹
    let p := rejectionFraction r count
    let w := 2 * ε * p
    let P := flagMixture (0 : Fin (2 ^ m)) w
    probability P ∧ (∀ x, 0 < P x) ∧
    (p ≤ 1 / 2 →
      totalVariationMass P (fun _ => uniformHeight (Fin (2 ^ m))) ≤ ε ∧
      renyiEntropy α (fun _ : Fin (2 ^ m) => uniformHeight (Fin (2 ^ m))) = m) ∧
    (1 / 2 < p → ∀ Q : Fin (2 ^ m) → ℝ,
      probability Q → totalVariationMass P Q ≤ radius → renyiEntropy α Q ≤ (m : ℝ) - 2) := by
  intro ε p w P
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hp : 0 ≤ p := by dsimp [p, rejectionFraction]; positivity
  have hp1 : p ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ r)).2
    simpa using (show (count : ℝ) ≤ (2 : ℝ) ^ r by exact_mod_cast hc)
  have hε' : ε ≤ 1 / 4 := by
    have hh : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
      have hh := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 2 ≤ 2 * k by omega)
      norm_num at hh ⊢
      exact hh
    exact inv_le_inv₀ (by norm_num : (0 : ℝ) < 4) hh
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have hw1 : w < 1 := by
    dsimp [w]
    nlinarith only [hε', hp1, mul_nonneg hε.le (sub_nonneg.mpr hp1)]
  refine ⟨flagMixture_probability _ hw0 hw1.le, flagMixture_full_support _ hw0 hw1, ?_, ?_⟩
  · intro tie
    change totalVariationMass (flagMixture (0 : Fin (2 ^ m)) w) (fun _ => _) ≤ ε ∧ _
    refine ⟨?_, renyi_uniform_bits hα.ne'⟩
    rw [flagMixture_variation _ hw0]
    have hnon : 0 ≤ uniformHeight (Fin (2 ^ m)) := by unfold uniformHeight; positivity
    have hwε : w ≤ ε := by
      dsimp [w]
      nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr tie)]
    exact (sub_le_self _ (mul_nonneg hw0 hnon)).trans hwε
  · intro hpLow Q hQ dist
    let gap := ((2 : ℝ) ^ r)⁻¹
    have hpStep : 1 / 2 + gap ≤ p := rejection_gap hr hpLow
    have hz := majority_atom_residue (0 : Fin (2 ^ m)) hε.le hpStep hw1.le hw0 hradius hQ dist
    have hs : ((2 : ℝ) ^ (r + 2 * k))⁻¹ ≤ Q 0 := by
      rw [pow_add, mul_inv_rev]
      exact hz
    have hpos : 0 < Q 0 := (show 0 < ((2 : ℝ) ^ (r + 2 * k))⁻¹ by positivity).trans_le hs
    have hinfo := log_information_at_atom Q 0 (r + 2 * k) hs
    exact (renyi_atom_upper hα hQ.1 _ hpos).trans
      ((mul_le_mul_of_nonneg_left hinfo (by positivity : 0 ≤ α / (α - 1))).trans pad)

theorem majority_flag_gap {r k m L : ℕ} {α : ℝ} (hr : 0 < r)
    (hα : 1 < α) (hL : α / (α - 1) ≤ (L : ℝ)) (pad : L * (r + 2 * k) ≤ m - 2)
    (count : ℕ) (hc : count ≤ 2 ^ r) (hm : 2 ≤ m) (hk : 0 < k)
    {radius : ℝ} (hradius : radius ≤ ((2 : ℝ) ^ (2 * k))⁻¹ * (1 + ((2 : ℝ) ^ r)⁻¹)) :
    let ε := ((2 : ℝ) ^ (2 * k))⁻¹
    let p := rejectionFraction r count
    let w := 2 * ε * p
    let P := flagMixture (0 : Fin (2 ^ m)) w
    probability P ∧ (∀ x, 0 < P x) ∧
    (p ≤ 1 / 2 →
      totalVariationMass P (fun _ => uniformHeight (Fin (2 ^ m))) ≤ ε ∧
      renyiEntropy α (fun _ : Fin (2 ^ m) => uniformHeight (Fin (2 ^ m))) = m) ∧
    (1 / 2 < p → ∀ Q : Fin (2 ^ m) → ℝ,
      probability Q → totalVariationMass P Q ≤ radius → renyiEntropy α Q ≤ (m : ℝ) - 2) := by
  have hpadded : (L : ℝ) * ((r + 2*k : ℕ) : ℝ) ≤ (m : ℝ) - 2 := by
    rw [← Nat.cast_sub hm]
    exact_mod_cast pad
  exact majority_flag_gap_real_budget hr hα
    ((mul_le_mul_of_nonneg_right hL (by positivity)).trans hpadded) count hc hm hk hradius

end
end SmoothEntropyRelease
