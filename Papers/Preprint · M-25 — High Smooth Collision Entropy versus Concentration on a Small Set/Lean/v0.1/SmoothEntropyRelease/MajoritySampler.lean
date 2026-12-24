import SmoothEntropyRelease.MajorityPadding
import SmoothEntropyRelease.PublicHash
import SmoothEntropyRelease.CountingQueries

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

def majorityRejectionCount {r : ℕ} (reject : Fin (2 ^ r) → Bool) : ℕ :=
  ((univ : Finset (Fin (2 ^ r))).filter fun x => reject x = true).card

theorem majorityRejectionCount_bound {r : ℕ} (reject : Fin (2 ^ r) → Bool) :
    majorityRejectionCount reject ≤ 2 ^ r := by
  unfold majorityRejectionCount
  exact card_filter_le _ _

/-- The all-zero trigger contributes exactly one of its seed strings.
The independent uniform and ignored coordinates give the precise
distinguished-atom mixture on the circuit's output labels. -/
theorem padded_majority_output_law {r k m pad : ℕ} (hk : 0 < k)
    (reject : Fin (2 ^ r) → Bool) :
    pushLaw (paddedMajorityOutput (k := k) (m := m) (pad := pad) reject)
      (fun _ => uniformHeight (MajoritySeeds r k m pad)) =
      flagMixture (0 : Fin (2 ^ m))
        (2 * ((2 : ℝ) ^ (2 * k))⁻¹ * rejectionFraction r (majorityRejectionCount reject)) := by
  let R : ℝ := 2 ^ r
  let T : ℝ := 2 ^ (2 * k - 1)
  let D : ℝ := 2 ^ m
  let I : ℝ := 2 ^ pad
  let c : ℝ := majorityRejectionCount reject
  let trigger (z : Fin (2 * k - 1) → Bool) := z = fun _ => false
  let fires (s : Fin (2 ^ r)) (z : Fin (2 * k - 1) → Bool) := reject s = true ∧ trigger z
  have hscope : (Fintype.card (MajoritySeeds r k m pad) : ℝ) = R * T * D * I := by
    simp [majority_seeds_card, R, T, D, I, pow_add, Nat.cast_pow]
  have hR : 0 < R := by dsimp [R]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hI : 0 < I := by dsimp [I]; positivity
  have triggers :
      (∑ s : Fin (2 ^ r), ∑ z : Fin (2 * k - 1) → Bool,
        if fires s z then (1 : ℝ) else 0) = c := by
    have each (s : Fin (2 ^ r)) :
        (∑ z : Fin (2 * k - 1) → Bool, if fires s z then (1 : ℝ) else 0) =
          if reject s then 1 else 0 := by
      cases hs : reject s <;> simp [fires, trigger, hs]
    simp_rw [each]
    simp only [c, majorityRejectionCount, card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  funext y
  let zMass : ℝ := if y = 0 then D else 0
  have inner (s : Fin (2 ^ r)) (z : Fin (2 * k - 1) → Bool) :
      (∑ u : Fin (2 ^ m), ∑ j : Fin pad → Bool,
        if paddedMajorityOutput reject (s, z, u, j) = y then (1 : ℝ) else 0) =
        I * (1 + (if fires s z then 1 else 0) * (zMass - 1)) := by
    by_cases h : fires s z
    · simp only [paddedMajorityOutput, show (reject s = true ∧ z = fun _ => false) from h, if_pos rfl,
        if_true, h, one_mul, add_sub_cancel_left]
      by_cases he : y = 0 <;> simp [zMass, he, I, D, eq_comm, Fintype.card_pi, Nat.cast_pow, mul_assoc]
    · have hn : ¬ (reject s = true ∧ z = fun _ => false) := h
      simp only [paddedMajorityOutput, if_neg hn, if_neg h, zero_mul, add_zero, mul_one]
      have s (u : Fin (2 ^ m)) :
          (∑ _j : Fin pad → Bool, if u = y then (1 : ℝ) else 0) =
            if u = y then I else 0 := by
        by_cases hu : u = y <;> simp [hu, I, Fintype.card_pi, Nat.cast_pow]
      simp [s]
  have total :
      (∑ s : MajoritySeeds r k m pad, if paddedMajorityOutput reject s = y then (1 : ℝ) else 0) =
        I * (R * T + c * (zMass - 1)) := by
    simp only [MajoritySeeds, Fintype.sum_prod_type, inner, ← mul_sum]
    congr 1
    simp only [sum_add_distrib, ← sum_mul, triggers, sum_const, card_univ, nsmul_eq_mul,
      Fintype.card_pi, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, mul_one, R, T]
    ring
  have htrig : 1 / T = 2 * ((2 : ℝ) ^ (2 * k))⁻¹ := by
    simpa [T, Fintype.card_pi, Nat.cast_pow] using majority_trigger_probability hk
  unfold pushLaw
  simp_rw [uniformHeight]
  have factor (x : MajoritySeeds r k m pad) :
      (if paddedMajorityOutput reject x = y then 1 / (Fintype.card (MajoritySeeds r k m pad) : ℝ) else 0) =
        (if paddedMajorityOutput reject x = y then 1 else 0) /
          (Fintype.card (MajoritySeeds r k m pad) : ℝ) := by split <;> simp
  simp_rw [factor, ← sum_div, total, hscope]
  simp only [flagMixture, ← htrig, rejectionFraction, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  change I * (R * T + c * (zMass - 1)) / (R * T * D * I) =
    (if y = 0 then (1 / T) * (c / R) else 0) + (1 - (1 / T) * (c / R)) * (1 / D)
  by_cases h : y = 0 <;> simp [zMass, h] <;> field_simp <;> ring

/-- Substitution of the actual padded sampler gives the two entropy
clauses at the advertised output threshold, simultaneously at both
low radii. -/
theorem padded_majority_sampler_gap {r L : ℕ} {α : ℝ} (hr : 0 < r) (hL : 2 ≤ L)
    (hα : 1 < α) (horder : α / (α - 1) ≤ (L : ℝ)) (reject : Fin (2 ^ r) → Bool) :
    let k := majorityExponent r L
    let N := majoritySeedLength r L
    let m := N / 2
    let pad := N - (r + (2 * k - 1) + m)
    let C := paddedMajorityOutput (k := k) (m := m) (pad := pad) reject
    let law := pushLaw C (fun _ => uniformHeight (MajoritySeeds r k m pad))
    let ε := ((N : ℝ) ^ 2)⁻¹
    let rPlus := ε * (1 + ((2 : ℝ) ^ ⌈Real.sqrt N⌉₊)⁻¹)
    let p := rejectionFraction r (majorityRejectionCount reject)
    probability law ∧ (∀ x, 0 < law x) ∧
      (p ≤ 1 / 2 → totalVariationMass law (fun _ => uniformHeight (Fin (2 ^ m))) ≤ ε ∧
        renyiEntropy α (fun _ : Fin (2 ^ m) => uniformHeight (Fin (2 ^ m))) = m) ∧
      (1 / 2 < p → ∀ Q : Fin (2 ^ m) → ℝ, probability Q →
        (totalVariationMass law Q ≤ ε ∨ totalVariationMass law Q ≤ rPlus) →
        renyiEntropy α Q ≤ (m : ℝ) - 2) := by
  intro k N m pad C law ε rPlus p
  have hk : 0 < k := by
    have h := (majority_padding hr hL).1
    change 4 ≤ k at h
    omega
  have hp : (N : ℝ) ^ 2 = (2 : ℝ) ^ (2 * k) := by
    change (((2 ^ k : ℕ) : ℝ) ^ 2) = _
    push_cast
    rw [← pow_mul, Nat.mul_comm]
  have law_eq : law = flagMixture (0 : Fin (2 ^ m)) (2 * ε * p) := by
    change pushLaw C _ = _
    rw [show C = paddedMajorityOutput reject from rfl, padded_majority_output_law hk]
    simp [ε, p, hp]
  have hε : ε ≤ rPlus := by
    have h₁ : 0 ≤ ε := by dsimp [ε]; positivity
    have h₂ : (1 : ℝ) ≤ 1 + ((2 : ℝ) ^ ⌈Real.sqrt N⌉₊)⁻¹ := by positivity
    simpa [rPlus] using mul_le_mul_of_nonneg_left h₂ h₁
  rw [law_eq]
  obtain ⟨hn, hs, high, low⟩ := padded_majority_gap hr hL hα horder
    (majorityRejectionCount reject) (majorityRejectionCount_bound reject)
  refine ⟨hn, hs, high, ?_⟩
  intro hl Q hQ hdist
  exact low hl Q hQ (hdist.elim (fun h => h.trans hε) id)

end
end SmoothEntropyRelease
