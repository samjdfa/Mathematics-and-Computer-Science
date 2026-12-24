import SmoothEntropyRelease.MajorityReduction

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

private theorem natural_lt_power_two (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

def majorityBase (r L : ℕ) : ℕ := 32 * L * (r + 1)

def majorityExponent (r L : ℕ) : ℕ :=
  Nat.find (show ∃ k : ℕ, majorityBase r L ^ 2 ≤ 2 ^ k from
    ⟨majorityBase r L ^ 2, (natural_lt_power_two _).le⟩)

def majoritySeedLength (r L : ℕ) : ℕ := 2 ^ majorityExponent r L

private theorem square_le_power_two {k : ℕ} (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 4 + j := ⟨k - 4, by omega⟩
  induction j with
  | zero => decide
  | succ j ih =>
      have h : (4 + (j + 1)) ^ 2 ≤ 2 * (4 + j) ^ 2 := by nlinarith
      have he : 4 + (j + 1) = (4 + j) + 1 := by omega
      rw [he, pow_succ]
      exact h.trans (by omega)

/-- Exact integer padding and space for the source, trigger, uniform
output, and ignored wires. The entropy budget uses the same N and k
as the actual choice of the least eligible power of two. -/
theorem majority_padding {r L : ℕ} (hr : 0 < r) (hL : 2 ≤ L) :
    let k := majorityExponent r L
    let N := majoritySeedLength r L
    let m := N / 2
    4 ≤ k ∧ majorityBase r L ^ 2 ≤ N ∧ N < 2 * majorityBase r L ^ 2 ∧
      k ^ 2 ≤ N ∧ r ^ 2 ≤ N ∧ m * 2 = N ∧ 2 ≤ m ∧
      L * (r + 2 * k) ≤ m - 2 ∧ r + (2 * k - 1) + m < N := by
  intro k N m
  have hpow : N = 2 ^ k := rfl
  let B := majorityBase r L
  have hlo : B ^ 2 ≤ N := Nat.find_spec _
  have hB : 64 ≤ B := by
    dsimp [B, majorityBase]
    calc
      64 = 32 * 2 * 1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 32 hL) (by omega)
  have hN : 4096 ≤ N := (pow_le_pow_left' hB 2).trans hlo
  have hk : 4 ≤ k := by
    by_contra! he
    interval_cases k <;> norm_num at hpow <;> omega
  have hhigh : N < 2 * B ^ 2 := by
    let j := k - 1
    have hj : j + 1 = k := by omega
    have hsmall : 2 ^ j < B ^ 2 := by
      by_contra! hn
      have hmin : k ≤ j := Nat.find_min' _ hn
      omega
    rw [hpow, ← hj, pow_succ]
    omega
  have hsquare : k ^ 2 ≤ N := by rw [hpow]; exact square_le_power_two hk
  have hrB : r ≤ B := by
    dsimp [B, majorityBase]
    have h := Nat.mul_le_mul (show 1 ≤ 32 * L by omega) (show r ≤ r + 1 by omega)
    simpa using h
  have hrs := (pow_le_pow_left' hrB 2).trans hlo
  have hhalf : m * 2 = N := by
    have he : k = (k - 1) + 1 := by omega
    have hp : N = 2 ^ (k - 1) * 2 := by conv_lhs => rw [hpow, he, pow_succ]
    change N / 2 * 2 = N
    rw [hp, Nat.mul_div_cancel_right _ (by decide : 0 < 2)]
  have hmr : 2 ≤ m := by omega
  have hBr : 32 * (L * r) ≤ B := by
    dsimp [B, majorityBase]
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hB32 : 32 * L ≤ B := by
    dsimp [B, majorityBase]
    simpa using Nat.mul_le_mul_left (32 * L) (show 1 ≤ r + 1 by omega)
  have hBN : B ≤ N := (by nlinarith : B ≤ B ^ 2).trans hlo
  have hkB : B * k ≤ N := by nlinarith [sq_nonneg ((B : ℤ) - (k : ℤ))]
  have hkL : 32 * (L * k) ≤ N := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right k hB32).trans hkB
  have hpad : L * (r + 2 * k) ≤ m - 2 := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm L 2, Nat.mul_assoc]
    omega
  have hfit : r + (2 * k - 1) + m < N := by
    have he : r + 2 * k ≤ L * (r + 2 * k) :=
      (Nat.one_mul _).symm ▸ Nat.mul_le_mul_right _ (show 1 ≤ L by omega)
    omega
  exact ⟨hk, hlo, hhigh, hsquare, hrs, hhalf, hmr, hpad, hfit⟩

abbrev MajoritySeeds (r k m pad : ℕ) :=
  Fin (2 ^ r) × (Fin (2 * k - 1) → Bool) × Fin (2 ^ m) × (Fin pad → Bool)

def paddedMajorityOutput {r k m pad : ℕ} (reject : Fin (2 ^ r) → Bool)
    (seed : MajoritySeeds r k m pad) : Fin (2 ^ m) :=
  if reject seed.1 = true ∧ seed.2.1 = fun _ => false then 0 else seed.2.2.1

theorem majority_seeds_card {r k m pad : ℕ} :
    Fintype.card (MajoritySeeds r k m pad) = 2 ^ (r + (2 * k - 1) + m + pad) := by
  simp [MajoritySeeds, Fintype.card_pi, pow_add, Nat.mul_assoc]

theorem majority_trigger_probability {k : ℕ} (hk : 0 < k) :
    (1 : ℝ) / (Fintype.card (Fin (2 * k - 1) → Bool) : ℝ) = 2 * ((2 : ℝ) ^ (2 * k))⁻¹ := by
  have h : 2 * k = (2 * k - 1) + 1 := by omega
  simp only [Fintype.card_pi, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  conv_rhs => rw [h, pow_succ]
  field_simp

theorem majority_exact_seed_width {r L : ℕ} (hr : 0 < r) (hL : 2 ≤ L) :
    let k := majorityExponent r L
    let N := majoritySeedLength r L
    let m := N / 2
    let pad := N - (r + (2 * k - 1) + m)
    Nonempty (MajoritySeeds r k m pad ≃ Fin (2 ^ N)) := by
  intro k N m pad
  obtain ⟨_, _, _, _, _, _, _, _, hfit⟩ := majority_padding hr hL
  have hcard : Fintype.card (MajoritySeeds r k m pad) = 2 ^ N := by
    rw [majority_seeds_card]
    have he : r + (2 * k - 1) + m + pad = N := by dsimp [pad]; omega
    rw [he]
  exact ⟨(Fintype.equivFin _).trans (finCongr hcard)⟩

theorem majority_padded_gap {r L : ℕ} {α : ℝ} (hr : 0 < r)
    (hL : 2 ≤ L) (hα : 1 < α) (horder : α / (α - 1) ≤ (L : ℝ))
    (count : ℕ) (hc : count ≤ 2 ^ r) :
    let k := majorityExponent r L
    let N := majoritySeedLength r L
    let m := N / 2
    let ε := ((N : ℝ) ^ 2)⁻¹
    let radius := ε * (1 + ((2 : ℝ) ^ ⌈Real.sqrt N⌉₊)⁻¹)
    let p := rejectionFraction r count
    let P := flagMixture (0 : Fin (2 ^ m)) (2 * ε * p)
    probability P ∧ (∀ x, 0 < P x) ∧
      (p ≤ 1 / 2 → totalVariationMass P (fun _ => uniformHeight (Fin (2 ^ m))) ≤ ε ∧
        renyiEntropy α (fun _ : Fin (2 ^ m) => uniformHeight (Fin (2 ^ m))) = m) ∧
      (1 / 2 < p → ∀ Q : Fin (2 ^ m) → ℝ, probability Q →
        totalVariationMass P Q ≤ radius → renyiEntropy α Q ≤ (m : ℝ) - 2) := by
  intro k N m ε radius p P
  obtain ⟨hk, _, _, _, hrs, _, hm, hpad, _⟩ := majority_padding hr hL
  have hpow : ((N : ℝ) ^ 2) = (2 : ℝ) ^ (2 * k) := by
    change (((2 ^ k : ℕ) : ℝ) ^ 2) = _
    push_cast
    rw [← pow_mul, Nat.mul_comm]
  have hrN : (r : ℝ) ≤ Real.sqrt N := by
    have hsq : (r : ℝ) ^ 2 ≤ N := by exact_mod_cast hrs
    calc
      (r : ℝ) = Real.sqrt ((r : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hsq
  have hrceil : r ≤ ⌈Real.sqrt N⌉₊ := (Nat.le_ceil_iff (by positivity)).2 hrN
  have hrad : radius ≤ ((2 : ℝ) ^ (2 * k))⁻¹ * (1 + ((2 : ℝ) ^ r)⁻¹) := by
    dsimp [radius, ε]
    rw [hpow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add_left
    exact inv_le_inv₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hrceil)
  have h := majority_flag_gap (show 0 < r from hr) hα horder hpad count hc hm (show 0 < k by omega) hrad
  simpa [ε, P, p, hpow] using h

end
end SmoothEntropyRelease
