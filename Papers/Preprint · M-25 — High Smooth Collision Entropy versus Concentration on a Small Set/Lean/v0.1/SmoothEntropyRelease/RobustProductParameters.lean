import SmoothEntropyRelease.RobustProductWindow
import SmoothEntropyRelease.LeakageSchedules
import SmoothEntropyRelease.CountingQueries

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

def robustBlockWidth (q ℓ : ℕ) : ℕ := max 16 (max q ℓ)
def robustLog (q ℓ : ℕ) : ℕ := ceilingSeedLog (2 * robustBlockWidth q ℓ)
def robustCopies (q ℓ : ℕ) : ℕ := 1024 * robustBlockWidth q ℓ ^ 2 * robustLog q ℓ
def robustSeedLength (q ℓ : ℕ) : ℕ := 2 * robustCopies q ℓ * robustBlockWidth q ℓ
def robustSelectorLength (q ℓ : ℕ) : ℕ := ceilingSeedLog (8 * robustSeedLength q ℓ ^ 2)

private theorem robust_pow_above (u : ℕ) : u < 2 ^ u := by
  induction u with
  | zero => decide
  | succ u ih => rw [pow_succ]; omega

private theorem ceiling_power_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ≤ (2 : ℝ) ^ ceilingSeedLog n ∧ (2 : ℝ) ^ ceilingSeedLog n < 2 * (n : ℝ) := by
  let b := ceilingSeedLog n
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl0 : 0 ≤ Real.logb 2 (n : ℝ) := div_nonneg (Real.log_nonneg hn') hln.le
  have hlo : Real.logb 2 (n : ℝ) ≤ (b : ℝ) := Nat.le_ceil _
  have hhi : (b : ℝ) < Real.logb 2 (n : ℝ) + 1 := Nat.ceil_lt_add_one hl0
  constructor
  · apply (Real.log_le_log_iff hn0 (by positivity)).1
    rw [Real.log_pow]
    exact (div_le_iff₀ hln).1 hlo
  · apply (Real.log_lt_log_iff (by positivity) (by positivity)).1
    rw [Real.log_pow, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0.ne']
    have hh : (b : ℝ) - 1 < Real.log (n : ℝ) / Real.log 2 := by
      change (b : ℝ) < Real.log (n : ℝ) / Real.log 2 + 1 at hhi
      linarith
    have h' := (lt_div_iff₀ hln).1 hh
    linarith

/-- All constants use the final padded seed length. In particular,
the selector fits in its reserved block and the exceptional tails
are at most one fourth of the actual inverse-square radius. -/
theorem robust_product_padding (q ℓ : ℕ) :
    let s := robustBlockWidth q ℓ
    let u := robustLog q ℓ
    let r := robustCopies q ℓ
    let N := robustSeedLength q ℓ
    let b := robustSelectorLength q ℓ
    let ε := ((N : ℝ) ^ 2)⁻¹
    let θ := ((2 : ℝ) ^ b)⁻¹
    q ≤ s ∧ ℓ ≤ s ∧ 5 ≤ u ∧ 8 ≤ r ∧ 0 < N ∧
      r * ℓ ≤ N / 2 ∧ b ≤ r * s ∧
      ε / 16 < θ ∧ θ ≤ ε / 8 ∧
      Real.exp (-(r : ℝ) / (32 * (s : ℝ) ^ 2)) ≤ ε / 4 ∧
      2 + 4 * Real.logb 2 (N : ℝ) ≤ (r : ℝ) / 8 := by
  intro s u r N b ε θ
  have hqs : q ≤ s := (le_max_left q ℓ).trans (le_max_right _ _)
  have hℓ : ℓ ≤ s := (le_max_right q ℓ).trans (le_max_right _ _)
  have h16 : 16 ≤ s := le_max_left _ _
  have hs0 : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hs1 : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hsbits : 2 * (s : ℝ) ≤ (2 : ℝ) ^ u := by
    have h := (ceiling_power_bounds (show 1 ≤ 2 * s by omega)).1
    simpa [u, robustLog, s] using h
  have hu : 5 ≤ u := by
    by_contra! h
    have hg : (2 : ℝ) ^ u ≤ 2 ^ (4 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hs : (16 : ℝ) ≤ s := by exact_mod_cast h16
    norm_num at hg
    linarith
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hrEq : r = 1024 * s ^ 2 * u := rfl
  have hNEq : N = 2 * r * s := rfl
  have hr : 8 ≤ r := by rw [hrEq]; nlinarith
  have hN : 0 < N := by rw [hNEq]; positivity
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln1 : Real.log 2 ≤ 1 := by
    simpa using Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hslog : Real.log (s : ℝ) ≤ ((u : ℝ) - 1) * Real.log 2 := by
    have h := Real.log_le_log (show 0 < 2 * (s : ℝ) by positivity) hsbits
    rw [Real.log_mul (by norm_num) hs0.ne', Real.log_pow] at h
    linarith
  have hulog : Real.log (u : ℝ) ≤ (u : ℝ) * Real.log 2 := by
    have h := Real.log_le_log hu0 (show (u : ℝ) ≤ (2 : ℝ) ^ u by exact_mod_cast (robust_pow_above u).le)
    rwa [Real.log_pow] at h
  have logN : Real.log (N : ℝ) ≤ 7 * (u : ℝ) * Real.log 2 := by
    have castN : (N : ℝ) = (2 : ℝ) ^ (11 : ℕ) * (s : ℝ) ^ 3 * (u : ℝ) := by
      rw [hNEq, hrEq]
      push_cast
      norm_num
      ring
    rw [castN, Real.log_mul (by positivity) hu0.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    have hu' : (5 : ℝ) ≤ u := by exact_mod_cast hu
    have hslack : (4 * (u : ℝ) + 8) * Real.log 2 ≤ 7 * (u : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hln.le
    linarith only [hslog, hulog, hslack]
  have hlogb : Real.logb 2 (N : ℝ) ≤ 7 * (u : ℝ) := (div_le_iff₀ hln).2 logN
  have hsel : b ≤ 3 + 14 * u := by
    apply (Nat.ceil_le).2
    have he : ((8 * N ^ 2 : ℕ) : ℝ) = 8 * (N : ℝ) ^ 2 := by push_cast; ring
    change Real.logb 2 (((8 * N ^ 2 : ℕ) : ℝ)) ≤ ((3 + 14 * u : ℕ) : ℝ)
    rw [he]
    unfold Real.logb
    apply (div_le_iff₀ hln).2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num,
      Real.log_pow]
    push_cast
    linarith only [logN]
  have hfit : b ≤ r * s := by rw [hrEq]; nlinarith
  have hR : (r : ℝ) = 1024 * (s : ℝ) ^ 2 * (u : ℝ) := by exact_mod_cast hrEq
  have htail : Real.exp (-(r : ℝ) / (32 * (s : ℝ) ^ 2)) ≤ ε / 4 := by
    have he : -(r : ℝ) / (32 * (s : ℝ) ^ 2) = -32 * u := by rw [hR]; field_simp; ring
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hl : 2 * Real.log (N : ℝ) + Real.log 4 ≤ 32 * (u : ℝ) := by
      rw [hlog4]
      have h := mul_le_mul_of_nonneg_left hln1 (show 0 ≤ 14 * (u : ℝ) + 2 by positivity)
      linarith
    rw [he]
    calc
      _ ≤ Real.exp (-(2 * Real.log (N : ℝ) + Real.log 4)) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by
        rw [Real.exp_neg, Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity),
          Real.exp_log (by norm_num)]
        dsimp [ε]
        ring
  have hN1 : 1 ≤ 8 * N ^ 2 := by positivity
  obtain ⟨hθlo, hθhi⟩ := ceiling_power_bounds hN1
  change (((8 * N ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ b) at hθlo
  change ((2 : ℝ) ^ b < 2 * ((8 * N ^ 2 : ℕ) : ℝ)) at hθhi
  push_cast at hθlo hθhi
  have hθ₁ : ε / 16 < θ := by
    have h := inv_lt_inv₀ (by positivity : 0 < (2 : ℝ) ^ b) hθhi
    dsimp [ε, θ]
    convert h using 1
    field_simp
    ring
  have hθ₂ : θ ≤ ε / 8 := by
    have h := inv_le_inv₀ (by positivity : 0 < 8 * (N : ℝ) ^ 2) hθlo
    dsimp [ε, θ]
    convert h using 1
    field_simp
    ring
  have hlog : 2 + 4 * Real.logb 2 (N : ℝ) ≤ (r : ℝ) / 8 := by
    rw [hR]
    have hs : (16 : ℝ) ≤ s := by exact_mod_cast h16
    have hu' : (5 : ℝ) ≤ u := by exact_mod_cast hu
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (s : ℝ) ^ 2 by nlinarith) hu0.le
    linarith
  have hout : r * ℓ ≤ N / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
    rw [hNEq, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ hℓ
  exact ⟨hqs, hℓ, hu, hr, hN, hout, hfit, hθ₁, hθ₂, htail, hlog⟩

end
end SmoothEntropyRelease
