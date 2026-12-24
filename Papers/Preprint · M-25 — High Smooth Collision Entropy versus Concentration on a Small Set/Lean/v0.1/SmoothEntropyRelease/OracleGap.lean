import SmoothEntropyRelease.MarkedEstimator

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section
open scoped Classical

variable {X Z : Type*} [Fintype X] [Fintype Z]

def averagedMarkError (R : Z → ℝ) (p u γ : ℝ) (estimate : Z → ℝ) : ℝ :=
  ∑ z, R z * markError p u (decide (u / γ ≤ estimate z))

def badCoins (R : Z → ℝ) (p γ : ℝ) (estimate : Z → ℝ) : ℝ :=
  ∑ z, if p / γ ≤ estimate z ∧ estimate z ≤ γ * p then 0 else R z

theorem averaged_mark_lower (R : Z → ℝ) (estimate : Z → ℝ)
    {p u γ β : ℝ} (hR : ∀ z, 0 ≤ R z) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hγ : 1 ≤ γ)
    (bad : badCoins R p γ estimate ≤ β) :
    -β ≤ averagedMarkError R p u γ estimate := by
  have hb : -(badCoins R p γ estimate) ≤ averagedMarkError R p u γ estimate := by
    unfold badCoins averagedMarkError
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro z _
    by_cases good : p / γ ≤ estimate z ∧ estimate z ≤ γ * p
    · simp only [if_pos good, neg_zero]
      exact mul_nonneg (hR z) (markError_good hp hγ good.1 good.2).1
    · simp only [if_neg good]
      have h := mul_le_mul_of_nonneg_left
        (markError_absolute hp hp1 hu hu1 (decide (u / γ ≤ estimate z))).1 (hR z)
      simpa using h
  exact (neg_le_neg bad).trans hb

theorem averaged_mark_upper_near (R : Z → ℝ) (estimate : Z → ℝ)
    {p u w γ β : ℝ} (hR : ∀ z, 0 ≤ R z) (hRsum : ∑ z, R z = 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hw : 0 ≤ w) (hγ : 1 ≤ γ) (near : u ≤ γ * w)
    (bad : badCoins R p γ estimate ≤ β) :
    averagedMarkError R p u γ estimate ≤ (γ ^ 2 * (γ ^ 2 - 1) ^ 2) *
      (min p w) ^ 2 + β := by
  let E := (γ ^ 2 * (γ ^ 2 - 1) ^ 2) * (min p w) ^ 2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hb :
      averagedMarkError R p u γ estimate ≤ E + badCoins R p γ estimate := by
    calc
      _ ≤ ∑ z, R z * E + (if p / γ ≤ estimate z ∧ estimate z ≤ γ * p then 0 else R z) := by
        apply sum_le_sum
        intro z _
        by_cases good : p / γ ≤ estimate z ∧ estimate z ≤ γ * p
        · rw [if_pos good, add_zero]
          exact mul_le_mul_of_nonneg_left
            (near_height_mark_error hp hw hγ near good.1 good.2).2 (hR z)
        · rw [if_neg good]
          have h₁ := mul_le_mul_of_nonneg_left
            (markError_absolute hp hp1 hu hu1 (decide (u / γ ≤ estimate z))).2 (hR z)
          have h₂ := mul_nonneg (hR z) hE
          linarith only [h₁, h₂]
      _ = _ := by rw [sum_add_distrib, ← sum_mul, hRsum, one_mul, badCoins]
  exact hb.trans (add_le_add_left bad _)

def oracleDual (p : X → ℝ) (ρ u γ : ℝ) (R : Z → ℝ) (estimate : X → Z → ℝ) : ℝ :=
  trimDual p ρ u - ∑ x, averagedMarkError R (p x) u γ (estimate x)

/-- Above and below bounds for the expected marked-estimator objective,
with the bad-coin contribution charged once per label. -/
theorem oracleDual_bounds (p : X → ℝ) (R : Z → ℝ) (estimate : X → Z → ℝ)
    {ρ u γ β : ℝ} (hR : ∀ z, 0 ≤ R z) (hRsum : ∑ z, R z = 1)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hγ : 1 ≤ γ)
    (bad : ∀ x, badCoins R (p x) γ (estimate x) ≤ β) :
    oracleDual p ρ u γ R estimate ≤ trimDual p ρ u + (Fintype.card X : ℝ) * β ∧
    ∀ w, 0 ≤ w → w ≤ u → u ≤ γ * w → excess p w = ρ →
      (1 - (γ - 1) ^ 2 - γ ^ 2 * (γ ^ 2 - 1) ^ 2) * collisionMass (trimmedAt p w) -
        (Fintype.card X : ℝ) * β ≤ oracleDual p ρ u γ R estimate := by
  have hlow : (∑ _x : X, -β) ≤ ∑ x, averagedMarkError R (p x) u γ (estimate x) :=
    sum_le_sum fun x _ => averaged_mark_lower R (estimate x) hR (hp x) (hp1 x) hu hu1 hγ (bad x)
  simp only [sum_const, card_univ, nsmul_eq_mul] at hlow
  constructor
  · unfold oracleDual
    linarith only [hlow]
  · intro w hw hwu near hE
    have hhigh :
        (∑ x, averagedMarkError R (p x) u γ (estimate x)) ≤
          ∑ x, (γ ^ 2 * (γ ^ 2 - 1) ^ 2) * (min (p x) w) ^ 2 + β :=
      sum_le_sum fun x _ => averaged_mark_upper_near R (estimate x) hR hRsum
        (hp x) (hp1 x) hu hu1 hw hγ near (bad x)
    have hgap := trimDual_gap p hE hw hwu hγ near
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hhigh
    change _ ≤ (γ ^ 2 * (γ ^ 2 - 1) ^ 2) * collisionMass (trimmedAt p w) +
      (Fintype.card X : ℝ) * β at hhigh
    unfold oracleDual
    nlinarith only [hhigh, hgap]

private theorem geo_height_decreasing (k : ℕ) :
    (8 / 9 : ℝ) ^ (k + 1) ≤ (8 / 9 : ℝ) ^ k := by
  rw [pow_succ]
  exact mul_le_of_le_one_right (by positivity) (by norm_num)

/-- If a finite height grid reaches below the optimum, it includes a
height at most 9/8 times the optimum but no smaller than it. -/
theorem geometric_height_witness {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (h : ∃ k : ℕ, (8 / 9 : ℝ) ^ k ≤ w) :
    ∃ k : ℕ, w ≤ (8 / 9 : ℝ) ^ k ∧ (8 / 9 : ℝ) ^ k ≤ (9 / 8 : ℝ) * w := by
  let k := Nat.find h
  have hk : (8 / 9 : ℝ) ^ k ≤ w := Nat.find_spec h
  by_cases hz : k = 0
  · rw [hz, pow_zero] at hk
    exact ⟨0, by simpa using hw1, by simp; linarith⟩
  let j := k - 1
  have hj : j + 1 = k := by dsimp [j]; omega
  have hlt : w < (8 / 9 : ℝ) ^ j := by
    by_contra! hn
    have hmin : k ≤ j := Nat.find_min' h hn
    omega
  refine ⟨j, hlt.le, ?_⟩
  rw [← hj, pow_succ] at hk
  linarith

end
end SmoothEntropyRelease
