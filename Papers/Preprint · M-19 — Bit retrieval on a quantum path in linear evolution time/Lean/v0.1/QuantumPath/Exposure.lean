import Mathlib

namespace QuantumPath

open scoped BigOperators
open Classical

/-- The probability of a distant read is bounded by the integrated absolute
displacements, even when later waits depend on earlier measurements. -/
theorem abs_displacement_le_sum (position : ℕ → ℝ) (k : ℕ) :
    |position k - position 0| ≤
      ∑ j ∈ Finset.range k, |position (j + 1) - position j| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    calc
      |position (k + 1) - position 0| =
          |(position k - position 0) + (position (k + 1) - position k)| := by
        congr 1 <;> ring
      _ ≤ |position k - position 0| + |position (k + 1) - position k| :=
        abs_add_le _ _
      _ ≤ _ := add_le_add ih le_rfl

/-- Finite-history summation in `lem:exposure`. Inactive rounds are
represented by keeping the position fixed and charging zero wait. The
per-round hypothesis is the displacement inequality after conditioning on
the actual wait and then averaging. -/
theorem exposure_le_cost {Ω : Type} [Fintype Ω] (p : Ω → ℝ)
    (position wait : Ω → ℕ → ℝ) (K : ℕ) (a r : ℝ)
    (hr : 0 < r)
    (p_nonneg : ∀ ω, 0 ≤ p ω) (p_mass : ∑ ω, p ω = 1)
    (step : ∀ j < K,
      (∑ ω, p ω * |position ω (j + 1) - position ω j|) ≤
        a * ∑ ω, p ω * wait ω j) :
    (∑ ω, if ∃ k ≤ K, r ≤ |position ω k - position ω 0| then p ω else 0) ≤
      min 1 (a * (∑ ω, p ω * ∑ j ∈ Finset.range K, wait ω j) / r) := by
  classical
  let exposed (ω : Ω) : Prop := ∃ k ≤ K, r ≤ |position ω k - position ω 0|
  let mass : ℝ := ∑ ω, if exposed ω then p ω else 0
  change mass ≤ _
  apply le_min
  · rw [← p_mass]
    exact Finset.sum_le_sum fun ω _ => by
      by_cases h : exposed ω <;> simp [h, p_nonneg ω]
  · apply (le_div_iff₀ hr).2
    have pathThrough (ω : Ω) :
        (if exposed ω then p ω * r else 0) ≤
          p ω * ∑ j ∈ Finset.range K, |position ω (j + 1) - position ω j| := by
      by_cases h : exposed ω
      · obtain ⟨k, hk, reach⟩ := h
        have mono :
            (∑ j ∈ Finset.range k, |position ω (j + 1) - position ω j|) ≤
              ∑ j ∈ Finset.range K, |position ω (j + 1) - position ω j| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
            (fun j _ _ => abs_nonneg _)
        rw [if_pos (show exposed ω from ⟨k, hk, reach⟩)]
        exact mul_le_mul_of_nonneg_left
          ((reach.trans (abs_displacement_le_sum (position ω) k)).trans mono) (p_nonneg ω)
      · rw [if_neg h]
        exact mul_nonneg (p_nonneg ω) (Finset.sum_nonneg fun j _ => abs_nonneg _)
    calc
      mass * r = ∑ ω, if exposed ω then p ω * r else 0 := by
        unfold mass
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro ω _
        by_cases h : exposed ω <;> simp [h]
      _ ≤ ∑ ω, p ω * ∑ j ∈ Finset.range K, |position ω (j + 1) - position ω j| :=
        Finset.sum_le_sum fun ω _ => pathThrough ω
      _ = ∑ j ∈ Finset.range K, ∑ ω, p ω * |position ω (j + 1) - position ω j| := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ ∑ j ∈ Finset.range K, a * ∑ ω, p ω * wait ω j :=
        Finset.sum_le_sum fun j hj => step j (Finset.mem_range.mp hj)
      _ = a * (∑ j ∈ Finset.range K, ∑ ω, p ω * wait ω j) := by
        rw [Finset.mul_sum]
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]

end QuantumPath
