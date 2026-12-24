import Mathlib

namespace QuantumPath

open scoped BigOperators

/-- The nominal policy in `eq:policy`, extended by a zero wait at the
absorbing target. -/
noncomputable def nominalWait (a : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0 else if d ≤ 15 then 1 / (64 * a) else (d : ℝ) / (4 * a)

theorem nominalWait_le (a : ℝ) (ha : 0 < a) (d : ℕ) :
    nominalWait a d ≤ (d : ℝ) / (4 * a) := by
  by_cases hd : d = 0
  · simp [nominalWait, hd]
  · by_cases near : d ≤ 15
    · simp only [nominalWait, if_neg hd, if_pos near]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have positiveNat : 1 ≤ d := by omega
      have positiveD : (1 : ℝ) ≤ d := by exact_mod_cast positiveNat
      nlinarith only [ha, mul_le_mul_of_nonneg_right positiveD ha.le]
    · simp [nominalWait, hd, near]

theorem nominalWait_le_sqrt (a : ℝ) (ha : 0 < a) {d N : ℕ} (h : d ≤ N) :
    nominalWait a d ≤ (Real.sqrt N / (4 * a)) * Real.sqrt d := by
  have cast : (d : ℝ) ≤ N := by exact_mod_cast h
  have hroot := Real.sqrt_le_sqrt cast
  have hmul := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg (d : ℝ))
  rw [Real.mul_self_sqrt (by positivity : 0 ≤ (d : ℝ))] at hmul
  calc
    _ ≤ (d : ℝ) / (4 * a) := nominalWait_le a ha d
    _ ≤ (Real.sqrt N * Real.sqrt d) / (4 * a) :=
      div_le_div_of_nonneg_right hmul (by positivity)
    _ = _ := by ring

/-- The two iterated-expectation bounds in `eq:tailM` once the
one-measurement contraction has been established. The tail variable
is bounded by the mean potential because positive distances are integers. -/
theorem geometric_potential (rho : ℝ) (nonneg : 0 ≤ rho)
    (potential tail : ℕ → ℝ)
    (step : ∀ j, potential (j + 1) ≤ rho * potential j)
    (tail_le : ∀ j, tail j ≤ potential j) (k : ℕ) :
    potential k ≤ rho ^ k * potential 0 ∧ tail k ≤ rho ^ k * potential 0 := by
  have bound : potential k ≤ rho ^ k * potential 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ ≤ rho * potential k := step k
        _ ≤ rho * (rho ^ k * potential 0) := mul_le_mul_of_nonneg_left ih nonneg
        _ = _ := by rw [pow_succ'] <;> ring
  exact ⟨bound, (tail_le k).trans bound⟩

/-- Finite-horizon form of `eq:meanmain`. Telescoping the expected
potential losses pays for every wait and bounds all partial sums by the
same constant, which is needed for the nonnegative infinite sum. -/
theorem truncated_mean_time (a alpha : ℝ) (ha : 0 < a) (hα : 0 < alpha)
    (N : ℕ) (d : ℕ → ℝ) (K : ℕ)
    (hN : ∀ j, 0 ≤ d j)
    (step : ∀ j, d (j + 1) ≤ (1 - alpha) * d j)
    (wait : ℕ → ℝ)
    (charge : ∀ j, wait j ≤ (Real.sqrt N / (4 * a)) * d j) :
    (∑ j ∈ Finset.range K, wait j) ≤ Real.sqrt N * d 0 / (4 * a * alpha) := by
  let c := Real.sqrt N / (4 * a)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have budget (k : ℕ) :
      alpha * (∑ j ∈ Finset.range k, wait j) + c * d k ≤ c * d 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, add_assoc]
      have pay : alpha * wait k + c * d (k + 1) ≤ c * d k := by
        calc
          _ ≤ alpha * (c * d k) + c * ((1 - alpha) * d k) :=
            add_le_add (mul_le_mul_of_nonneg_left (charge k) hα.le)
              (mul_le_mul_of_nonneg_left (step k) hc)
          _ = _ := by ring
      exact (add_le_add_left pay _).trans ih
  have scaled : alpha * (∑ j ∈ Finset.range K, wait j) ≤ c * d 0 := by
    have remain := mul_nonneg hc (hN K)
    linarith only [budget K, remain]
  have result : (∑ j ∈ Finset.range K, wait j) ≤ (c * d 0) / alpha :=
    (le_div_iff₀ hα).2 (by simpa only [mul_comm] using scaled)
  calc
    _ ≤ (c * d 0) / alpha := result
    _ = _ := by
      dsimp [c]
      field_simp [ne_of_gt ha, ne_of_gt hα] <;> ring

end QuantumPath
