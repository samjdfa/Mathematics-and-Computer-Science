import QuantumPath.Propagation

namespace QuantumPath

open scoped BigOperators
open Set

/-- Entrywise exponential conjugation by position. -/
noncomputable def positionWeight {N : ℕ} (θ : ℝ) (u v : Site N) : ℂ :=
  (Real.exp (θ * ((u.val : ℝ) - (v.val : ℝ))) : ℂ)

theorem positionWeight_comp {N : ℕ} (θ : ℝ) (u v w : Site N) :
    positionWeight θ u v * positionWeight θ v w = positionWeight θ u w := by
  unfold positionWeight
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2 <;> ring

noncomputable def weightedGenerator (N : ℕ) (θ : ℝ) : Matrix (Site N) (Site N) ℂ :=
  fun u v => positionWeight θ u v * generator N u v

/-- The exponential weight telescopes along each path of length k.
The proof works directly on powers and includes k=0. -/
theorem weightedGenerator_pow (N : ℕ) (θ : ℝ) (k : ℕ) (u v : Site N) :
    (weightedGenerator N θ ^ k) u v = positionWeight θ u v * (generator N ^ k) u v := by
  classical
  induction k generalizing u v with
  | zero =>
    by_cases eq : u = v
    · subst v
      simp [positionWeight]
    · simp [Matrix.one_apply, eq]
  | succ k ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [ih, weightedGenerator]
    calc
      _ = (positionWeight θ u w * positionWeight θ w v) *
          (generator N u w * (generator N ^ k) w v) := by ring
      _ = _ := by rw [positionWeight_comp]

noncomputable def amplitudeSeries (N : ℕ) (G : Matrix (Site N) (Site N) ℂ)
    (z : ℝ) (u v : Site N) : ℂ :=
  ∑' k : ℕ, ((-Complex.I * (z : ℂ)) ^ k / (Nat.factorial k : ℂ)) * (G ^ k) u v

/-- The same similarity transforms the full exponential amplitude. -/
theorem amplitudeSeries_weighted (N : ℕ) (θ z : ℝ) (u v : Site N) :
    amplitudeSeries N (weightedGenerator N θ) z u v =
      positionWeight θ u v * amplitudeSeries N (generator N) z u v := by
  unfold amplitudeSeries
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [weightedGenerator_pow]
  ring

/-- Integrating-factor estimate for the squared norm. Its exponent is
twice the bound on the Hermitian part of the generator. -/
theorem energy_growth (F : ℝ → ℝ) (rate : ℝ) {z : ℝ} (hz : 0 ≤ z)
    (differentiable : Differentiable ℝ F)
    (bound : ∀ t ∈ Icc 0 z, deriv F t ≤ rate * F t) :
    F z ≤ Real.exp (rate * z) * F 0 := by
  let g := fun t : ℝ => Real.exp (-rate * t) * F t
  have derivG (t : ℝ) :
      HasDerivAt g (Real.exp (-rate * t) * (deriv F t - rate * F t)) t := by
    have linear : HasDerivAt (fun t : ℝ => -rate * t) (-rate) t := by
      simpa using (hasDerivAt_id t).const_mul (-rate)
    have exp := (Real.hasDerivAt_exp (-rate * t)).comp t linear
    convert exp.mul (differentiable t).hasDerivAt using 1 <;> simp [g, Function.comp_def] <;> ring
  have mono : AntitoneOn g (Icc 0 z) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      ((continuous_real_exp.comp (continuous_const.mul continuous_id)).mul
        differentiable.continuous).continuousOn
    intro t ht
    have mem : t ∈ Icc 0 z := interior_subset ht
    rw [(derivG t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr (bound t mem))
  have endpoints := mono (show (0 : ℝ) ∈ Icc 0 z from ⟨le_rfl, hz⟩)
    (show z ∈ Icc 0 z from ⟨hz, le_rfl⟩) hz
  change Real.exp (-rate * z) * F z ≤ Real.exp (-rate * 0) * F 0 at endpoints
  rw [mul_zero, Real.exp_zero, one_mul] at endpoints
  have scaled := mul_le_mul_of_nonneg_left endpoints (Real.exp_nonneg (rate * z))
  rw [← mul_assoc, ← Real.exp_add, show rate * z + -rate * z = 0 by ring,
    Real.exp_zero, one_mul] at scaled
  exact scaled

/-- Convert a weighted squared-amplitude bound to the exact exponential
propagation estimate in (eq:propagation). -/
theorem amplitude_of_weighted_energy (N : ℕ) (u v : Site N) {θ z : ℝ}
    (hθ : 0 < θ)
    (positive : ‖amplitudeSeries N (weightedGenerator N θ) z u v‖ ^ 2 ≤
      Real.exp (2 * z * Real.sinh θ))
    (negative : ‖amplitudeSeries N (weightedGenerator N (-θ)) z u v‖ ^ 2 ≤
      Real.exp (2 * z * Real.sinh θ)) :
    ‖amplitudeSeries N (generator N) z u v‖ ≤
      Real.exp (-θ * |(u.val : ℝ) - (v.val : ℝ)| + z * Real.sinh θ) := by
  let d := (u.val : ℝ) - (v.val : ℝ)
  have energy :
      (Real.exp (θ * |d|) * ‖amplitudeSeries N (generator N) z u v‖) ^ 2 ≤
        Real.exp (2 * z * Real.sinh θ) := by
    by_cases h : 0 ≤ d
    · rw [amplitudeSeries_weighted, norm_mul] at positive
      simpa [positionWeight, d, abs_of_nonneg h, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)] using positive
    · have h' : d ≤ 0 := le_of_not_ge h
      rw [amplitudeSeries_weighted, norm_mul] at negative
      simpa [positionWeight, d, abs_of_nonpos h', neg_mul, mul_neg, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)] using negative
  have square : Real.exp (2 * z * Real.sinh θ) = (Real.exp (z * Real.sinh θ)) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [square] at energy
  have lin : Real.exp (θ * |d|) * ‖amplitudeSeries N (generator N) z u v‖ ≤
      Real.exp (z * Real.sinh θ) := by
    by_contra! less
    have pos := mul_pos (sub_pos.mpr less)
      (show 0 < (Real.exp (θ * |d|) * ‖amplitudeSeries N (generator N) z u v‖) +
        Real.exp (z * Real.sinh θ) from add_pos_of_nonneg_of_pos
          (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) (Real.exp_pos _))
    nlinarith only [pos, energy]
  have divide := mul_le_mul_of_nonneg_left lin (Real.exp_nonneg (-θ * |d|))
  rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add,
    show -θ * |d| + θ * |d| = 0 by ring, Real.exp_zero, one_mul] at divide
  exact divide

end QuantumPath
