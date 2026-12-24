import QuantumPath.HalfLine

namespace QuantumPath

open Filter
open scoped BigOperators Topology

theorem paddedAmplitude_inside {N u v : ℕ} (z : ℝ) (hu : u ≤ N) (hv : v ≤ N) :
    paddedAmplitude N z u v =
      amplitudeSeries N (generator N) z ⟨u, Nat.lt_succ_of_le hu⟩ ⟨v, Nat.lt_succ_of_le hv⟩ := by
  simp only [paddedAmplitude, paddedPower, dif_pos (And.intro hu hv),
    amplitudeSeries, exponentialCoeff]

theorem paddedAmplitude_outside {N u v : ℕ} (z : ℝ) (hu : N < u) :
    paddedAmplitude N z u v = 0 := by
  simp [paddedAmplitude, paddedPower, show ¬ (u ≤ N ∧ v ≤ N) by omega]

noncomputable def displacement (u b : ℕ) : ℝ := |(u : ℝ) - (b : ℝ)|

private theorem polynomial_majorant (d : ℝ) (hd : 0 ≤ d) (p : ℕ) :
    d ^ p ≤ Real.exp ((p : ℝ) * d) := by
  have base : d ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
  calc
    _ ≤ Real.exp d ^ p := pow_le_pow_left₀ hd base _
    _ = _ := by rw [← Real.exp_nat_mul]

theorem padded_probability_bound {θ z : ℝ} (positive : 0 < θ) (hz : 0 ≤ z)
    (N u v : ℕ) :
    ‖paddedAmplitude N z u v‖ ≤ Real.exp (-θ * displacement u v + z * Real.sinh θ) := by
  by_cases hu : u ≤ N
  · by_cases hv : v ≤ N
    · rw [paddedAmplitude_inside z hu hv]
      exact finite_path_propagation N positive hz _ _
    · have eq : paddedAmplitude N z u v = 0 := by
        simp [paddedAmplitude, paddedPower, hv]
      simp [eq, Real.exp_nonneg]
  · rw [paddedAmplitude_outside z (lt_of_not_ge hu)]
    simpa using Real.exp_nonneg (-θ * displacement u v + z * Real.sinh θ)

/-- A summable common majorant for any polynomial moment, obtained by
taking a slightly larger positional exponential weight. -/
theorem padded_polynomial_majorant (p : ℕ) {z : ℝ} (hz : 0 ≤ z) (b : ℕ) :
    ∃ major : ℕ → ℝ, Summable major ∧
      ∀ N u, ‖paddedAmplitude N z u b‖ ^ 2 * displacement u b ^ p ≤ major u := by
  let θ : ℝ := (p : ℝ) / 2 + 1
  have θpos : 0 < θ := by dsimp [θ]; positivity
  let C := Real.exp (2 * (b : ℝ) + 2 * z * Real.sinh θ)
  let g (u : ℕ) := C * Real.exp (-2 : ℝ) ^ u
  have constant : 0 ≤ Real.exp (-2 : ℝ) := Real.exp_nonneg _
  have ratio : Real.exp (-2 : ℝ) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  have sum : Summable g := (summable_geometric_of_lt_one constant ratio).mul_left _
  refine ⟨g, sum, ?_⟩
  intro N u
  have hd : 0 ≤ displacement u b := abs_nonneg _
  have h := padded_probability_bound θpos hz N u b
  have sq := pow_le_pow_left₀ (norm_nonneg _) h 2
  have pp := polynomial_majorant _ hd p
  calc
    _ ≤ (Real.exp (-θ * displacement u b + z * Real.sinh θ)) ^ 2 *
        Real.exp ((p : ℝ) * displacement u b) :=
      mul_le_mul sq pp (pow_nonneg hd _) (sq_nonneg _)
    _ = Real.exp (-(2 : ℝ) * displacement u b + 2 * z * Real.sinh θ) := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [θ]
      ring
    _ ≤ _ := by
      dsimp [g, C]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hl : (u : ℝ) - (b : ℝ) ≤ displacement u b := le_abs_self _
      linarith

theorem half_polynomial_tendsto (p : ℕ) {z : ℝ} (hz : 0 ≤ z) (b : ℕ) :
    Tendsto (fun N => ∑' u, ‖paddedAmplitude N z u b‖ ^ 2 * displacement u b ^ p)
      atTop (𝓝 (∑' u, ‖halfAmplitude z u b‖ ^ 2 * displacement u b ^ p)) := by
  obtain ⟨major, sum, bound⟩ := padded_polynomial_majorant p hz b
  have point (u : ℕ) :
      Tendsto (fun N => ‖paddedAmplitude N z u b‖ ^ 2 * displacement u b ^ p)
        atTop (𝓝 (‖halfAmplitude z u b‖ ^ 2 * displacement u b ^ p)) :=
    ((paddedAmplitude_tendsto z u b).norm.pow 2).mul_const _
  have hb : ∀ᶠ N : ℕ in atTop, ∀ u,
      ‖‖paddedAmplitude N z u b‖ ^ 2 * displacement u b ^ p‖ ≤ major u :=
    Eventually.of_forall fun N u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold displacement; positivity)]
      exact bound N u
  first
  | exact tendsto_tsum_of_dominated_convergence sum point hb
  | exact tendsto_tsum_of_dominated_convergence major sum point hb
  | exact?

theorem padded_polynomial_sum (N p : ℕ) (z : ℝ) (b : ℕ) (hb : b ≤ N) :
    (∑' u, ‖paddedAmplitude N z u b‖ ^ 2 * displacement u b ^ p) =
      ∑ u : Site N, ‖amplitudeSeries N (generator N) z u ⟨b, Nat.lt_succ_of_le hb⟩‖ ^ 2 *
        displacement u.val b ^ p := by
  rw [tsum_eq_sum (s := Finset.range (N + 1)) (fun u outside => by
    have h : N < u := by simp at outside; omega
    simp [paddedAmplitude_outside z h])]
  rw [Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro u hu
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
  rw [paddedAmplitude_inside z le hb]

/-- Normalization and the two displacement inequalities pass from
the finite path to the half-line. -/
theorem half_line_displacement {z : ℝ} (hz : 0 ≤ z) (b : ℕ) :
    (∑' u, ‖halfAmplitude z u b‖ ^ 2) = 1 ∧
    (∑' u, ‖halfAmplitude z u b‖ ^ 2 * displacement u b) ≤ z ∧
    (∑' u, ‖halfAmplitude z u b‖ ^ 2 * displacement u b ^ 2) ≤ z ^ 2 := by
  have mass : ∀ᶠ N : ℕ in atTop,
      (∑' u, ‖paddedAmplitude N z u b‖ ^ 2 * displacement u b ^ 0) = 1 := by
    filter_upwards [eventually_ge_atTop b] with N hb
    rw [padded_polynomial_sum N 0 z b hb]
    simpa using amplitudeSeries_mass N z ⟨b, Nat.lt_succ_of_le hb⟩
  refine ⟨?_, ?_, ?_⟩
  · have eq := tendsto_nhds_unique (half_polynomial_tendsto 0 hz b)
      (tendsto_const_nhds.congr' mass.symm)
    simpa using eq
  · apply le_of_tendsto (by simpa using half_polynomial_tendsto 1 hz b)
    filter_upwards [eventually_ge_atTop b] with N hb
    have h := (finite_path_displacement N ⟨b, Nat.lt_succ_of_le hb⟩ hz).2
    simpa [padded_polynomial_sum N 1 z b hb, displacement] using h
  · apply le_of_tendsto (half_polynomial_tendsto 2 hz b)
    filter_upwards [eventually_ge_atTop b] with N hb
    rw [padded_polynomial_sum N 2 z b hb]
    exact (finite_path_displacement N ⟨b, Nat.lt_succ_of_le hb⟩ hz).1

end QuantumPath
