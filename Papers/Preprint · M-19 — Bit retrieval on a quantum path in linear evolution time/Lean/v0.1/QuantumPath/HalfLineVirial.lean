import QuantumPath.HalfLineMoments
import QuantumPath.SquareVirial

namespace QuantumPath

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable def halfMoment (b : ℕ) (z : ℝ) (g : ℕ → ℂ) : ℂ :=
  ∑' u, g u * (‖halfAmplitude z u b‖ ^ 2 : ℝ)

noncomputable def paddedMoment (N b : ℕ) (z : ℝ) (g : ℕ → ℂ) : ℂ :=
  ∑' u, g u * (‖paddedAmplitude N z u b‖ ^ 2 : ℝ)

theorem paddedMoment_sum (N b : ℕ) (hb : b ≤ N) (z : ℝ) (g : ℕ → ℂ) :
    paddedMoment N b z g =
      ∑ u : Site N, g u.val * (‖spectralFlow N z u ⟨b, Nat.lt_succ_of_le hb⟩‖ ^ 2 : ℝ) := by
  unfold paddedMoment
  rw [tsum_eq_sum (s := Finset.range (N+1)) (fun u hu => by
    have h : N < u := by simp at hu; omega
    simp [paddedAmplitude_outside z h])]
  rw [Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro u hu
  rw [paddedAmplitude_inside z (Nat.le_of_lt_succ (Finset.mem_range.mp hu)) hb,
    amplitudeSeries_spectral]

theorem halfMoment_tendsto (b : ℕ) {z : ℝ} (hz : 0 ≤ z) (g : ℕ → ℂ) {a : ℝ}
    (ha : 0 ≤ a) (growth : ∀ u, ‖g u‖ ≤ a * (1 + displacement u b ^ 2)) :
    Tendsto (fun N => paddedMoment N b z g) atTop (𝓝 (halfMoment b z g)) := by
  obtain ⟨B0, sum0, h0⟩ := padded_polynomial_majorant 0 hz b
  obtain ⟨B2, sum2, h2⟩ := padded_polynomial_majorant 2 hz b
  let B (u : ℕ) := a * (B0 u + B2 u)
  have sum : Summable B := (sum0.add sum2).mul_left a
  have each (u : ℕ) : Tendsto (fun N => g u * (‖paddedAmplitude N z u b‖ ^ 2 : ℝ))
      atTop (𝓝 (g u * (‖halfAmplitude z u b‖ ^ 2 : ℝ))) :=
    tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((paddedAmplitude_tendsto z u b).norm.pow 2))
  have bound : ∀ᶠ N in atTop, ∀ u,
      ‖g u * (‖paddedAmplitude N z u b‖ ^ 2 : ℝ)‖ ≤ B u :=
    Eventually.of_forall fun N u => by
      have h := h0 N u
      simp only [pow_zero, mul_one] at h
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      apply (mul_le_mul_of_nonneg_right (growth u) (sq_nonneg _)).trans
      rw [show a * (1 + displacement u b ^ 2) * ‖paddedAmplitude N z u b‖ ^ 2 =
        a * (‖paddedAmplitude N z u b‖ ^ 2 +
          ‖paddedAmplitude N z u b‖ ^ 2 * displacement u b ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left (add_le_add h (h2 N u)) ha
  first | exact tendsto_tsum_of_dominated_convergence sum each bound
        | exact tendsto_tsum_of_dominated_convergence B sum each bound | exact?

private theorem padded_continuity (N u b : ℕ) :
    Continuous (fun t : ℝ => paddedAmplitude N t u b) := by
  by_cases hu : u ≤ N
  · by_cases hb : b ≤ N
    · simp only [paddedAmplitude_inside _ hu hb, amplitudeSeries_spectral, spectralFlow]
      fun_prop
    · have eq : ∀ t, paddedAmplitude N t u b = 0 := fun t => by
        simp [paddedAmplitude, paddedPower, hb]
      simp_rw [eq]
      exact continuous_const
  · simp_rw [paddedAmplitude_outside _ (by omega : N < u)]
    exact continuous_const

theorem half_measurable (u b : ℕ) :
    Measurable (fun t : ℝ => halfAmplitude t u b) := by
  first
  | exact measurable_of_tendsto_metrizable' (fun N => (padded_continuity N u b).measurable)
      (fun t => paddedAmplitude_tendsto t u b)
  | exact measurable_of_tendsto_metrizable (fun N => (padded_continuity N u b).measurable)
      (tendsto_pi_nhds.mpr fun t => paddedAmplitude_tendsto t u b)
  | exact?

noncomputable def leftBoundary (b : ℕ) (z : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..z, (z - t : ℝ) • (↑(‖halfAmplitude t 0 b‖ ^ 2 : ℝ) : ℂ)

noncomputable def paddedBoundary (N u b : ℕ) (z : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..z, (z - t : ℝ) • (↑(‖paddedAmplitude N t u b‖ ^ 2 : ℝ) : ℂ)

theorem leftBoundary_tendsto (b : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun N => paddedBoundary N 0 b z) atTop (𝓝 (leftBoundary b z)) := by
  let f (N : ℕ) (t : ℝ) := (z-t : ℝ) • (↑(‖paddedAmplitude N t 0 b‖ ^ 2 : ℝ) : ℂ)
  let g (t : ℝ) := (z-t : ℝ) • (↑(‖halfAmplitude t 0 b‖ ^ 2 : ℝ) : ℂ)
  let M := z * Real.exp (2 * z * Real.sinh 1)
  have cont (N : ℕ) : Continuous (f N) := by unfold f; fun_prop [padded_continuity]
  have meas : Measurable g := by unfold g; fun_prop [half_measurable]
  have point (t : ℝ) : Tendsto (fun N => f N t) atTop (𝓝 (g t)) :=
    tendsto_const_nhds.smul (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((paddedAmplitude_tendsto t 0 b).norm.pow 2))
  have bound (N : ℕ) (t : ℝ) (ht : t ∈ Icc 0 z) : ‖f N t‖ ≤ M := by
    rw [show f N t = (z-t : ℝ) • (↑(‖paddedAmplitude N t 0 b‖ ^ 2 : ℝ) : ℂ) by rfl,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2),
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := padded_probability_bound (by norm_num : (0 : ℝ) < 1) ht.1 N 0 b
    have sq := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [pow_two, ← Real.exp_add] at sq
    have hd : 0 ≤ displacement 0 b := abs_nonneg _
    have sh : 0 ≤ Real.sinh 1 := (Real.sinh_pos_iff.mpr (by norm_num)).le
    apply mul_le_mul (by linarith [ht.1])
      (sq.trans (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right ht.2 sh])))
      (sq_nonneg _) hz
  unfold paddedBoundary leftBoundary
  change Tendsto (fun N => ∫ t in (0 : ℝ)..z, f N t) atTop (𝓝 (∫ t in (0 : ℝ)..z, g t))
  first
  | exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ => M) (Eventually.of_forall fun N => (cont N).aestronglyMeasurable)
      continuous_const.intervalIntegrable
      (Eventually.of_forall fun N => ae_of_all _ fun t ht => bound N t ⟨ht.1.le, ht.2⟩)
      (ae_of_all _ fun t _ => point t)
  | rw [intervalIntegral.integral_of_le hz]
    simp_rw [intervalIntegral.integral_of_le hz]
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => M)
    · exact Eventually.of_forall fun N => (cont N).aestronglyMeasurable
    · exact (integrable_const M).restrict
    · exact Eventually.of_forall fun N => (ae_restrict_iff' measurableSet_Ioc).mpr
        (ae_of_all _ fun t ht => bound N t ⟨ht.1.le, ht.2⟩)
    · exact ae_of_all _ point
  | exact?

/-- The right wall correction vanishes even with the square-coordinate
factor N+2. The dominating exponential is uniform on every fixed time
interval. -/
theorem rightBoundary_tendsto (b : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun N => ((N : ℂ) + 2) * paddedBoundary N N b z) atTop (𝓝 0) := by
  let C := 2 * Real.exp (2 * (b : ℝ) + 2 * z * Real.sinh 1)
  let B (N : ℕ) := z ^ 2 * C * Real.exp (-1 : ℝ) ^ N
  have small (N : ℕ) (hb : b ≤ N) (t : ℝ) (ht : t ∈ Icc 0 z) :
      ((N : ℝ) + 2) * ‖paddedAmplitude N t N b‖ ^ 2 ≤ C * Real.exp (-1 : ℝ) ^ N := by
    have cast : (b : ℝ) ≤ N := by exact_mod_cast hb
    have h := padded_probability_bound (by norm_num : (0 : ℝ) < 1) ht.1 N N b
    have sh : 0 ≤ Real.sinh 1 := (Real.sinh_pos_iff.mpr (by norm_num)).le
    rw [displacement, abs_of_nonneg (sub_nonneg.mpr cast)] at h
    have sq := pow_le_pow_left₀ (norm_nonneg _) h 2
    have scale : (N : ℝ) + 2 ≤ 2 * Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
    calc
      _ ≤ (2 * Real.exp N) * (Real.exp (-1 * ((N : ℝ) - b) + t * Real.sinh 1))^2 :=
        mul_le_mul scale sq (sq_nonneg _) (by positivity)
      _ ≤ _ := by
        dsimp [C]
        rw [pow_two, ← Real.exp_add, mul_assoc, ← Real.exp_add,
          ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_right ht.2 sh]
  have eventual : ∀ᶠ N in atTop, ‖((N : ℂ) + 2) * paddedBoundary N N b z‖ ≤ B N := by
    filter_upwards [eventually_ge_atTop b] with N hb
    let f (t : ℝ) := ((N : ℂ) + 2) * ((z-t : ℝ) •
      (↑(‖paddedAmplitude N t N b‖ ^ 2 : ℝ) : ℂ))
    have cont : Continuous f := by unfold f; fun_prop [padded_continuity]
    have point (t : ℝ) (ht : t ∈ Icc 0 z) : ‖f t‖ ≤ z * (C * Real.exp (-1 : ℝ) ^ N) := by
      dsimp [f]
      rw [norm_mul, norm_smul,
        show (N : ℂ) + 2 = (((N : ℝ) + 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)+2),
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2), Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rw [mul_left_comm]
      exact mul_le_mul (by linarith [ht.1]) (small N hb t ht)
        (mul_nonneg (by positivity) (sq_nonneg _)) hz
    rw [paddedBoundary, ← intervalIntegral.integral_const_mul]
    change ‖∫ t in (0 : ℝ)..z, f t‖ ≤ B N
    calc
      _ ≤ ∫ t in (0 : ℝ)..z, ‖f t‖ := intervalIntegral.norm_integral_le_integral_norm hz
      _ ≤ ∫ _ in (0 : ℝ)..z, z * (C * Real.exp (-1 : ℝ) ^ N) :=
        intervalIntegral.integral_mono_on hz cont.norm.intervalIntegrable
          continuous_const.intervalIntegrable point
      _ = _ := by simp [B, intervalIntegral.integral_const, smul_eq_mul]; ring
  have ratio : Real.exp (-1 : ℝ) < 1 := by simpa using Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 0)
  have power : Tendsto (fun N : ℕ => Real.exp (-1 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _) ratio
  have upper : Tendsto B atTop (𝓝 0) := by simpa [B] using power.const_mul (z ^ 2 * C)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    (Eventually.of_forall fun _ => norm_nonneg _) eventual

theorem half_square_virial (b : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    halfMoment b z (fun j => ((j : ℂ)+1)^2) =
      ((b : ℂ)+1)^2 + (virialConstant b : ℂ) * (z : ℂ)^2 := by
  let g := fun j : ℕ => ((j : ℂ)+1)^2
  have growth (u : ℕ) : ‖g u‖ ≤ (2 * ((b : ℝ)+1)^2 + 2) * (1 + displacement u b ^ 2) := by
    have hu : (u : ℝ) ≤ b + displacement u b := by
      unfold displacement
      linarith [le_abs_self ((u : ℝ)-b)]
    have h := pow_le_pow_left₀ (show 0 ≤ (u : ℝ)+1 by positivity)
      (show (u : ℝ)+1 ≤ (b : ℝ)+1+displacement u b by linarith) 2
    have dg : ‖g u‖ = ((u : ℝ)+1)^2 := by
      dsimp [g]
      rw [norm_pow, show (u : ℂ)+1 = (((u : ℝ)+1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [dg]
    refine h.trans ?_
    nlinarith [sq_nonneg ((b : ℝ)+1 - displacement u b),
      mul_nonneg (sq_nonneg ((b : ℝ)+1)) (sq_nonneg (displacement u b))]
  have left := halfMoment_tendsto b hz g (by positivity) growth
  let rhs : ℂ := ((b : ℂ)+1)^2 + (virialConstant b : ℂ) * (z : ℂ)^2
  have right : Tendsto (fun N => rhs - ((N : ℂ)+2) * paddedBoundary N N b z)
      atTop (𝓝 rhs) := by simpa only [sub_zero] using tendsto_const_nhds.sub (rightBoundary_tendsto b hz)
  have eq : ∀ᶠ N in atTop, paddedMoment N b z g =
      rhs - ((N : ℂ)+2) * paddedBoundary N N b z := by
    filter_upwards [eventually_gt_atTop b] with N h
    rw [paddedMoment_sum N b h.le]
    have point (t : ℝ) : paddedAmplitude N t N b =
        spectralFlow N t (Fin.last N) ⟨b, Nat.lt_succ_of_le h.le⟩ := by
      rw [paddedAmplitude_inside t le_rfl h.le, amplitudeSeries_spectral]
      congr 1
    simpa [rhs, g, paddedBoundary, point] using
      finite_square_virial N ⟨b, Nat.lt_succ_of_le h.le⟩ h z
  exact tendsto_nhds_unique left (right.congr' eq.symm)

theorem half_mean_virial (b : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    halfMoment b z (fun j => (j : ℂ)) = b + leftBoundary b z / 2 := by
  let g := fun j : ℕ => (j : ℂ)
  have growth (u : ℕ) : ‖g u‖ ≤ ((b : ℝ)+1) * (1 + displacement u b ^ 2) := by
    have h : (u : ℝ) ≤ b + displacement u b := by
      unfold displacement
      linarith [le_abs_self ((u : ℝ)-b)]
    have n : displacement u b ≤ 1 + displacement u b ^ 2 := by
      nlinarith [sq_nonneg (displacement u b - 1 / 2)]
    have b0 : 0 ≤ (b : ℝ) * displacement u b ^ 2 := by positivity
    simpa only [g, Complex.norm_natCast] using (show (u : ℝ) ≤
      ((b : ℝ)+1) * (1+displacement u b ^ 2) from by nlinarith)
  have moments := halfMoment_tendsto b hz g (by positivity) growth
  have zeroRight : Tendsto (fun N => paddedBoundary N N b z) atTop (𝓝 0) := by
    have weighted := rightBoundary_tendsto b hz
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have up := tendsto_zero_iff_norm_tendsto_zero.mp weighted
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
      (fun _ => norm_nonneg _) (fun N => ?_)
    rw [norm_mul]
    have weight : 1 ≤ ‖(N : ℂ) + 2‖ := by
      rw [show (N : ℂ)+2 = (((N : ℝ)+2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      positivity
    simpa only [one_mul] using mul_le_mul_of_nonneg_right weight (norm_nonneg _)
  have bounds : Tendsto (fun N =>
      (b : ℂ) + (paddedBoundary N 0 b z - paddedBoundary N N b z)/2) atTop
      (𝓝 ((b : ℂ)+leftBoundary b z/2)) := by
    simpa only [sub_zero] using tendsto_const_nhds.add
      (((leftBoundary_tendsto b hz).sub zeroRight).div_const (2 : ℂ))
  have eq : ∀ᶠ N in atTop, paddedMoment N b z g =
      (b : ℂ) + (paddedBoundary N 0 b z - paddedBoundary N N b z)/2 := by
    filter_upwards [eventually_gt_atTop b] with N h
    rw [paddedMoment_sum N b h.le]
    have p0 (t : ℝ) : paddedAmplitude N t 0 b =
        spectralFlow N t 0 ⟨b, Nat.lt_succ_of_le h.le⟩ := by
      rw [paddedAmplitude_inside t (Nat.zero_le N) h.le, amplitudeSeries_spectral]
      congr 1
    have pN (t : ℝ) : paddedAmplitude N t N b =
        spectralFlow N t (Fin.last N) ⟨b, Nat.lt_succ_of_le h.le⟩ := by
      rw [paddedAmplitude_inside t le_rfl h.le, amplitudeSeries_spectral]
      congr 1
    have c0 : Continuous (fun t : ℝ => (z-t : ℝ) •
        (↑(‖paddedAmplitude N t 0 b‖^2 : ℝ) : ℂ)) := by fun_prop [padded_continuity]
    have cN : Continuous (fun t : ℝ => (z-t : ℝ) •
        (↑(‖paddedAmplitude N t N b‖^2 : ℝ) : ℂ)) := by fun_prop [padded_continuity]
    have integral :
        (∫ t in (0 : ℝ)..z, (z-t : ℝ) •
          (((↑(‖paddedAmplitude N t 0 b‖^2 : ℝ) : ℂ) -
            ↑(‖paddedAmplitude N t N b‖^2 : ℝ)) / 2)) =
          (paddedBoundary N 0 b z - paddedBoundary N N b z)/2 := by
      simp only [paddedBoundary, Complex.real_smul, mul_div_assoc, mul_sub]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub]
      · rfl
      · simpa only [Complex.real_smul] using c0.intervalIntegrable
      · simpa only [Complex.real_smul] using cN.intervalIntegrable
    rw [← integral]
    simpa only [g, p0, pN] using finite_mean_virial N (by omega) ⟨b, Nat.lt_succ_of_le h.le⟩ z
  exact tendsto_nhds_unique moments (bounds.congr' eq.symm)

theorem half_weighted_summable (b : ℕ) {z : ℝ} (hz : 0 ≤ z) (g : ℕ → ℂ) {a : ℝ}
    (ha : 0 ≤ a) (growth : ∀ u, ‖g u‖ ≤ a * (1+displacement u b^2)) :
    Summable (fun u => g u * (‖halfAmplitude z u b‖ ^ 2 : ℝ)) := by
  obtain ⟨B₀, sum₀, b₀⟩ := padded_polynomial_majorant 0 hz b
  obtain ⟨B₂, sum₂, b₂⟩ := padded_polynomial_majorant 2 hz b
  have limits (p : ℕ) (m : ℕ → ℝ)
      (bound : ∀ N u, ‖paddedAmplitude N z u b‖^2 * displacement u b^p ≤ m u) (u : ℕ) :
      ‖halfAmplitude z u b‖^2 * displacement u b^p ≤ m u :=
    le_of_tendsto (((paddedAmplitude_tendsto z u b).norm.pow 2).mul_const _)
      (Eventually.of_forall fun N => bound N u)
  apply Summable.of_norm_bounded ((sum₀.add sum₂).mul_left a)
  intro u
  have c₀ := limits 0 B₀ b₀ u
  simp only [pow_zero, mul_one] at c₀
  have c₂ := limits 2 B₂ b₂ u
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (a * (1+displacement u b^2)) * ‖halfAmplitude z u b‖^2 :=
      mul_le_mul_of_nonneg_right (growth u) (sq_nonneg _)
    _ = a * (‖halfAmplitude z u b‖^2 + ‖halfAmplitude z u b‖^2 * displacement u b^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add c₀ c₂) ha

private theorem halfMoment_sub (b : ℕ) (z : ℝ) (f g : ℕ → ℂ)
    (sf : Summable (fun u => f u * (‖halfAmplitude z u b‖^2 : ℝ)))
    (sg : Summable (fun u => g u * (‖halfAmplitude z u b‖^2 : ℝ))) :
    halfMoment b z (fun u => f u-g u) = halfMoment b z f - halfMoment b z g := by
  unfold halfMoment
  simp only [sub_mul]
  exact sf.tsum_sub sg

private theorem halfMoment_const (b : ℕ) {z : ℝ} (hz : 0 ≤ z) (c : ℂ) :
    halfMoment b z (fun _ => c) = c := by
  unfold halfMoment
  rw [tsum_mul_left]
  have casts : (∑' u, (↑(‖halfAmplitude z u b‖^2 : ℝ) : ℂ)) =
      ↑(∑' u, ‖halfAmplitude z u b‖^2) := by
    first | exact (Complex.ofReal_tsum _).symm | exact?
  rw [casts, (half_line_displacement hz b).1]
  simp

/-- The two lower moments in the centered form used by the contraction
argument. The boundary integral is twice the drift. -/
theorem half_centered_virial (b : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    halfMoment b z (fun j => (j : ℂ)-b) = leftBoundary b z / 2 ∧
    halfMoment b z (fun j => ((j : ℂ)-b)^2) +
      (2*((b : ℂ)+1)) * (leftBoundary b z / 2) =
      (virialConstant b : ℂ) * (z : ℂ)^2 := by
  let p (j : ℕ) := (j : ℂ)-b
  have sp : Summable (fun u => p u * (‖halfAmplitude z u b‖^2 : ℝ)) := by
    apply half_weighted_summable b hz p (show (0 : ℝ) ≤ 1 by norm_num)
    intro u
    have e : ‖p u‖ = displacement u b := by
      rw [show p u = (((u : ℝ)-b : ℝ) : ℂ) by dsimp [p]; push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs]
      rfl
    rw [e, one_mul]
    nlinarith [sq_nonneg (displacement u b-1/2)]
  have sc (c : ℂ) : Summable (fun u => c * (‖halfAmplitude z u b‖^2 : ℝ)) := by
    apply half_weighted_summable b hz (fun _ => c) (norm_nonneg c)
    intro u
    nlinarith [mul_nonneg (norm_nonneg c) (sq_nonneg (displacement u b))]
  have affine : halfMoment b z p = leftBoundary b z / 2 := by
    have natEq : (fun u => (u : ℂ)) = fun u => p u + b := by funext u; dsimp [p]; ring
    have e : halfMoment b z (fun u => (u : ℂ)) = halfMoment b z p + (b : ℂ) := by
      rw [natEq]
      unfold halfMoment
      simp only [add_mul, sp.tsum_add (sc b)]
      exact congrArg ((halfMoment b z p) + ·) (halfMoment_const b hz b)
    have m := half_mean_virial b hz
    rw [e] at m
    linear_combination m
  refine ⟨affine, ?_⟩
  let c : ℂ := (b : ℂ)+1
  let q : ℕ → ℂ := fun u => (p u)^2
  have qs : Summable (fun u => q u * (‖halfAmplitude z u b‖^2 : ℝ)) := by
    apply half_weighted_summable b hz q (show (0 : ℝ) ≤ 1 by norm_num)
    intro u
    have e : ‖p u‖ = displacement u b := by
      rw [show p u = (((u : ℝ)-b : ℝ) : ℂ) by dsimp [p]; push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs]
      rfl
    simp only [q, norm_pow, e, one_mul]
    linarith
  have terms : (fun u : ℕ => ((u : ℂ)+1)^2) = fun u => (q u + (2*c) * p u) + c^2 := by
    funext u
    unfold q p c
    ring
  have sl : Summable (fun u => ((2*c) * p u) * (‖halfAmplitude z u b‖^2 : ℝ)) := by
    simpa only [mul_assoc] using sp.mul_left (2*c)
  have e : halfMoment b z (fun j => ((j : ℂ)+1)^2) =
      halfMoment b z q + (2*c) * halfMoment b z p + c^2 := by
    rw [terms]
    unfold halfMoment
    simp only [add_mul, (qs.add sl).tsum_add (sc _), qs.tsum_add sl, mul_assoc, tsum_mul_left]
    exact congrArg (_ + ·) (halfMoment_const b hz (c^2))
  have sq := half_square_virial b hz
  rw [e, affine] at sq
  change halfMoment b z q + (2*c) * (leftBoundary b z / 2) = _
  change halfMoment b z q + (2*c) * (leftBoundary b z / 2) + c^2 =
    c^2 + (virialConstant b : ℂ) * (z : ℂ)^2 at sq
  linear_combination sq

end QuantumPath
