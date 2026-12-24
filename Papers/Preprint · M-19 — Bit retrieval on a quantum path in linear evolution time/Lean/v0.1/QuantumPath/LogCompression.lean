import QuantumPath.BinaryFano

namespace QuantumPath

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate Topology

variable {A B : Type} [Fintype A] [Fintype B]

noncomputable def energyPair (u v : B → ℂ) : ℂ := ∑ j, conj (u j) * v j
noncomputable def weightedPair (s : B → ℝ) (u v : B → ℂ) : ℂ :=
  ∑ j, conj (u j) * (s j : ℂ) * v j

private theorem energyPair_self (v : B → ℂ) : (energyPair v v).re = ∑ j, ‖v j‖^2 := by
  simp only [energyPair, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem weightedPair_self (s : B → ℝ) (v : B → ℂ) :
    (weightedPair s v v).re = ∑ j, s j * ‖v j‖^2 := by
  simp only [weightedPair, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show conj (v j) * (s j : ℂ) * v j =
      (s j : ℂ) * (v j * conj (v j)) by ring, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp

/-- Isometric compression, written in two eigenbases. The columns of W
are orthonormal on both the ordinary and the compressed weighted inner
products. W need not commute with the positive diagonal operator. -/
structure Compression (A B : Type) [Fintype A] [Fintype B] where
  embed : (A → ℂ) → (B → ℂ)
  source : A → ℝ
  target : B → ℝ
  source_pos : ∀ j, 0 < source j
  target_pos : ∀ j, 0 < target j
  isometry : ∀ u v, energyPair (embed u) (embed v) = energyPair u v
  compressed : ∀ u v, weightedPair target (embed u) (embed v) = weightedPair source u v

namespace Compression

variable (W : Compression A B)

theorem weight_shift (u v : A → ℂ) (t : ℝ) :
    weightedPair (fun j => W.target j + t) (W.embed u) (W.embed v) =
      weightedPair (fun j => W.source j + t) u v := by
  have expansion {Z : Type} [Fintype Z] (w : Z → ℝ) (u v : Z → ℂ) :
      weightedPair (fun j => w j + t) u v =
        weightedPair w u v + (t : ℂ) * energyPair u v := by
    simp only [weightedPair, energyPair, Finset.mul_sum, ← Finset.sum_add_distrib,
      Complex.ofReal_add]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [expansion, expansion, W.compressed, W.isometry]

private theorem scalar_resolvent (s : ℝ) (hs : 0 < s) (a b : ℂ) :
    2 * (conj b * a).re - s * ‖b‖^2 ≤ ‖a‖^2 / s := by
  have eq : s * ‖a - (s : ℂ) * b‖^2 =
      s^2 * (‖a‖^2/s - (2*(conj b*a).re - s*‖b‖^2)) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    field_simp [hs.ne'] <;> ring
  have h := mul_nonneg hs.le (sq_nonneg ‖a - (s : ℂ) * b‖)
  rw [eq] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (sq_pos_of_pos hs))

/-- The resolvent inequality follows by testing the large-space
quadratic form against the embedded small-space inverse applied to u. -/
theorem resolvent (u : A → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (∑ j, ‖u j‖^2 / (W.source j + t)) ≤
      ∑ k, ‖W.embed u k‖^2 / (W.target k + t) := by
  let v (j : A) := u j / ((W.source j + t : ℝ) : ℂ)
  have denom (j : A) : 0 < W.source j+t := add_pos_of_pos_of_nonneg (W.source_pos j) ht
  have point (j : A) :
      2 * (conj (v j) * u j).re - (W.source j+t) * ‖v j‖^2 =
        ‖u j‖^2 / (W.source j+t) := by
    let d := W.source j+t
    have h : 0 < d := denom j
    have cz : (d : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    have eq : conj (v j) * u j = (↑(‖u j‖^2 / d) : ℂ) := by
      change conj (u j / (d : ℂ)) * u j = _
      rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm (conj (u j)),
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_div]
    rw [eq, Complex.ofReal_re]
    change 2 * (‖u j‖^2/d) - d * ‖u j/(d : ℂ)‖^2 = _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
    field_simp [h.ne'] <;> ring
  have sumSmall :
      (∑ j, ‖u j‖^2/(W.source j+t)) =
       2 * (energyPair v u).re - (weightedPair (fun j => W.source j+t) v v).re := by
    rw [weightedPair_self]
    simp only [energyPair, Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => (point j).symm)
  have large :
      2 * (energyPair (W.embed v) (W.embed u)).re -
        (weightedPair (fun j => W.target j+t) (W.embed v) (W.embed v)).re ≤
      ∑ j, ‖W.embed u j‖^2/(W.target j+t) := by
    rw [weightedPair_self]
    simp only [energyPair, Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    exact scalar_resolvent _ (add_pos_of_pos_of_nonneg (W.target_pos j) ht) _ _
  rwa [W.isometry, W.weight_shift, ← sumSmall] at large

private theorem log_ratio_limit (a : ℝ) :
    Tendsto (fun T : ℝ => Real.log (T+a) - Real.log T) atTop (𝓝 0) := by
  have change : (fun T : ℝ => Real.log (T+a)-Real.log T) =ᶠ[atTop]
      fun T => Real.log (1+a/T) := by
    filter_upwards [eventually_gt_atTop (max 0 (-a))] with T hT
    have pos : 0 < T := (le_max_left 0 (-a)).trans_lt hT
    have add : 0 < T+a := by linarith [(le_max_right 0 (-a)).trans_lt hT]
    rw [← Real.log_div add.ne' pos.ne']
    congr 1
    field_simp [pos.ne'] <;> ring
  have inv := tendsto_inv_atTop_zero
  have inside : Tendsto (fun T : ℝ => 1+a/T) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add (inv.const_mul a)
  have result := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp inside
  simpa only [Real.log_one] using result.congr' change.symm

private theorem log_resolvent_integral (s : ℝ) (hs : 0 < s) (T : ℝ) (ht : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, (s+t)⁻¹ - (1+t)⁻¹) =
      (Real.log (T+s)-Real.log (T+1)) - Real.log s := by
  let f (t : ℝ) := Real.log (s+t) - Real.log (1+t)
  have ds (t : ℝ) (mem : t ∈ uIcc 0 T) : HasDerivAt f ((s+t)⁻¹-(1+t)⁻¹) t := by
    rw [uIcc_of_le ht] at mem
    have a : s+t ≠ 0 := (add_pos_of_pos_of_nonneg hs mem.1).ne'
    have b : 1+t ≠ 0 := (by linarith [mem.1] : 0 < 1+t).ne'
    have first := (Real.hasDerivAt_log a).comp t ((hasDerivAt_id t).const_add s)
    have second := (Real.hasDerivAt_log b).comp t ((hasDerivAt_id t).const_add 1)
    simpa [f, Function.comp_def] using first.sub second
  have cont : ContinuousOn (fun t : ℝ => (s+t)⁻¹ - (1+t)⁻¹) (uIcc 0 T) := by
    rw [uIcc_of_le ht]
    apply ContinuousOn.sub
    · exact (continuous_const.add continuous_id).continuousOn.inv₀ fun t h =>
        (add_pos_of_pos_of_nonneg hs h.1).ne'
    · exact (continuous_const.add continuous_id).continuousOn.inv₀ fun t h =>
        (by linarith [h.1] : 0 < 1+t).ne'
  have integral : (∫ t in (0 : ℝ)..T, (s+t)⁻¹ - (1+t)⁻¹) = f T - f 0 := by
    first | exact intervalIntegral.integral_eq_sub_of_hasDerivAt ds cont.intervalIntegrable | exact?
  rw [integral]
  simp only [f, add_zero, Real.log_one, sub_zero]
  rw [add_comm s T, add_comm (1 : ℝ) T]

/-- Integrating the resolvent comparison gives the logarithmic
compression inequality used for measured relative entropy. -/
theorem negative_log (u : A → ℂ) :
    (∑ j, ‖u j‖^2 * (-Real.log (W.source j))) ≤
      ∑ k, ‖W.embed u k‖^2 * (-Real.log (W.target k)) := by
  have mass : (∑ j, ‖u j‖^2) = ∑ k, ‖W.embed u k‖^2 := by
    have e := congrArg Complex.re (W.isometry u u)
    simpa only [energyPair_self] using e.symm
  have integrate {J : Type} [Fintype J] (s : J → ℝ) (pos : ∀ j, 0 < s j)
      (v : J → ℂ) (T : ℝ) (ht : 0 ≤ T) :
      (∫ t in (0 : ℝ)..T, ∑ j, ‖v j‖^2 * ((s j+t)⁻¹-(1+t)⁻¹)) =
        ∑ j, ‖v j‖^2 * ((Real.log (T+s j)-Real.log (T+1))-Real.log (s j)) := by
    have c (j : J) : ContinuousOn (fun t : ℝ => (s j+t)⁻¹ - (1+t)⁻¹) (uIcc 0 T) := by
      rw [uIcc_of_le ht]
      exact ((continuous_const.add continuous_id).continuousOn.inv₀ fun t h =>
        (add_pos_of_pos_of_nonneg (pos j) h.1).ne').sub
        ((continuous_const.add continuous_id).continuousOn.inv₀ fun t h =>
          (by linarith [h.1] : 0 < 1+t).ne')
    rw [intervalIntegral.integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_const_mul, log_resolvent_integral _ (pos j) T ht]
    · exact fun j _ => (continuousOn_const.mul (c j)).intervalIntegrable
  have bound (T : ℝ) (ht : 0 ≤ T) :
      (∑ j, ‖u j‖^2 * ((Real.log (T+W.source j)-Real.log (T+1))-Real.log (W.source j))) ≤
        ∑ j, ‖W.embed u j‖^2 *
          ((Real.log (T+W.target j)-Real.log (T+1))-Real.log (W.target j)) := by
    rw [← integrate W.source W.source_pos u T ht,
      ← integrate W.target W.target_pos (W.embed u) T ht]
    have integrable {J : Type} [Fintype J] (s : J → ℝ) (pos : ∀ j, 0 < s j) (v : J → ℂ) :
        IntervalIntegrable (fun t : ℝ => ∑ j, ‖v j‖^2 * ((s j+t)⁻¹-(1+t)⁻¹)) volume 0 T := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht]
      apply continuousOn_finset_sum
      intro j _
      exact continuousOn_const.mul (((continuous_const.add continuous_id).continuousOn.inv₀ fun t h =>
        (add_pos_of_pos_of_nonneg (pos j) h.1).ne').sub
        ((continuous_const.add continuous_id).continuousOn.inv₀ fun t h =>
          (by linarith [h.1] : 0 < 1+t).ne'))
    refine intervalIntegral.integral_mono_on ht (integrable W.source W.source_pos u)
      (integrable W.target W.target_pos (W.embed u)) (fun t h => ?_)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [mass]
    exact sub_le_sub_right (by simpa only [div_eq_mul_inv] using W.resolvent u h.1) _
  have conv {J : Type} [Fintype J] (s : J → ℝ) (v : J → ℂ) :
      Tendsto (fun T : ℝ => ∑ j, ‖v j‖^2 *
        ((Real.log (T+s j)-Real.log (T+1))-Real.log (s j))) atTop
        (𝓝 (∑ j, ‖v j‖^2 * (-Real.log (s j)))) := by
    have each (j : J) :
        Tendsto (fun T : ℝ => ‖v j‖^2 * ((Real.log (T+s j)-Real.log (T+1))-Real.log (s j)))
          atTop (𝓝 (‖v j‖^2 * (-Real.log (s j)))) := by
      have a := log_ratio_limit (s j)
      have b := log_ratio_limit 1
      have c := ((a.sub b).sub_const (Real.log (s j))).const_mul (‖v j‖^2)
      convert c using 1
      · funext T; ring
      · simp
    first | exact tendsto_finset_sum _ (fun j _ => each j) | exact?
  exact le_of_tendsto_of_tendsto (conv W.source u) (conv W.target (W.embed u)) (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact bound T hT)

end Compression
end QuantumPath
