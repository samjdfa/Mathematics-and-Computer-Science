import QuantumPath.ObservableFlow

namespace QuantumPath

open Filter
open scoped BigOperators Topology

noncomputable def halfPower : ℕ → ℕ → ℕ → ℂ
  | 0, u, v => if u = v then 1 else 0
  | k + 1, u, v =>
    ((if u = 0 then 0 else halfPower k (u - 1) v) + halfPower k (u + 1) v) / 2

noncomputable def linePower : ℕ → ℤ → ℤ → ℂ
  | 0, u, v => if u = v then 1 else 0
  | k + 1, u, v => (linePower k (u - 1) v + linePower k (u + 1) v) / 2

theorem linePower_reflect (k : ℕ) (u v : ℤ) :
    linePower k (-u - 2) (-v - 2) = linePower k u v := by
  induction k generalizing u v with
  | zero =>
    have eq : -u - 2 = -v - 2 ↔ u = v := by omega
    simp [linePower, eq]
  | succ k ih =>
    simp only [linePower]
    rw [show -u - 2 - 1 = -(u + 1) - 2 by ring,
      show -u - 2 + 1 = -(u - 1) - 2 by ring, ih, ih, add_comm]

/-- The image construction already holds coefficientwise in the
exponential series. The reflected sources cancel at the missing site. -/
theorem halfPower_image (k u v : ℕ) :
    halfPower k u v = linePower k u v - linePower k u (-(v : ℤ) - 2) := by
  induction k generalizing u with
  | zero =>
    have absent : (u : ℤ) ≠ -(v : ℤ) - 2 := by omega
    have eq : (u : ℤ) = (v : ℤ) ↔ u = v := by omega
    simp [halfPower, linePower, eq, absent]
  | succ k ih =>
    cases u with
    | zero =>
      have ghost : linePower k (-1) (v : ℤ) = linePower k (-1) (-(v : ℤ) - 2) := by
        simpa using (linePower_reflect k (-1) (v : ℤ)).symm
      simp only [halfPower, linePower, Nat.cast_zero, if_pos rfl, zero_add, zero_sub, zero_add]
      rw [ih, ghost]
      norm_num
      ring
    | succ u =>
      simp only [halfPower, linePower, Nat.succ_ne_zero, if_false, Nat.succ_sub_one, ih]
      push_cast
      rw [show (u : ℤ) + 1 - 1 = u by ring]
      congr 1 <;> ring

theorem halfPower_norm (k u v : ℕ) : ‖halfPower k u v‖ ≤ 1 := by
  induction k generalizing u with
  | zero => by_cases eq : u = v <;> simp [halfPower, eq]
  | succ k ih =>
    have left : ‖if u = 0 then (0 : ℂ) else halfPower k (u - 1) v‖ ≤ 1 := by
      split
      · simp
      · exact ih _
    rw [halfPower, norm_div]
    norm_num
    have h := (norm_add_le (if u = 0 then (0 : ℂ) else halfPower k (u - 1) v)
      (halfPower k (u + 1) v)).trans (add_le_add left (ih _))
    linarith

theorem linePower_norm (k : ℕ) (u v : ℤ) : ‖linePower k u v‖ ≤ 1 := by
  induction k generalizing u with
  | zero => by_cases eq : u = v <;> simp [linePower, eq]
  | succ k ih =>
    rw [linePower, norm_div]
    norm_num
    have h := (norm_add_le (linePower k (u - 1) v) (linePower k (u + 1) v)).trans
      (add_le_add (ih _) (ih _))
    linarith

noncomputable def paddedPower (N k u v : ℕ) : ℂ :=
  if h : u ≤ N ∧ v ≤ N then (generator N ^ k)
    ⟨u, Nat.lt_succ_of_le h.1⟩ ⟨v, Nat.lt_succ_of_le h.2⟩ else 0

private theorem finite_power_step (N k : ℕ) (i j : Site N) :
    (generator N ^ (k + 1)) i j =
      ((if 0 < i.val then paddedPower N k (i.val - 1) j.val else 0) +
        (if i.val < N then paddedPower N k (i.val + 1) j.val else 0)) / 2 := by
  classical
  rw [pow_succ', Matrix.mul_apply, ← adjacent_sum (fun u => paddedPower N k u j.val) i,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u _
  have within := ⟨Nat.le_of_lt_succ u.isLt, Nat.le_of_lt_succ j.isLt⟩
  by_cases adjacent : separation i u = 1
  · simp only [generator, if_pos adjacent, paddedPower, dif_pos within]
    ring
  · simp [generator, adjacent]

theorem paddedPower_stable (N k u v : ℕ) (margin : u + k ≤ N) (source : v ≤ N) :
    paddedPower N k u v = halfPower k u v := by
  classical
  induction k generalizing u with
  | zero =>
    rw [paddedPower, dif_pos ⟨by omega, source⟩, halfPower, pow_zero, Matrix.one_apply]
    have eq : (⟨u, Nat.lt_succ_of_le (by omega)⟩ : Site N) =
        ⟨v, Nat.lt_succ_of_le source⟩ ↔ u = v :=
      ⟨fun h => congrArg Fin.val h, Fin.ext⟩
    simp [eq]
  | succ k ih =>
    rw [paddedPower, dif_pos ⟨by omega, source⟩, finite_power_step, halfPower]
    simp only
    have right : paddedPower N k (u + 1) v = halfPower k (u + 1) v := ih _ (by omega)
    have left : paddedPower N k (u - 1) v = halfPower k (u - 1) v := ih _ (by omega)
    rw [if_pos (show u < N by omega), right, left]
    by_cases eq : u = 0 <;> simp [eq, show ¬ 0 < u ↔ u = 0 by omega]

theorem paddedPower_norm (N k u v : ℕ) : ‖paddedPower N k u v‖ ≤ 1 := by
  induction k generalizing u v with
  | zero =>
    unfold paddedPower
    split <;> simp [Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    unfold paddedPower
    split
    · rw [finite_power_step, norm_div]
      simp only [Complex.norm_ofNat]
      have l : ‖if 0 < u then paddedPower N k (u - 1) v else (0 : ℂ)‖ ≤ 1 := by
        split
        · exact ih _ _
        · simp
      have r : ‖if u < N then paddedPower N k (u + 1) v else (0 : ℂ)‖ ≤ 1 := by
        split
        · exact ih _ _
        · simp
      have h := (norm_add_le _ _).trans (add_le_add l r)
      linarith
    · simp

noncomputable def exponentialCoeff (z : ℝ) (k : ℕ) : ℂ :=
  (-Complex.I * (z : ℂ)) ^ k / (Nat.factorial k : ℂ)

noncomputable def halfAmplitude (z : ℝ) (u v : ℕ) : ℂ :=
  ∑' k, exponentialCoeff z k * halfPower k u v

noncomputable def lineAmplitude (z : ℝ) (u v : ℤ) : ℂ :=
  ∑' k, exponentialCoeff z k * linePower k u v

noncomputable def paddedAmplitude (N : ℕ) (z : ℝ) (u v : ℕ) : ℂ :=
  ∑' k, exponentialCoeff z k * paddedPower N k u v

private theorem coeff_summable (z : ℝ) : Summable (fun k => ‖exponentialCoeff z k‖) := by
  have scalar : Summable (fun k : ℕ => (-Complex.I * (z : ℂ)) ^ k / (Nat.factorial k : ℂ)) := by
    first | exact Complex.summable_pow_div_factorial _ |
      exact (Complex.hasSum_pow_div_factorial _).summable | exact?
  first | exact scalar.norm | exact?

private theorem coeff_product_summable (z : ℝ) (f : ℕ → ℂ) (bounded : ∀ k, ‖f k‖ ≤ 1) :
    Summable (fun k => exponentialCoeff z k * f k) := by
  apply Summable.of_norm_bounded (coeff_summable z)
  intro k
  rw [norm_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (bounded k) (norm_nonneg _)

theorem halfAmplitude_image (z : ℝ) (u v : ℕ) :
    halfAmplitude z u v = lineAmplitude z u v - lineAmplitude z u (-(v : ℤ) - 2) := by
  simp only [halfAmplitude, halfPower_image, mul_sub, lineAmplitude]
  exact tsum_sub
    (coeff_product_summable z _ (fun k => linePower_norm k _ _))
    (coeff_product_summable z _ (fun k => linePower_norm k _ _))

theorem paddedAmplitude_tendsto (z : ℝ) (u v : ℕ) :
    Tendsto (fun N => paddedAmplitude N z u v) atTop (𝓝 (halfAmplitude z u v)) := by
  have term (k : ℕ) :
      Tendsto (fun N => exponentialCoeff z k * paddedPower N k u v) atTop
        (𝓝 (exponentialCoeff z k * halfPower k u v)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (max (u + k) v)] with N ge
    rw [paddedPower_stable N k u v (le_max_left _ _ |>.trans ge)
      (le_max_right _ _ |>.trans ge)]
  have dominated : ∀ᶠ N : ℕ in atTop, ∀ k, ‖exponentialCoeff z k * paddedPower N k u v‖ ≤
      ‖exponentialCoeff z k‖ := Eventually.of_forall fun N k => by
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_left (paddedPower_norm N k u v) (norm_nonneg _)
  unfold paddedAmplitude halfAmplitude
  first
  | exact tendsto_tsum_of_dominated_convergence (coeff_summable z) term dominated
  | exact tendsto_tsum_of_dominated_convergence (fun k => ‖exponentialCoeff z k‖)
      (coeff_summable z) term dominated
  | exact?

theorem halfAmplitude_propagation {θ z : ℝ} (hθ : 0 < θ) (hz : 0 ≤ z) (u v : ℕ) :
    ‖halfAmplitude z u v‖ ≤ Real.exp (-θ * |(u : ℝ) - (v : ℝ)| + z * Real.sinh θ) := by
  apply le_of_tendsto (paddedAmplitude_tendsto z u v).norm
  filter_upwards [eventually_ge_atTop (max u v)] with N ge
  have hu := (le_max_left u v).trans ge
  have hv := (le_max_right u v).trans ge
  simp only [paddedAmplitude, paddedPower, dif_pos (And.intro hu hv), ← amplitudeSeries]
  exact finite_path_propagation N hθ hz ⟨u, Nat.lt_succ_of_le hu⟩ ⟨v, Nat.lt_succ_of_le hv⟩

end QuantumPath
