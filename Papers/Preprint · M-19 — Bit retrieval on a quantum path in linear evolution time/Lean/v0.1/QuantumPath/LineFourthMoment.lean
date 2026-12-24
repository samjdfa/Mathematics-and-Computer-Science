import QuantumPath.AngularDerivative

namespace QuantumPath

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate Topology

theorem realPart_integral {f : ℝ → ℂ} {a b : ℝ} (h : IntervalIntegrable f volume a b) :
    (∫ t in a..b, f t).re = ∫ t in a..b, (f t).re := by
  first
  | exact (Complex.reCLM.intervalIntegral_comp_comm h).symm
  | exact Complex.reCLM.intervalIntegral_comp_comm h
  | unfold intervalIntegral
    rw [Complex.sub_re]
    congr 1
    · exact (Complex.reCLM.integral_comp_comm h.1).symm
    · exact (Complex.reCLM.integral_comp_comm h.2).symm

theorem finite_fourth_moment_parseval (z : ℝ) (n : ℕ) :
    (∫ t in -Real.pi..Real.pi, ‖angleSecond z t n‖^2) =
      (2*Real.pi) * ∑' u : ℤ, (u.natAbs : ℝ)^4 * ‖linePartial z (n+2) u‖^2 := by
  let s := Finset.Icc (-((n+2 : ℕ) : ℤ)) (n+2 : ℕ)
  let a (u : ℤ) := -((u : ℂ)^2)*linePartial z (n+2) u
  have point (t : ℝ) : (∑ u ∈ s, a u*lineCharacter u t) = angleSecond z t n :=
    (angleSecond_coefficients z t n).symm
  have cont : Continuous (fun t : ℝ => angleSecond z t n) := by
    unfold angleSecond anglePoly truncatedExp
    fun_prop
  have square (u : ℤ) : ‖a u‖^2 = (u.natAbs : ℝ)^4 * ‖linePartial z (n+2) u‖^2 := by
    unfold a
    rw [norm_mul, norm_neg, norm_pow, Complex.norm_intCast, mul_pow, ← pow_mul]
    norm_num
  have eq := finite_line_parseval s a
  simp only [point, Complex.mul_conj, Complex.normSq_eq_norm_sq] at eq
  have re := congrArg Complex.re eq
  rw [realPart_integral (by exact (Complex.continuous_ofReal.comp (cont.norm.pow 2)).intervalIntegrable)] at re
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_ofNat, Complex.re_sum, Complex.im_sum, mul_zero, zero_mul, sub_zero, square] at re
  rw [re, tsum_eq_sum (s := s)]
  intro u hu
  have notInside : (u : ℤ) < -((n+2 : ℕ) : ℤ) ∨ ((n+2 : ℕ) : ℤ) < u := by
    simpa [s, Finset.mem_Icc, not_and_or, not_le, or_comm] using hu
  rw [linePartial_support z (n+2) (by omega)]
  simp

private theorem summable_int_geometric_abs {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) :
    Summable (fun i : ℤ => q^i.natAbs) := by
  have h := summable_geometric_of_lt_one q0 q1
  first
  | apply summable_int_iff_summable_nat_and_neg.mpr
    exact ⟨by simpa using h, by simpa using h⟩
  | exact?

/-- The fourth moments of the exponential polynomial coefficients
converge by the uniform positional majorant. -/
theorem fourth_sums_tendsto (z : ℝ) :
    Tendsto (fun n => ∑' u : ℤ, (u.natAbs : ℝ)^4*‖linePartial z (n+2) u‖^2)
      atTop (𝓝 (∑' u : ℤ, (u.natAbs : ℝ)^4*‖lineAmplitude z u 0‖^2)) := by
  let g (u : ℤ) := Real.exp (2*|z|*Real.exp 3) * Real.exp (-2 : ℝ)^u.natAbs
  have small : Real.exp (-2 : ℝ) < 1 := by
    simpa using Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < 0)
  have sum : Summable g := (summable_int_geometric_abs (Real.exp_nonneg _) small).mul_left _
  have bnd (n : ℕ) (u : ℤ) :
      ‖(u.natAbs : ℝ)^4*‖linePartial z (n+2) u‖^2‖ ≤ g u := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have prob := pow_le_pow_left₀ (norm_nonneg _)
      (linePartial_spatial_bound z 3 (by norm_num) (n+2) u) 2
    have v : (u.natAbs : ℝ) ≤ Real.exp u.natAbs := by linarith [Real.add_one_le_exp (u.natAbs : ℝ)]
    have pos := pow_le_pow_left₀ (show 0 ≤ (u.natAbs : ℝ) by positivity) v 4
    calc
      _ ≤ Real.exp u.natAbs ^ 4 *
          (Real.exp (-3*(u.natAbs : ℝ)+|z|*Real.exp 3))^2 :=
            mul_le_mul pos prob (sq_nonneg _) (by positivity)
      _ = _ := by
        rw [← Real.exp_nat_mul, pow_two, ← Real.exp_add, ← Real.exp_add]
        unfold g
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
  have shift : Tendsto (fun n : ℕ => n+2) atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [eventually_ge_atTop m] with n h
    omega
  have point (u : ℤ) :=
    (((linePartial_tendsto z u).comp shift).norm.pow 2).const_mul ((u.natAbs : ℝ)^4)
  first | exact tendsto_tsum_of_dominated_convergence sum point (Eventually.of_forall bnd)
        | exact tendsto_tsum_of_dominated_convergence g sum point (Eventually.of_forall bnd) | exact?

theorem angular_integrals_tendsto (z : ℝ) :
    Tendsto (fun n => ∫ t in -Real.pi..Real.pi, ‖angleSecond z t n‖^2) atTop
      (𝓝 (∫ t in -Real.pi..Real.pi,
        z^2*(Real.cos t)^2 + z^4*(Real.sin t)^4)) := by
  have point (t : ℝ) : Tendsto (fun n => ‖angleSecond z t n‖^2) atTop
      (𝓝 (z^2*(Real.cos t)^2 + z^4*(Real.sin t)^4)) := by
    have h := (angleSecond_tendsto z t).norm.pow 2
    have phase : ‖Complex.exp (-Complex.I*(z : ℂ)*(Real.cos t : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re, Complex.mul_im]
    rw [norm_mul, phase, mul_one] at h
    have eq : Complex.I*(z : ℂ)*(Real.cos t : ℂ) - (z : ℂ)^2*(Real.sin t : ℂ)^2 =
        Complex.I*(↑(z*Real.cos t : ℝ) : ℂ) - ↑(z^2*(Real.sin t)^2 : ℝ) := by push_cast; ring
    rw [eq, fourth_fourier_integrand] at h
    exact h
  let M := ((|z|+z^2)*Real.exp |z|)^2
  have bound (n : ℕ) (t : ℝ) : ‖‖angleSecond z t n‖^2‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (angleSecond_bound z t n) 2
  have meas (n : ℕ) : Continuous (fun t => ‖angleSecond z t n‖^2) := by
    unfold angleSecond anglePoly truncatedExp
    fun_prop
  have pq : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  simp only [intervalIntegral.integral_of_le pq]
  first
  | apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => M)
    · exact Eventually.of_forall fun n => (meas n).aestronglyMeasurable
    · exact (integrable_const M).restrict
    · exact Eventually.of_forall fun n => ae_of_all _ (bound n)
    · exact ae_of_all _ point
  | exact?

/-- Exact fourth moment of the full-line walk, including both terms
from the angular second derivative. -/
theorem full_line_fourth_moment (z : ℝ) :
    (∑' u : ℤ, (u.natAbs : ℝ)^4 * ‖lineAmplitude z u 0‖^2) =
      z^2/2 + 3*z^4/8 := by
  let A := ∑' u : ℤ, (u.natAbs : ℝ)^4 * ‖lineAmplitude z u 0‖^2
  have lim := (fourth_sums_tendsto z).const_mul (2*Real.pi)
  have matchTerms :
      (fun n => (2*Real.pi)*∑' u : ℤ, (u.natAbs : ℝ)^4*‖linePartial z (n+2) u‖^2) =
        fun n => ∫ t in -Real.pi..Real.pi, ‖angleSecond z t n‖^2 :=
    funext (fun n => (finite_fourth_moment_parseval z n).symm)
  rw [matchTerms] at lim
  have eq := tendsto_nhds_unique lim (angular_integrals_tendsto z)
  have conclusion := fourth_line_integral z
  rw [← eq] at conclusion
  have nz : 2*Real.pi ≠ 0 := by positivity
  change (1/(2*Real.pi)) * ((2*Real.pi)*A) = _ at conclusion
  convert conclusion using 1
  field_simp [nz]

noncomputable def fourthLineWeight (z : ℝ) (u : ℤ) : ℝ :=
  (u.natAbs : ℝ)^4 * ‖lineAmplitude z u 0‖^2

theorem fourthLineWeight_summable (z : ℝ) : Summable (fourthLineWeight z) := by
  let g (u : ℤ) := Real.exp (2*|z|*Real.exp 3) * Real.exp (-2 : ℝ)^u.natAbs
  have ratio : Real.exp (-2 : ℝ) < 1 := by
    simpa using Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < 0)
  apply Summable.of_nonneg_of_le (fun u => by unfold fourthLineWeight; positivity) _
    ((summable_int_geometric_abs (Real.exp_nonneg _) ratio).mul_left _ : Summable g)
  intro u
  have v : (u.natAbs : ℝ) ≤ Real.exp u.natAbs := by linarith [Real.add_one_le_exp (u.natAbs : ℝ)]
  calc
    _ ≤ (Real.exp u.natAbs)^4 * (Real.exp (-3*(u.natAbs : ℝ)+|z|*Real.exp 3))^2 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) v _) (pow_le_pow_left₀ (norm_nonneg _)
        (lineAmplitude_spatial_bound z 3 (by norm_num) u) _) (sq_nonneg _) (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul, pow_two, ← Real.exp_add, ← Real.exp_add]
      unfold g
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

private theorem sum_range_injected_le (f : ℤ → ℝ) (fn : ∀ u, 0 ≤ f u)
    (fs : Summable f) (g : ℕ ↪ ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range n, f (g k) ≤ ∑' u, f u := by
  rw [← Finset.sum_map]
  exact fs.sum_le_tsum _ (fun j _ => fn j)

private theorem symmetric_positive_tail (f : ℤ → ℝ) (even : ∀ i, f (-i) = f i)
    (nonneg : ∀ i, 0 ≤ f i) (sum : Summable f) (b : ℕ) (bp : 0 < b) :
    2*(∑' k : ℕ, f ((k : ℤ)+b)) ≤ ∑' u, f u := by
  let pos : ℕ ↪ ℤ := ⟨fun k => (k : ℤ)+b, by intro x y h; omega⟩
  let neg : ℕ ↪ ℤ := ⟨fun k => -((k : ℤ)+b), by intro x y h; omega⟩
  have bound (n : ℕ) : 2*(∑ k ∈ Finset.range n, f (pos k)) ≤ ∑' u, f u := by
    let p := (Finset.range n).map pos
    let q := (Finset.range n).map neg
    have disj : Disjoint p q := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨u, _, eu⟩ := Finset.mem_map.mp hx
      obtain ⟨v, _, ev⟩ := Finset.mem_map.mp hy
      change (u : ℤ)+b = x at eu
      change -((v : ℤ)+b) = x at ev
      omega
    have eq : ∑ x ∈ p ∪ q, f x = 2*(∑ k ∈ Finset.range n, f (pos k)) := by
      rw [Finset.sum_union disj]
      simp only [p, q, Finset.sum_map]
      have eqv (k : ℕ) : f (neg k) = f (pos k) := even _
      simp only [eqv]
      ring
    rw [← eq]
    exact sum.sum_le_tsum _ (fun j _ => nonneg j)
  have lhs : Summable (fun k : ℕ => f (pos k)) := sum.comp_injective pos.injective
  exact le_of_tendsto (lhs.hasSum.tendsto_sum_nat.const_mul 2) (Eventually.of_forall bound)

/-- The reflected term consumes only the positive half of the
symmetric line moment. This yields the coefficient 3, rather than
4, in the half-line fourth-moment estimate. -/
theorem half_line_fourth_moment (b : ℕ) (z : ℝ) :
    (∑' u : ℕ, displacement u b^4 * ‖halfAmplitude z u b‖^2) ≤
      (3/2)*z^2 + (9/8)*z^4 := by
  let f := fourthLineWeight z
  let L : ℝ := ∑' k : ℤ, f k
  let g : ℕ ↪ ℤ := ⟨fun u => (u : ℤ)-b, by intro i j h; omega⟩
  let h : ℕ ↪ ℤ := ⟨fun u => (u : ℤ)+(b+2 : ℕ), by intro i j h; omega⟩
  have nonneg (u : ℤ) : 0 ≤ f u := by unfold f fourthLineWeight; positivity
  have summable := fourthLineWeight_summable z
  have sg : Summable (fun u : ℕ => f (g u)) := summable.comp_injective g.injective
  have sh : Summable (fun u : ℕ => f (h u)) := summable.comp_injective h.injective
  have first : (∑' u : ℕ, f (g u)) ≤ L :=
    le_of_tendsto sg.hasSum.tendsto_sum_nat
      (Eventually.of_forall (sum_range_injected_le f nonneg summable g))
  have second : 2*(∑' u : ℕ, f (h u)) ≤ L := by
    apply symmetric_positive_tail f _ nonneg summable (b+2) (by omega)
    intro i
    simp [f, fourthLineWeight, lineAmplitude_even]
  have weight (u : ℕ) : displacement u b = ((g u).natAbs : ℝ) := by
    unfold displacement
    rw [Int.cast_natAbs]
    congr 1
    simp [g]
  have weight' (u : ℕ) : displacement u b ≤ ((h u).natAbs : ℝ) := by
    rw [Int.cast_natAbs]
    have eq : ((h u : ℤ) : ℝ) = (u : ℝ)+b+2 := by simp [h]; ring
    rw [eq, abs_of_nonneg (by positivity)]
    unfold displacement
    exact abs_le.mpr ⟨by linarith [show 0 ≤ (u : ℝ) by positivity],
      by linarith [show 0 ≤ (b : ℝ) by positivity]⟩
  have each (u : ℕ) :
      displacement u b^4*‖halfAmplitude z u b‖^2 ≤ 2*f (g u)+2*f (h u) := by
    let a := ‖lineAmplitude z (g u) 0‖
    let c := ‖lineAmplitude z (h u) 0‖
    have image : ‖halfAmplitude z u b‖ ≤ a+c := by
      rw [halfAmplitude_shifted_image]
      simpa [a, c, g, h, Int.natCast_add, add_assoc] using norm_sub_le
        (lineAmplitude z ((u : ℤ)-b) 0) (lineAmplitude z ((u : ℤ)+b+2) 0)
    have sq := pow_le_pow_left₀ (norm_nonneg _) image 2
    have normbound : ‖halfAmplitude z u b‖^2 ≤ 2*a^2+2*c^2 := by nlinarith [sq_nonneg (a-c)]
    calc
      _ ≤ displacement u b^4 * (2*a^2+2*c^2) := mul_le_mul_of_nonneg_left normbound (by positivity)
      _ = 2*((g u).natAbs : ℝ)^4*a^2 + 2*displacement u b^4*c^2 := by rw [← weight u]; ring
      _ ≤ _ := by
        have wle := pow_le_pow_left₀ (abs_nonneg _) (weight' u) 4
        exact add_le_add_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left wle (by norm_num)) (sq_nonneg _)) _
  have sf : Summable (fun u : ℕ => 2*f (g u)+2*f (h u)) := (sg.mul_left _).add (sh.mul_left _)
  have sp : Summable (fun u : ℕ => displacement u b^4 * ‖halfAmplitude z u b‖^2) :=
    Summable.of_nonneg_of_le (fun _ => by unfold displacement; positivity) each sf
  have total := sp.tsum_le_tsum each sf
  rw [(sg.mul_left (2 : ℝ)).tsum_add (sh.mul_left 2), tsum_mul_left, tsum_mul_left] at total
  have eq : L = z^2/2 + 3*z^4/8 := full_line_fourth_moment z
  linarith

end QuantumPath
