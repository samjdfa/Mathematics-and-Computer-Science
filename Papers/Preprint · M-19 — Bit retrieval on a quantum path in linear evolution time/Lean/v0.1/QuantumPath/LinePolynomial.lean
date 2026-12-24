import QuantumPath.LineFourier

namespace QuantumPath

open Filter MeasureTheory Set
open scoped BigOperators Topology

theorem linePower_translate (k : ℕ) (u v w : ℤ) :
    linePower k (u+w) (v+w) = linePower k u v := by
  induction k generalizing u v with
  | zero => simp [linePower]
  | succ k ih =>
    simp only [linePower]
    rw [show u+w-1 = (u-1)+w by ring, show u+w+1 = (u+1)+w by ring, ih, ih]

theorem linePower_even (k : ℕ) (u : ℤ) :
    linePower k (-u) 0 = linePower k u 0 := by
  induction k generalizing u with
  | zero => simp [linePower]
  | succ k ih =>
    simp only [linePower]
    rw [show -u-1 = -(u+1) by ring, show -u+1 = -(u-1) by ring, ih, ih, add_comm]

theorem linePower_support (k : ℕ) (u : ℤ) (outside : k < u.natAbs) :
    linePower k u 0 = 0 := by
  induction k generalizing u with
  | zero =>
    have h : u ≠ 0 := by intro eq; simp [eq] at outside
    simp [linePower, h]
  | succ k ih =>
    have right := Int.natAbs_add_le (u+1) (-1)
    have left := Int.natAbs_add_le (u-1) 1
    simp only [show u+1+(-1) = u by ring, show u-1+1 = u by ring,
      Int.natAbs_neg, Int.natAbs_one] at right left
    rw [linePower, ih (u-1) (by omega), ih (u+1) (by omega)]
    simp

noncomputable def linePartial (z : ℝ) (n : ℕ) (u : ℤ) : ℂ :=
  ∑ k ∈ Finset.range n, exponentialCoeff z k * linePower k u 0

theorem linePartial_support (z : ℝ) (n : ℕ) {u : ℤ} (outside : n ≤ u.natAbs) :
    linePartial z n u = 0 :=
  Finset.sum_eq_zero fun k hk => by
    rw [linePower_support k u ((Finset.mem_range.mp hk).trans_le outside), mul_zero]

theorem lineAmplitude_translate (z : ℝ) (u v : ℤ) :
    lineAmplitude z u v = lineAmplitude z (u-v) 0 := by
  unfold lineAmplitude
  apply tsum_congr
  intro k
  rw [← linePower_translate k (u-v) 0 v]
  ring_nf

theorem lineAmplitude_even (z : ℝ) (u : ℤ) :
    lineAmplitude z (-u) 0 = lineAmplitude z u 0 := by
  simp only [lineAmplitude, linePower_even]

theorem linePartial_tendsto (z : ℝ) (u : ℤ) :
    Tendsto (fun n => linePartial z n u) atTop (𝓝 (lineAmplitude z u 0)) := by
  have summable : Summable (fun k => exponentialCoeff z k * linePower k u 0) := by
    apply Summable.of_norm_bounded (g := fun k => |z|^k/(Nat.factorial k : ℝ))
    · first | exact Real.summable_pow_div_factorial _ | exact?
    · intro k
      rw [norm_mul]
      have norm : ‖exponentialCoeff z k‖ = |z|^k/(Nat.factorial k : ℝ) := by
        simp [exponentialCoeff, norm_div, norm_pow, norm_mul, Complex.norm_I,
          Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (linePower_norm k u 0) (norm_nonneg _)).trans_eq
        (by rw [mul_one, norm])
  exact summable.hasSum.tendsto_sum_nat

/-- A common spatial exponential bound for all finite exponential
polynomials. It follows from the finite support of each walk power. -/
theorem linePartial_spatial_bound (z θ : ℝ) (hθ : 0 ≤ θ) (n : ℕ) (u : ℤ) :
    ‖linePartial z n u‖ ≤ Real.exp (-θ*(u.natAbs : ℝ) + |z|*Real.exp θ) := by
  unfold linePartial
  have bound (k : ℕ) :
      ‖exponentialCoeff z k * linePower k u 0‖ ≤
        Real.exp (-θ*(u.natAbs : ℝ)) *
          ((|z|*Real.exp θ)^k/(Nat.factorial k : ℝ)) := by
    by_cases out : k < u.natAbs
    · rw [linePower_support k u out, mul_zero, norm_zero]
      positivity
    · have le : (u.natAbs : ℝ) ≤ k := by exact_mod_cast (le_of_not_gt out)
      have hExp : 1 ≤ Real.exp (-θ*(u.natAbs : ℝ)) * Real.exp θ ^ k := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left le hθ]
      have norm : ‖exponentialCoeff z k‖ = |z|^k/(Nat.factorial k : ℝ) := by
        simp [exponentialCoeff, norm_div, norm_pow, norm_mul, Complex.norm_I,
          Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ |z|^k/(Nat.factorial k : ℝ) := by
          rw [norm_mul, norm, ← mul_one (|z|^k/(Nat.factorial k : ℝ))]
          exact mul_le_mul_of_nonneg_left (linePower_norm k u 0) (by positivity)
        _ ≤ (|z|^k/(Nat.factorial k : ℝ)) *
            (Real.exp (-θ*(u.natAbs : ℝ))*Real.exp θ^k) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hExp (by positivity :
            0 ≤ |z|^k/(Nat.factorial k : ℝ))
        _ = _ := by rw [mul_pow]; ring
  have hsum := norm_sum_le (Finset.range n) (fun k => exponentialCoeff z k * linePower k u 0)
  have series : (∑ k ∈ Finset.range n, (|z|*Real.exp θ)^k/(Nat.factorial k : ℝ)) ≤
      Real.exp (|z|*Real.exp θ) := by
    have sum : Summable (fun k : ℕ => (|z|*Real.exp θ)^k/(Nat.factorial k : ℝ)) := by
      first | exact Real.summable_pow_div_factorial _ | exact?
    exact (sum.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq (by
      first | exact (Real.exp_eq_tsum_div _).symm | exact?)
  calc
    _ ≤ ∑ k ∈ Finset.range n, ‖exponentialCoeff z k * linePower k u 0‖ := hsum
    _ ≤ _ := by
      simp only [Real.exp_add]
      rw [Finset.mul_sum] at *
      exact (Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) => bound k).trans
        (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left series (Real.exp_nonneg _))

theorem lineAmplitude_spatial_bound (z θ : ℝ) (hθ : 0 ≤ θ) (u : ℤ) :
    ‖lineAmplitude z u 0‖ ≤ Real.exp (-θ*(u.natAbs : ℝ) + |z|*Real.exp θ) :=
  le_of_tendsto (linePartial_tendsto z u).norm
    (Eventually.of_forall fun n => linePartial_spatial_bound z θ hθ n u)

theorem halfAmplitude_shifted_image (z : ℝ) (u b : ℕ) :
    halfAmplitude z u b = lineAmplitude z ((u : ℤ)-b) 0 -
      lineAmplitude z ((u : ℤ)+b+2) 0 := by
  rw [halfAmplitude_image, lineAmplitude_translate z (u : ℤ) (b : ℤ),
    lineAmplitude_translate z (u : ℤ) (-(b : ℤ)-2)]
  congr 1
  ring

/-- Laurent expansion of the k-th cosine power. Each sum is finite
by walk support, although writing it as a series makes the shifts
under the recurrence transparent. -/
theorem linePower_laurent (k : ℕ) (t : ℝ) :
    (∑' u : ℤ, linePower k u 0 * lineCharacter u t) = (Real.cos t : ℂ)^k := by
  have finite (k : ℕ) (shift : ℤ) : Summable (fun u : ℤ =>
      linePower k (u+shift) 0 * lineCharacter u t) := by
    have support : (Function.support (fun u : ℤ =>
        linePower k (u+shift) 0 * lineCharacter u t)).Finite := by
      apply (Set.finite_Icc (a := -(k : ℤ)-shift) (b := (k : ℤ)-shift)).subset
      intro u hu
      have nz : linePower k (u+shift) 0 ≠ 0 := by
        intro zero
        exact hu (by simp [zero])
      have le : (u+shift).natAbs ≤ k := by
        by_contra! fail
        exact nz (linePower_support k (u+shift) fail)
      have low : -(k : ℤ) ≤ u+shift := by omega
      have high : u+shift ≤ (k : ℤ) := by omega
      exact ⟨by omega, by omega⟩
    exact summable_of_finite_support support
  induction k with
  | zero =>
    rw [tsum_eq_single 0]
    · simp [linePower, lineCharacter]
    · intro j hj; simp [linePower, hj]
  | succ k ih =>
    have shift (s : ℤ) :
        (∑' u : ℤ, linePower k (u+s) 0 * lineCharacter u t) =
          lineCharacter (-s) t * ∑' u : ℤ, linePower k u 0 * lineCharacter u t := by
      let e : ℤ ≃ ℤ := Equiv.addRight (-s)
      rw [← e.tsum_eq (fun u => linePower k (u+s) 0 * lineCharacter u t)]
      have eq (u : ℤ) : linePower k (e u+s) 0 * lineCharacter (e u) t =
          lineCharacter (-s) t*(linePower k u 0*lineCharacter u t) := by
        simp only [e, Equiv.addRight_apply, neg_add_cancel_right, lineCharacter_add]
        ring
      simp only [eq, tsum_mul_left]
    have plus := finite k 1
    have minus := finite k (-1)
    simp only [Int.add_neg_eq_sub] at minus
    have one : (∑' u : ℤ, linePower (k+1) u 0 * lineCharacter u t) =
        ((∑' u : ℤ, linePower k (u-1) 0 * lineCharacter u t) +
          (∑' u : ℤ, linePower k (u+1) 0 * lineCharacter u t))/2 := by
      unfold linePower
      simp only [add_mul, div_mul_eq_mul_div]
      rw [tsum_div_const, minus.tsum_add plus]
    rw [one, ← Int.add_neg_eq_sub, shift (-1), shift 1, ih, neg_neg, pow_succ]
    have c := cos_times_character 0 t
    simp [lineCharacter, zero_sub] at c
    rw [c]
    ring

end QuantumPath
