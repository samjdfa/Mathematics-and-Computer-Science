import QuantumPath.Commutator

namespace QuantumPath

open scoped BigOperators

noncomputable def modeAngle (N : ℕ) (r : Site N) : ℝ :=
  Real.pi * ((r.val : ℝ) + 1) / ((N : ℝ) + 2)

noncomputable def sineMode (N : ℕ) (r : Site N) (j : Site N) : ℂ :=
  (Real.sin (((j.val : ℝ) + 1) * modeAngle N r) : ℝ)

noncomputable def modeEigenvalue (N : ℕ) (r : Site N) : ℂ := Real.cos (modeAngle N r)

theorem modeAngle_mem (N : ℕ) (r : Site N) : modeAngle N r ∈ Set.Ioo 0 Real.pi := by
  have rle : (r.val : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt_succ r.isLt)
  refine ⟨by unfold modeAngle; positivity, ?_⟩
  unfold modeAngle
  apply (div_lt_iff₀ (by positivity)).2
  nlinarith [mul_lt_mul_of_pos_left (show (r.val : ℝ) + 1 < (N : ℝ) + 2 by linarith)
    Real.pi_pos]

private theorem rightGhost_zero (N : ℕ) (r : Site N) :
    Real.sin (((N : ℝ) + 2) * modeAngle N r) = 0 := by
  have angle : ((N : ℝ) + 2) * modeAngle N r = ((r.val + 1 : ℕ) : ℝ) * Real.pi := by
    unfold modeAngle
    push_cast
    field_simp <;> ring
  rw [angle, mul_comm]
  first | exact Real.sin_nat_mul_pi _ | simpa [mul_comm] using Real.sin_nat_mul_pi (r.val + 1) | exact?

/-- Each sampled sine is a finite-path eigenvector; the two ghost
vertices have value zero, so the boundary rows obey the same recurrence. -/
theorem sineMode_eigenvector (N : ℕ) (r : Site N) :
    (generator N).mulVec (sineMode N r) =
      fun j => modeEigenvalue N r * sineMode N r j := by
  classical
  funext j
  let θ := modeAngle N r
  have neighbors :
      ((generator N).mulVec (sineMode N r)) j =
        ((if 0 < j.val then (Real.sin ((((j.val - 1 : ℕ) : ℝ) + 1) * θ) : ℂ) else 0) +
          (if j.val < N then (Real.sin ((((j.val + 1 : ℕ) : ℝ) + 1) * θ) : ℂ) else 0)) / 2 := by
    unfold Matrix.mulVec dotProduct
    rw [← adjacent_sum (fun k => (Real.sin (((k : ℝ) + 1) * θ) : ℂ)) j, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    by_cases adjacent : separation j k = 1
    · simp only [generator, sineMode, if_pos adjacent, θ]
      ring
    · simp [generator, adjacent]
  have left :
      (if 0 < j.val then (Real.sin ((((j.val - 1 : ℕ) : ℝ) + 1) * θ) : ℂ) else 0) =
        (Real.sin ((j.val : ℝ) * θ) : ℂ) := by
    by_cases h : 0 < j.val
    · simp only [if_pos h, Nat.cast_sub (by omega : 1 ≤ j.val), Nat.cast_one, sub_add_cancel]
    · have eq : j.val = 0 := by omega
      simp [eq]
  have right :
      (if j.val < N then (Real.sin ((((j.val + 1 : ℕ) : ℝ) + 1) * θ) : ℂ) else 0) =
        (Real.sin (((j.val : ℝ) + 2) * θ) : ℂ) := by
    by_cases h : j.val < N
    · rw [if_pos h]
      push_cast
      congr 3 <;> ring
    · have eq : j.val = N := by have lt := j.isLt; omega
      simp [eq, θ, rightGhost_zero N r]
  rw [neighbors, left, right]
  change ((Real.sin ((j.val : ℝ) * θ) : ℂ) + (Real.sin (((j.val : ℝ) + 2) * θ) : ℂ)) / 2 =
    (Real.cos θ : ℂ) * (Real.sin (((j.val : ℝ) + 1) * θ) : ℂ)
  have lo : (j.val : ℝ) * θ = ((j.val : ℝ) + 1) * θ - θ := by ring
  have hi : ((j.val : ℝ) + 2) * θ = ((j.val : ℝ) + 1) * θ + θ := by ring
  rw [lo, hi, Real.sin_sub, Real.sin_add]
  push_cast
  ring

theorem generator_symmetric (N : ℕ) (i j : Site N) : generator N i j = generator N j i := by
  simp only [generator, separation_comm i j]

private theorem symmetric_product {V : Type} [Fintype V] (G : Matrix V V ℂ)
    (sym : ∀ i j, G i j = G j i) (u v : V → ℂ) :
    (∑ i, u i * G.mulVec v i) = ∑ j, G.mulVec u j * v j := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [sym i j]
  ring

theorem modeEigenvalue_injective (N : ℕ) : Function.Injective (modeEigenvalue N) := by
  intro r s h
  have eq : Real.cos (modeAngle N r) = Real.cos (modeAngle N s) := by
    exact_mod_cast h
  have cosStrict : StrictAntiOn Real.cos (Set.Icc 0 Real.pi) := by
    first | exact Real.strictAntiOn_cos | exact?
  have domain (r : Site N) : modeAngle N r ∈ Set.Icc 0 Real.pi :=
    Set.Ioo_subset_Icc_self (modeAngle_mem N r)
  have angles := cosStrict.injOn (domain r) (domain s) eq
  unfold modeAngle at angles
  have den : ((N : ℝ) + 2) ≠ 0 := ne_of_gt (by positivity)
  have pi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  apply Fin.ext
  have values : (r.val : ℝ) = s.val := by
    field_simp [den] at angles
    have mulZero : Real.pi * ((r.val : ℝ) - s.val) = 0 := by linarith only [angles]
    linarith [((mul_eq_zero.mp mulZero).resolve_left pi)]
  exact_mod_cast values

/-- Distinct sine modes have zero cross term by symmetry of the
generator and injectivity of its cosine eigenvalues. -/
theorem sineModes_orthogonal (N : ℕ) {r s : Site N} (different : r ≠ s) :
    ∑ i, sineMode N r i * sineMode N s i = 0 := by
  have eq := symmetric_product (generator N) (generator_symmetric N) (sineMode N r) (sineMode N s)
  rw [sineMode_eigenvector N r, sineMode_eigenvector N s] at eq
  have factored : modeEigenvalue N s * (∑ i, sineMode N r i * sineMode N s i) =
      modeEigenvalue N r * (∑ i, sineMode N r i * sineMode N s i) := by
    simp only [Finset.mul_sum]
    convert eq using 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  have zero : (modeEigenvalue N s - modeEigenvalue N r) *
      (∑ i, sineMode N r i * sineMode N s i) = 0 := by rw [sub_mul, factored, sub_self]
  exact (mul_eq_zero.mp zero).resolve_left
    (sub_ne_zero.mpr (fun same => different ((modeEigenvalue_injective N same).symm)))

end QuantumPath
