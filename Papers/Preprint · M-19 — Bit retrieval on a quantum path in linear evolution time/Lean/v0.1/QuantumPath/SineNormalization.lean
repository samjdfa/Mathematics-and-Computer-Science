import QuantumPath.SineModes

namespace QuantumPath

open scoped BigOperators

private theorem telescoping_real (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (f (j + 1) - f j)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private theorem trig_full_turn (n : ℕ) :
    Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 ∧
      Real.cos ((n : ℝ) * (2 * Real.pi)) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add, Real.cos_add]
    simp [ih.1, ih.2, Real.sin_two_pi, Real.cos_two_pi]

/-- The real squared norm of a sampled sine mode is exactly (N+2)/2.
The cosine sum telescopes between the two ghost endpoints. -/
theorem sineMode_norm_sq (N : ℕ) (r : Site N) :
    (∑ j : Site N, (sineMode N r j).re ^ 2) = ((N : ℝ) + 2) / 2 := by
  let θ := modeAngle N r
  let g := fun j : ℕ => Real.sin ((2 * (j : ℝ) + 1) * θ)
  have sinPos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi
    (modeAngle_mem N r).1 (modeAngle_mem N r).2
  have ghost : (2 * ((N + 1 : ℕ) : ℝ) + 1) * θ =
      ((r.val + 1 : ℕ) : ℝ) * (2 * Real.pi) - θ := by
    dsimp [θ, modeAngle]
    push_cast
    field_simp <;> ring
  have first : g 0 = Real.sin θ := by simp [g]
  have last : g (N + 1) = -Real.sin θ := by
    unfold g
    rw [ghost, Real.sin_sub, (trig_full_turn (r.val + 1)).1, (trig_full_turn (r.val + 1)).2]
    ring
  have term (j : ℕ) : g (j + 1) - g j =
      2 * Real.sin θ * Real.cos (2 * (((j : ℝ) + 1) * θ)) := by
    unfold g
    push_cast
    have h₁ : (2 * ((j : ℝ) + 1) + 1) * θ = 2 * (((j : ℝ) + 1) * θ) + θ := by ring
    have h₂ : (2 * (j : ℝ) + 1) * θ = 2 * (((j : ℝ) + 1) * θ) - θ := by ring
    rw [h₁, h₂, Real.sin_add, Real.sin_sub]
    ring
  have cosSum : (∑ j ∈ Finset.range (N + 1), Real.cos (2 * (((j : ℝ) + 1) * θ))) = -1 := by
    have h := telescoping_real g (N + 1)
    simp only [term, ← Finset.mul_sum, first, last] at h
    have eq : 2 * Real.sin θ *
        ((∑ j ∈ Finset.range (N + 1), Real.cos (2 * (((j : ℝ) + 1) * θ))) + 1) = 0 := by
      rw [mul_add, h, mul_one]
      ring
    have cancel := (mul_eq_zero.mp eq).resolve_left (by positivity : 2 * Real.sin θ ≠ 0)
    linarith
  have square (x : ℝ) : 2 * (Real.sin x) ^ 2 = 1 - Real.cos (2 * x) := by
    rw [two_mul, Real.cos_add]
    nlinarith only [Real.sin_sq_add_cos_sq x]
  simp only [sineMode, Complex.ofReal_re]
  change (∑ j : Fin (N + 1), Real.sin (((j.val : ℝ) + 1) * θ) ^ 2) = _
  rw [Fin.sum_univ_eq_sum_range]
  have h :
      2 * (∑ j ∈ Finset.range (N + 1), Real.sin (((j : ℝ) + 1) * θ) ^ 2) =
        ((N : ℝ) + 1) - (∑ j ∈ Finset.range (N + 1), Real.cos (2 * (((j : ℝ) + 1) * θ))) := by
    rw [Finset.mul_sum]
    simp only [square, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
    simp
  rw [cosSum] at h
  linarith

/-- The normalized sine matrix from the supplement. -/
noncomputable def sineMatrix (N : ℕ) : Matrix (Site N) (Site N) ℝ :=
  fun j r => Real.sqrt (2 / ((N : ℝ) + 2)) * (sineMode N r j).re

theorem sineMatrix_orthonormal (N : ℕ) :
    (sineMatrix N).transpose * sineMatrix N = 1 := by
  classical
  ext r s
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, sineMatrix]
  let c := Real.sqrt (2 / ((N : ℝ) + 2))
  change (∑ j, (c * (sineMode N r j).re) * (c * (sineMode N s j).re)) = _
  have eq : (∑ j, (c * (sineMode N r j).re) * (c * (sineMode N s j).re)) =
      c ^ 2 * ∑ j, (sineMode N r j).re * (sineMode N s j).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [eq, Matrix.one_apply]
  by_cases same : r = s
  · subst s
    rw [if_pos rfl]
    simp only [← pow_two, sineMode_norm_sq, c,
      Real.sq_sqrt (show 0 ≤ 2 / ((N : ℝ) + 2) by positivity)]
    field_simp [show ((N : ℝ) + 2) ≠ 0 by positivity] <;> ring
  · rw [if_neg same]
    have ortho := congrArg Complex.re (sineModes_orthogonal N same)
    simp only [Complex.re_sum, Complex.mul_re, sineMode, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] at ortho
    simpa only [sineMode, Complex.ofReal_re, ortho, mul_zero]

theorem sineMatrix_resolution (N : ℕ) : sineMatrix N * (sineMatrix N).transpose = 1 := by
  first | exact Matrix.mul_eq_one_comm.mp (sineMatrix_orthonormal N) | exact?

end QuantumPath
