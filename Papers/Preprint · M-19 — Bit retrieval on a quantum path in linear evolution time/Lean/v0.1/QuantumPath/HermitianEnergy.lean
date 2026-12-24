import QuantumPath.CommutatorNorm
import QuantumPath.WeightedEvolution

namespace QuantumPath

open scoped BigOperators ComplexConjugate

noncomputable def hermitianPart {V : Type} (D : Matrix V V ℂ) (i j : V) : ℂ :=
  (D i j + conj (D j i)) / 2

noncomputable def weightedRate (N : ℕ) (θ : ℝ) : Matrix (Site N) (Site N) ℂ :=
  (-Complex.I) • weightedGenerator N θ

theorem weightedRate_hermitian_entry {N : ℕ} (θ : ℝ) (i j : Site N) :
    hermitianPart (weightedRate N θ) i j =
      if separation i j = 1 then
        -Complex.I * ((Real.sinh (θ * ((i.val : ℝ) - j.val)) : ℝ) : ℂ) / 2
      else 0 := by
  unfold hermitianPart weightedRate
  simp only [Matrix.smul_apply, smul_eq_mul, weightedGenerator, generator, separation_comm j i]
  by_cases h : separation i j = 1
  · simp only [if_pos h, positionWeight, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
    rw [Real.sinh_eq, show θ * ((j.val : ℝ) - i.val) = -(θ * ((i.val : ℝ) - j.val)) by ring]
    push_cast
    ring
  · simp [h]

theorem weightedRate_hermitian_norm {N : ℕ} (θ : ℝ) (i j : Site N) :
    ‖hermitianPart (weightedRate N θ) i j‖ =
      if separation i j = 1 then |Real.sinh θ| / 2 else 0 := by
  rw [weightedRate_hermitian_entry]
  by_cases h : separation i j = 1
  · simp only [if_pos h, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul]
    have two : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [two]
    rcases separation_eq_one.mp h with right | left
    · have d : (i.val : ℝ) - j.val = 1 := by
        have cast : (j.val : ℝ) + 1 = i.val := by exact_mod_cast right
        linarith
      simp [d, Real.norm_eq_abs]
    · have d : (i.val : ℝ) - j.val = -1 := by
        have cast : (i.val : ℝ) + 1 = j.val := by exact_mod_cast left
        linarith
      simp [d, mul_neg, Real.sinh_neg, Real.norm_eq_abs]
  · simp [h]

private theorem quadratic_re_bound {V : Type} [Fintype V] (D : Matrix V V ℂ)
    (v : V → ℂ) (a : ℝ)
    (row : ∀ i, ∑ j, ‖hermitianPart D i j‖ ≤ a)
    (col : ∀ j, ∑ i, ‖hermitianPart D i j‖ ≤ a) :
    (∑ i, ∑ j, (conj (v i) * D i j * v j).re) ≤ a * (∑ i, ‖v i‖ ^ 2) := by
  let Q (i j : V) := (conj (v i) * D i j * v j).re
  let P (i j : V) := (conj (v i) * hermitianPart D i j * v j).re
  let w (i j : V) := ‖hermitianPart D i j‖
  let m (i : V) := ‖v i‖ ^ 2
  have symmetry (i j : V) : Q i j + Q j i = 2 * P i j := by
    change _ = 2 * (conj (v i) * ((D i j + conj (D j i)) / 2) * v j).re
    rw [show (D i j + conj (D j i)) / (2 : ℂ) =
      (D i j + conj (D j i)) * ((1 / 2 : ℝ) : ℂ) by
      norm_num [div_eq_mul_inv]]
    simp only [Q, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have total : (∑ i, ∑ j, Q i j) = ∑ i, ∑ j, P i j := by
    have swap : (∑ i, ∑ j, Q j i) = ∑ i, ∑ j, Q i j := Finset.sum_comm
    have eq : (∑ i, ∑ j, Q i j + Q j i) = ∑ i, ∑ j, 2 * P i j := by
      simp only [symmetry]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, swap] at eq
    linarith
  have term (i j : V) : P i j ≤ w i j * (m i + m j) / 2 := by
    have re := Complex.re_le_norm (conj (v i) * hermitianPart D i j * v j)
    simp only [norm_mul, Complex.norm_conj] at re
    have amgm : ‖v i‖ * ‖v j‖ ≤ (m i + m j) / 2 := by
      dsimp [m]
      nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)]
    calc
      _ ≤ ‖v i‖ * w i j * ‖v j‖ := re
      _ = w i j * (‖v i‖ * ‖v j‖) := by ring
      _ ≤ w i j * ((m i + m j) / 2) := mul_le_mul_of_nonneg_left amgm (norm_nonneg _)
      _ = _ := by ring
  change (∑ i, ∑ j, Q i j) ≤ a * (∑ i, m i)
  rw [total]
  calc
    _ ≤ ∑ i, ∑ j, w i j * (m i + m j) / 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => term i j
    _ = ((∑ i, (∑ j, w i j) * m i) + (∑ j, (∑ i, w i j) * m j)) / 2 := by
      simp only [← Finset.sum_div, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 2
      rw [Finset.sum_comm]
      simp [Finset.sum_mul]
    _ ≤ _ := by
      have h₁ := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset V)) =>
        mul_le_mul_of_nonneg_right (row i) (sq_nonneg ‖v i‖))
      have h₂ := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset V)) =>
        mul_le_mul_of_nonneg_right (col j) (sq_nonneg ‖v j‖))
      rw [← Finset.mul_sum] at h₁ h₂
      change (∑ i, (∑ j, w i j) * m i) ≤ a * ∑ i, m i at h₁
      change (∑ j, (∑ i, w i j) * m j) ≤ a * ∑ j, m j at h₂
      linarith

theorem weighted_energy_rate (N : ℕ) (θ : ℝ) (v : Site N → ℂ) :
    (∑ i, ∑ j, (conj (v i) * weightedRate N θ i j * v j).re) ≤
      |Real.sinh θ| * ∑ i, ‖v i‖ ^ 2 := by
  have row (i : Site N) :
      (∑ j, ‖hermitianPart (weightedRate N θ) i j‖) ≤ |Real.sinh θ| := by
    simp only [weightedRate_hermitian_norm]
    rw [adjacent_sum (fun _ => |Real.sinh θ| / 2) i]
    split <;> split <;> linarith only [abs_nonneg (Real.sinh θ)]
  have col (j : Site N) :
      (∑ i, ‖hermitianPart (weightedRate N θ) i j‖) ≤ |Real.sinh θ| := by
    simp only [weightedRate_hermitian_norm, separation_comm _ j]
    simpa only [weightedRate_hermitian_norm] using row j
  exact quadratic_re_bound _ v _ row col

end QuantumPath
