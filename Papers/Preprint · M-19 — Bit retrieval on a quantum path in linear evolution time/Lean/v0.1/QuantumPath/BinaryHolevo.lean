import QuantumPath.MeasuredRelativeEntropy

namespace QuantumPath

open Set
open scoped BigOperators

variable {I R T S : Type} [Fintype I] [DecidableEq I] [Fintype R] [Fintype T] [Fintype S]

noncomputable def eigenEntropy {J : Type} [Fintype J] (p : J → ℝ) : ℝ :=
  -(∑ j, p j * Real.log (p j)) / Real.log 2

theorem eigenEntropy_nonneg {J : Type} [Fintype J] (p : J → ℝ)
    (positive : ∀ j, 0 ≤ p j) (mass : ∑ j, p j = 1) : 0 ≤ eigenEntropy p := by
  unfold eigenEntropy
  apply div_nonneg _ (Real.log_pos (by norm_num)).le
  rw [neg_nonneg]
  apply Finset.sum_nonpos
  intro j _
  by_cases zero : p j = 0
  · simp [zero]
  · have pj : 0 < p j := lt_of_le_of_ne (positive j) (Ne.symm zero)
    have upper := Finset.single_le_sum (fun i _ => positive i) (Finset.mem_univ j)
    rw [mass] at upper
    exact mul_nonpos_of_nonneg_of_nonpos (positive j) (Real.log_nonpos pj.le upper)

theorem continuous_eigenEntropy {J : Type} [Fintype J] (p : ℝ → J → ℝ)
    (c : ∀ i, Continuous (fun ε => p ε i)) : Continuous (fun ε => eigenEntropy (p ε)) := by
  unfold eigenEntropy
  have t : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
  exact (continuous_finset_sum _ fun j _ => t.comp (c j)).neg.div_const _

/-- Entropy in a D-dimensional summary is at most log₂ D. The proof
uses only the scalar log inequality and works with zero eigenvalues. -/
theorem eigenEntropy_dimension {J : Type} [Fintype J] [Nonempty J] (p : J → ℝ)
    (positive : ∀ j, 0 ≤ p j) (mass : ∑ j, p j = 1) :
    eigenEntropy p ≤ Real.log (Fintype.card J) / Real.log 2 := by
  classical
  let d : ℝ := Fintype.card J
  have dp : 0 < d := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  have term (j : J) : -(p j * Real.log (p j)) ≤ p j * Real.log d + 1/d - p j := by
    by_cases zero : p j = 0
    · simp [zero, div_nonneg (by norm_num) dp.le]
    · have pj : 0 < p j := lt_of_le_of_ne (positive j) (Ne.symm zero)
      have h := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1) (mul_pos d p j))
      rw [Real.log_div one_ne_zero (mul_ne_zero dp.ne' pj.ne'), Real.log_mul dp.ne' pj.ne', Real.log_one] at h
      have weighted := mul_le_mul_of_nonneg_left h pj.le
      have cancellation : p j * (1/(d*p j)-1) = 1/d-p j := by
        field_simp [dp.ne', pj.ne'] <;> ring
      rw [cancellation] at weighted
      nlinarith
  have sum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => term j)
  simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, mass, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sum
  have cancel : (Fintype.card J : ℝ) * (1/d) = 1 := by dsimp [d] at dp ⊢; field_simp [dp.ne']
  rw [cancel, add_sub_cancel_right] at sum
  exact div_le_div_of_nonneg_right sum (Real.log_pos (by norm_num)).le

namespace MeasuredSpectra

variable (D : MeasuredSpectra I R S)

theorem spectralRelative_trace (norm : ∀ r, ∑ s, ‖D.totalOverlap s r‖^2 = 1) :
    D.spectralRelative =
      (∑ r, D.rho r * Real.log (D.rho r)) -
        ∑ s, (∑ r, D.rho r * ‖D.totalOverlap s r‖^2) * Real.log (D.sigma s) := by
  unfold spectralRelative
  rw [Fintype.sum_prod_type]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  calc
    _ = D.rho r * Real.log (D.rho r) * ∑ s, ‖D.totalOverlap s r‖^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = _ := by rw [norm, mul_one]

end MeasuredSpectra

theorem fair_relative_classical (p₀ p₁ q : I → ℝ)
    (p₀_pos : ∀ i, 0 < p₀ i) (p₁_pos : ∀ i, 0 < p₁ i)
    (same : ∀ i, q i = (p₀ i+p₁ i)/2) (mass : ∑ i, q i = 1) :
    ((∑ i, p₀ i * (Real.log (p₀ i) - Real.log (q i))) +
      (∑ i, p₁ i * (Real.log (p₁ i) - Real.log (q i)))) / (2*Real.log 2) =
      1 - ∑ i, q i * binaryEntropy (p₁ i/(2*q i)) := by
  have log2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have eq (i : I) :
      (p₀ i * (Real.log (p₀ i)-Real.log (q i)) +
        p₁ i * (Real.log (p₁ i)-Real.log (q i))) / (2*Real.log 2) =
        q i - q i*binaryEntropy (p₁ i/(2*q i)) := by
    let x := p₁ i / (2*q i)
    have qp : 0 < q i := by rw [same]; positivity
    have x0 : 0 < x := by dsimp [x]; positivity
    have e : p₀ i = 2*q i*(1-x) := by
      dsimp [x]
      field_simp [qp.ne']
      nlinarith [same i]
    have e' : p₁ i = 2*q i*x := by dsimp [x]; field_simp [qp.ne']
    have x1 : 0 < 1-x := by
      have h := p₀_pos i
      rw [e] at h
      exact pos_of_mul_pos_left h (by positivity)
    have r₀ : Real.log (p₀ i)-Real.log (q i) = Real.log 2 + Real.log (1-x) := by
      rw [← Real.log_div (p₀_pos i).ne' qp.ne', e,
        show (2*q i*(1-x))/(q i) = 2*(1-x) by field_simp [qp.ne'] <;> ring,
        Real.log_mul (by norm_num) x1.ne']
    have r₁ : Real.log (p₁ i)-Real.log (q i) = Real.log 2 + Real.log x := by
      rw [← Real.log_div (p₁_pos i).ne' qp.ne', e',
        show (2*q i*x)/(q i) = 2*x by field_simp [qp.ne'] <;> ring,
        Real.log_mul (by norm_num) x0.ne']
    change _ = q i-q i*binaryEntropy x
    rw [r₀, r₁, e, e']
    unfold binaryEntropy
    field_simp [log2] <;> ring
  rw [← Finset.sum_add_distrib, ← Finset.sum_div]
  simp only [eq, Finset.sum_sub_distrib, mass]

/-- The information in a binary projective decision about a fair bit
is bounded by the entropy gap of the two encoded states. The mean state
is supplied in its eigenbasis, with its marginals in both bases. -/
theorem fair_binary_holevo (D₀ : MeasuredSpectra I R S) (D₁ : MeasuredSpectra I T S)
    (meanSpectrum : D₀.sigma = D₁.sigma)
    (norm₀ : ∀ r, ∑ s, ‖D₀.totalOverlap s r‖^2 = 1)
    (norm₁ : ∀ r, ∑ s, ‖D₁.totalOverlap s r‖^2 = 1)
    (average : ∀ s, ((∑ r, D₀.rho r*‖D₀.totalOverlap s r‖^2) +
      (∑ r, D₁.rho r*‖D₁.totalOverlap s r‖^2))/2 = D₀.sigma s)
    (qEq : ∀ i, D₀.measuredQ i = D₁.measuredQ i)
    (qMean : ∀ i, D₀.measuredQ i = (D₀.measuredP i+D₁.measuredP i)/2)
    (qMass : ∑ i, D₀.measuredQ i = 1) :
    1 - (∑ i, D₀.measuredQ i * binaryEntropy (D₁.measuredP i/(2*D₀.measuredQ i))) ≤
      eigenEntropy D₀.sigma - (eigenEntropy D₀.rho + eigenEntropy D₁.rho)/2 := by
  have c₀ := D₀.measured_relative_le
  have c₁ := D₁.measured_relative_le
  simp_rw [← qEq] at c₁
  have eq := fair_relative_classical D₀.measuredP D₁.measuredP D₀.measuredQ D₀.p_pos D₁.p_pos qMean qMass
  rw [← eq]
  have right :
      (D₀.spectralRelative + D₁.spectralRelative)/(2*Real.log 2) =
        eigenEntropy D₀.sigma - (eigenEntropy D₀.rho + eigenEntropy D₁.rho)/2 := by
    rw [D₀.spectralRelative_trace norm₀, D₁.spectralRelative_trace norm₁, ← meanSpectrum]
    have combined :
        (∑ s, (∑ r, D₀.rho r*‖D₀.totalOverlap s r‖^2)*Real.log (D₀.sigma s)) +
        (∑ s, (∑ r, D₁.rho r*‖D₁.totalOverlap s r‖^2)*Real.log (D₀.sigma s)) =
        2 * ∑ s, D₀.sigma s*Real.log (D₀.sigma s) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [← add_mul]
      have eq' := average s
      nlinarith
    rw [show ((∑ r, D₀.rho r*Real.log (D₀.rho r)) -
          ∑ s, (∑ r, D₀.rho r*‖D₀.totalOverlap s r‖^2)*Real.log (D₀.sigma s)) +
        ((∑ r, D₁.rho r*Real.log (D₁.rho r)) -
          ∑ s, (∑ r, D₁.rho r*‖D₁.totalOverlap s r‖^2)*Real.log (D₀.sigma s)) =
        ((∑ r, D₀.rho r*Real.log (D₀.rho r)) + (∑ r, D₁.rho r*Real.log (D₁.rho r))) -
        ((∑ s, (∑ r, D₀.rho r*‖D₀.totalOverlap s r‖^2)*Real.log (D₀.sigma s)) +
          ∑ s, (∑ r, D₁.rho r*‖D₁.totalOverlap s r‖^2)*Real.log (D₀.sigma s)) by ring,
        combined]
    unfold eigenEntropy
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] <;> ring
  rw [← right]
  exact div_le_div_of_nonneg_right (add_le_add c₀ c₁) (by positivity)

end QuantumPath
