import QuantumPath.EffectHolevo

namespace QuantumPath

open Set
open scoped BigOperators

private theorem conditional_entropy_term (u v q : ℝ)
    (u0 : 0 ≤ u) (v0 : 0 ≤ v) (eq : q=(u+v)/2) :
    q * binaryEntropy (v/(2*q)) =
      (-(u*Real.log u+v*Real.log v) + (u+v)*Real.log (2*q))/(2*Real.log 2) := by
  have q0 : 0 ≤ q := by linarith
  by_cases qz : q = 0
  · have a : u = 0 := by linarith
    have b : v = 0 := by linarith
    simp [qz,a,b]
  · have qp : 0 < q := lt_of_le_of_ne q0 (Ne.symm qz)
    by_cases uz : u = 0
    · have r : 2*q = v := by linarith
      have vn : v ≠ 0 := by linarith
      simp [uz,r,vn,binaryEntropy]
    · by_cases vz : v = 0
      · have r : 2*q = u := by linarith
        simp [vz,r,binaryEntropy_zero]
      · have uPos : 0 < u := lt_of_le_of_ne u0 (Ne.symm uz)
        have vPos : 0 < v := lt_of_le_of_ne v0 (Ne.symm vz)
        have den : 2*q ≠ 0 := by positivity
        have compl : 1-v/(2*q)=u/(2*q) := by
          field_simp [qp.ne']
          linarith
        unfold binaryEntropy
        rw [compl, Real.log_div vz den, Real.log_div uz den]
        field_simp [qp.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] <;> ring

theorem outcome_entropy_gap {J : Type} [Fintype J] (p₀ p₁ q : J → ℝ)
    (non0 : ∀ j, 0 ≤ p₀ j) (non1 : ∀ j, 0 ≤ p₁ j)
    (average : ∀ j, q j = (p₀ j+p₁ j)/2) (total : ∑ j, q j = 1) :
    eigenEntropy q-(eigenEntropy p₀+eigenEntropy p₁)/2 =
      1-∑ j, q j*binaryEntropy (p₁ j/(2*q j)) := by
  have eq (j : J) : q j*binaryEntropy (p₁ j/(2*q j)) =
      (-(p₀ j*Real.log (p₀ j)+p₁ j*Real.log (p₁ j)))/(2*Real.log 2) +
        q j*Real.log (q j)/Real.log 2+q j := by
    rw [conditional_entropy_term _ _ _ (non0 j) (non1 j) (average j)]
    by_cases z : q j = 0
    · have pz : p₀ j = 0 := by linarith [average j, non0 j, non1 j]
      have r : p₁ j = 0 := by linarith [average j, non0 j, non1 j]
      simp [z,pz,r]
    · rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) z,
        show p₀ j+p₁ j=2*q j by linarith [average j]]
      field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] <;> ring
  simp only [eq, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_neg_distrib, total, eigenEntropy]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] <;> ring

theorem binary_outcome_fano (p₀ p₁ : Bool → ℝ)
    (non0 : ∀ j, 0 ≤ p₀ j) (non1 : ∀ j, 0 ≤ p₁ j)
    (total0 : ∑ j, p₀ j = 1) (total1 : ∑ j, p₁ j = 1)
    (ε : ℝ) (small : ε ≤ 1/2) (error : (p₀ true+p₁ false)/2 ≤ ε) :
    1-binaryEntropy ε ≤
      eigenEntropy (fun j => (p₀ j+p₁ j)/2) - (eigenEntropy p₀+eigenEntropy p₁)/2 := by
  let q (j : Bool) := (p₀ j+p₁ j)/2
  let posterior (j : Bool) := p₁ j/(2*q j)
  have q0 : ∀ j, 0 ≤ q j := fun j => div_nonneg (add_nonneg (non0 j) (non1 j)) (by norm_num)
  have mass : ∑ j, q j = 1 := by
    simp only [q, ← Finset.sum_div, Finset.sum_add_distrib, total0, total1]
    norm_num
  have domain (j : Bool) : posterior j ∈ Icc 0 1 := by
    refine ⟨div_nonneg (non1 j) (by positivity [q0 j]), ?_⟩
    by_cases zero : q j = 0
    · simp [posterior, zero]
    · have qp : 0 < q j := lt_of_le_of_ne (q0 j) (Ne.symm zero)
      apply (div_le_iff₀ (mul_pos (by norm_num) qp)).2
      dsimp [q]
      linarith [non0 j]
  have eq :
      (∑ j, q j*(if j then 1-posterior j else posterior j)) = (p₀ true+p₁ false)/2 := by
    rw [Fintype.sum_bool]
    have e (j : Bool) : q j*posterior j = p₁ j/2 := by
      by_cases zero : q j=0
      · have pz : p₁ j = 0 := by dsimp [q] at zero; linarith [non0 j,non1 j]
        simp [zero,pz]
      · dsimp [posterior]
        field_simp [zero] <;> ring
    simp only [if_true, if_false, Bool.false_eq_true, mul_sub, mul_one, e]
    dsimp [q]
    ring
  have qeps : 0 ≤ ε := (by positivity [non0 true,non1 false] :
    0 ≤ (p₀ true+p₁ false)/2).trans error
  rw [outcome_entropy_gap p₀ p₁ q non0 non1 (by intro i; rfl) mass]
  exact conditional_information_from_fano q posterior id q0 mass domain qeps small (eq ▸ error)

theorem decoder_outcome_law (T : Decoder H) (ρ : Matrix H H ℂ) (b : Bool) :
    effectLaw (T.effect true) ρ b = (T.probability b ρ).re := by
  unfold effectLaw
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [show (1 : Matrix H H ℂ)-T.effect true = T.effect false by
      rw [← T.effect_total, add_sub_cancel_right], T.effect_born]
  · simp only [if_true]
    rw [T.effect_born]

theorem decoder_probability_total (T : Decoder H) (ρ : Matrix H H ℂ) :
    ∑ b, (T.probability b ρ).re = ρ.trace.re := by
  simp only [Fintype.sum_bool, ← Complex.add_re, ← T.effect_born, ← Matrix.trace_add,
    ← add_mul, T.effect_total, one_mul]

theorem decoder_probability_nonnegative (T : Decoder H) (ρ : Matrix H H ℂ)
    (positive : QueryTree.Positive ρ) (b : Bool) : 0 ≤ (T.probability b ρ).re := by
  induction T generalizing ρ with
  | answer bit =>
    by_cases same : bit=b
    · simpa [Decoder.probability, same] using QueryTree.trace_nonnegative positive
    · simp [Decoder.probability, same]
  | censor =>
    simp only [Decoder.probability, show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (by norm_num) (QueryTree.trace_nonnegative positive)
  | instrument n K norm t ih =>
    simp only [Decoder.probability, Complex.re_sum]
    exact Finset.sum_nonneg fun j _ => ih j _ (QueryTree.positive_branch positive _)

/-- A binary decision on a fair bit encoded into arbitrary finite
states costs at least 1-h₂(ε) bits of Holevo information. -/
theorem quantum_binary_fano [Nonempty H] [Nonempty R] [Nonempty T] [Nonempty S]
    (U : SpectralBasis H R) (V : SpectralBasis H T) (W : SpectralBasis H S)
    (ρ : R → ℝ) (τ : T → ℝ) (σ : S → ℝ)
    (rnon : ∀ r, 0 ≤ ρ r) (tnon : ∀ r, 0 ≤ τ r) (snon : ∀ r, 0 ≤ σ r)
    (rpos : QueryTree.Positive (U.density ρ)) (tpos : QueryTree.Positive (V.density τ))
    (rtrace : ∑ r, ρ r=1) (ttrace : ∑ r, τ r=1) (strace : ∑ r, σ r=1)
    (mean : W.density σ = ((1/2 : ℝ) : ℂ) • (U.density ρ+V.density τ))
    (D : Decoder H) (ε : ℝ) (small : ε ≤ 1/2)
    (error : ((D.probability true (U.density ρ)).re +
      (D.probability false (V.density τ)).re)/2 ≤ ε) :
    1-binaryEntropy ε ≤ eigenEntropy σ-(eigenEntropy ρ+eigenEntropy τ)/2 := by
  let p₀ (b : Bool) := (D.probability b (U.density ρ)).re
  let p₁ (b : Bool) := (D.probability b (V.density τ)).re
  have trace {M : Type} [Fintype M] [DecidableEq M] (U : SpectralBasis H M) (s : M → ℝ)
      (sum : ∑ r, s r=1) : (U.density s).trace.re=1 := by
    rw [density_trace, Complex.re_sum]
    simpa using sum
  have c := binary_outcome_fano p₀ p₁ (decoder_probability_nonnegative _ _ rpos)
    (decoder_probability_nonnegative _ _ tpos) (by rw [p₀, decoder_probability_total, trace U ρ rtrace])
    (by rw [p₁, decoder_probability_total, trace V τ ttrace]) ε small error
  obtain ⟨F, λ, spectral⟩ := binaryEffect_has_spectral_basis (D.effect true) (D.effect_hermitian true)
  have quantum := binary_effect_holevo U V W ρ τ σ rnon tnon snon strace mean
      (D.effect true) (D.effect_positive true) D.effect_bounded_above F λ spectral
  have eq : effectLaw (D.effect true) (W.density σ) = fun j => (p₀ j+p₁ j)/2 := by
    funext j
    rw [effectLaw, mean, mul_smul_comm, mul_add, Matrix.trace_smul, Matrix.trace_add,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
    have a := decoder_outcome_law D (U.density ρ) j
    have b := decoder_outcome_law D (V.density τ) j
    unfold effectLaw at a b
    rw [a, b]
    rfl
  rw [eq, show effectLaw (D.effect true) (U.density ρ) = p₀ from
    funext (decoder_outcome_law D _), show effectLaw (D.effect true) (V.density τ) = p₁ from
    funext (decoder_outcome_law D _)] at quantum
  exact c.trans quantum

end QuantumPath
