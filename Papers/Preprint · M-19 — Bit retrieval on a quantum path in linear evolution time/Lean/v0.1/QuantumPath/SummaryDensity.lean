import QuantumPath.QuantumFano

namespace QuantumPath

open scoped BigOperators ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] [Nonempty H]

structure SummaryDensity (H : Type) [Fintype H] [DecidableEq H] where
  state : Matrix H H ℂ
  hermitian : state.conjTranspose = state
  positive : QueryTree.Positive state
  trace_one : state.trace = 1

namespace SummaryDensity

private theorem mix_positive {A B : Matrix H H ℂ}
    (a : QueryTree.Positive A) (b : QueryTree.Positive B) :
    QueryTree.Positive ((1/2 : ℂ) • (A+B)) := by
  intro v
  have eq : energyPair v ((((1/2 : ℂ) • (A+B))).mulVec v) =
      (1/2 : ℂ)*(energyPair v (A.mulVec v)+energyPair v (B.mulVec v)) := by
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, energyPair, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [eq, show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
  exact mul_nonneg (by norm_num) (add_nonneg (a v) (b v))

noncomputable def fairMix (A B : SummaryDensity H) : SummaryDensity H where
  state := (1/2 : ℂ) • (A.state+B.state)
  hermitian := by simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, A.hermitian, B.hermitian, map_div₀]
  positive := mix_positive A.positive B.positive
  trace_one := by
    simp only [Matrix.trace_smul, Matrix.trace_add, A.trace_one, B.trace_one, smul_eq_mul]
    norm_num

noncomputable def chosenBasis (A : SummaryDensity H) : SpectralBasis H H :=
  Classical.choose (binaryEffect_has_spectral_basis A.state A.hermitian)

noncomputable def spectrum (A : SummaryDensity H) : H → ℝ :=
  Classical.choose (Classical.choose_spec (binaryEffect_has_spectral_basis A.state A.hermitian))

theorem chosen_basis_represents (A : SummaryDensity H) : A.chosenBasis.density A.spectrum = A.state :=
  Classical.choose_spec (Classical.choose_spec (binaryEffect_has_spectral_basis A.state A.hermitian))

theorem spectrum_total (A : SummaryDensity H) : ∑ i, A.spectrum i = 1 := by
  have eq := density_trace A.chosenBasis A.spectrum
  rw [A.chosen_basis_represents, A.trace_one] at eq
  exact_mod_cast eq.symm

theorem spectrum_nonnegative (A : SummaryDensity H) (i : H) : 0 ≤ A.spectrum i := by
  let F := A.chosenBasis
  let λ := A.spectrum
  let u (j : H) := F.vectors j i
  have basisCoord : F.vectors.conjTranspose.mulVec u = fun j => if i=j then 1 else 0 := by
    funext j
    have h := congrArg (fun M : Matrix H H ℂ => M j i) F.columns
    simpa [u, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, eq_comm] using h
  have result : A.state.mulVec u = fun j => (λ i : ℂ)*u j := by
    rw [← A.chosen_basis_represents]
    change (F.density λ).mulVec u = _
    rw [SpectralBasis.density, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, basisCoord]
    have eq : (Matrix.diagonal (fun j => (λ j : ℂ))).mulVec (fun j => if i=j then 1 else 0) =
        fun j => if i=j then (λ i : ℂ) else 0 := by
      funext j
      by_cases e : i=j
      · subst j
        simp [Matrix.mulVec_diagonal]
      · simp [Matrix.mulVec_diagonal, e]
    rw [eq]
    funext j
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · simp [u, mul_comm]
    · intro l _ ne
      simp [Ne.symm ne]
    · simp
  have norm : energyPair u u = 1 := by
    have h := congrArg (fun M : Matrix H H ℂ => M i i) F.columns
    simpa [energyPair, u, Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have eq : energyPair u (A.state.mulVec u) = (λ i : ℂ) := by
    rw [result]
    have term : energyPair u (fun j => (λ i : ℂ)*u j) = (λ i : ℂ)*energyPair u u := by
      simp only [energyPair, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [term,norm,mul_one]
  have h := A.positive u
  simpa only [eq, Complex.ofReal_re, λ] using h

noncomputable def entropy (A : SummaryDensity H) := eigenEntropy A.spectrum

theorem entropy_nonnegative (A : SummaryDensity H) : 0 ≤ A.entropy :=
  eigenEntropy_nonneg A.spectrum A.spectrum_nonnegative A.spectrum_total

theorem entropy_memory (A : SummaryDensity H) (s : ℕ) (dimension : Fintype.card H ≤ 2^s) :
    A.entropy ≤ s := by
  apply (eigenEntropy_dimension A.spectrum A.spectrum_nonnegative A.spectrum_total).trans
  apply (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
  have dim : (Fintype.card H : ℝ) ≤ (2 : ℝ)^s := by exact_mod_cast dimension
  refine (Real.log_le_log (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card H)) dim).trans_eq ?_
  rw [Real.log_pow]

theorem decoder_probability_mix (A B : SummaryDensity H) (D : Decoder H) (b : Bool) :
    (D.probability b (A.fairMix B).state).re =
      ((D.probability b A.state).re+(D.probability b B.state).re)/2 := by
  rw [← D.effect_born b, ← D.effect_born b, ← D.effect_born b]
  simp only [fairMix, mul_smul_comm, mul_add, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
    show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
  ring

theorem binary_information_small_error (A B : SummaryDensity H) (D : Decoder H) (ε : ℝ)
    (small : ε ≤ 1/2)
    (decoder_error : ((D.probability true A.state).re+(D.probability false B.state).re)/2 ≤ ε) :
    1-binaryEntropy ε ≤ (A.fairMix B).entropy-(A.entropy+B.entropy)/2 := by
  rw [← A.chosen_basis_represents, ← B.chosen_basis_represents] at decoder_error
  exact quantum_binary_fano A.chosenBasis B.chosenBasis (A.fairMix B).chosenBasis
    A.spectrum B.spectrum (A.fairMix B).spectrum
    A.spectrum_nonnegative B.spectrum_nonnegative (A.fairMix B).spectrum_nonnegative
    (by rw [A.chosen_basis_represents]; exact A.positive)
    (by rw [B.chosen_basis_represents]; exact B.positive)
    A.spectrum_total B.spectrum_total (A.fairMix B).spectrum_total
    (by rw [A.chosen_basis_represents, B.chosen_basis_represents, chosen_basis_represents]; rfl)
    D ε small decoder_error

end SummaryDensity
end QuantumPath
