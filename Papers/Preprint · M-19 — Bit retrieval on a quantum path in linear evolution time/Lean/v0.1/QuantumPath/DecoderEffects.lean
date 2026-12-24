import QuantumPath.RegularizedHolevo
import QuantumPath.PrefixInformation

namespace QuantumPath

open scoped BigOperators ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H]

/-- Finite adaptive instruments, with unnormalized branch states.
Classical outcomes, workspace operations and sampled position
outcomes are all represented by instrument branches. -/
inductive Decoder (H : Type) [Fintype H] [DecidableEq H]
  | answer (bit : Bool)
  | censor
  | instrument (n : ℕ) (K : Fin n → Matrix H H ℂ)
      (closed : ∑ i, (K i).conjTranspose * K i = 1)
      (branch : Fin n → Decoder H)

namespace Decoder

noncomputable def probability (bit : Bool) (T : Decoder H) (ρ : Matrix H H ℂ) : ℂ :=
  match T with
  | .answer b => if b = bit then ρ.trace else 0
  | .censor => (1/2 : ℂ)*ρ.trace
  | .instrument _ K _ branch => ∑ i, probability bit (branch i) (K i * ρ * (K i).conjTranspose)

noncomputable def effect (bit : Bool) (T : Decoder H) : Matrix H H ℂ :=
  match T with
  | .answer b => if b = bit then 1 else 0
  | .censor => (1/2 : ℂ) • 1
  | .instrument _ K _ branch => ∑ i, (K i).conjTranspose * effect bit (branch i) * K i

private theorem trace_swap (A B : Matrix H H ℂ) : (A*B).trace = (B*A).trace := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [mul_comm]

theorem effect_born (bit : Bool) (T : Decoder H) (ρ : Matrix H H ℂ) :
    ((T.effect bit)*ρ).trace = T.probability bit ρ := by
  induction T generalizing ρ with
  | answer b => by_cases h : b = bit <;> simp [effect, probability, h]
  | censor => simp [effect, probability, smul_mul_assoc, Matrix.trace_smul]
  | instrument n K closed branch ih =>
    simp only [effect, probability, Finset.sum_mul, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← ih i, ← mul_assoc]
    calc
      _ = ((K i).conjTranspose * ((branch i).effect bit * K i * ρ)).trace := by
        simp only [mul_assoc]
      _ = _ := by rw [trace_swap]; simp only [mul_assoc]

theorem effect_hermitian (bit : Bool) (T : Decoder H) :
    (T.effect bit).conjTranspose = T.effect bit := by
  induction T with
  | answer b => by_cases h : b = bit <;> simp [effect, h]
  | censor =>
    simp [effect, Matrix.conjTranspose_smul, map_div₀, Matrix.conjTranspose_one]
  | instrument n K closed branch ih =>
    simp only [effect, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ih]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_assoc]

theorem effect_total (T : Decoder H) : T.effect false+T.effect true = 1 := by
  induction T with
  | answer bit => cases bit <;> simp [effect]
  | censor =>
    simp only [effect, ← add_smul]
    norm_num
  | instrument n K closed branch ih =>
    simp only [effect, ← Finset.sum_add_distrib]
    rw [← closed]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = (K i).conjTranspose * ((branch i).effect false+(branch i).effect true) * K i := by
        simp [mul_add, add_mul]
      _ = _ := by rw [ih, mul_one]

private theorem energyPair_mulVec (A : Matrix H H ℂ) (u v : H → ℂ) :
    energyPair u (A.mulVec v) = energyPair (A.conjTranspose.mulVec u) v := by
  simp only [energyPair, Matrix.mulVec, dotProduct, Finset.mul_sum, map_sum,
    map_mul, Matrix.conjTranspose_apply, star_star, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [starRingEnd_apply]
  ring

private theorem quadratic_sum {J : Type} [Fintype J] (E : J → Matrix H H ℂ) (u : H → ℂ) :
    (energyPair u ((∑ i, E i).mulVec u)).re =
      ∑ i, (energyPair u ((E i).mulVec u)).re := by
  simp only [energyPair, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul,
    Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem effect_positive (bit : Bool) (T : Decoder H) (v : H → ℂ) :
    0 ≤ (energyPair v ((T.effect bit).mulVec v)).re := by
  have id (u : H → ℂ) : 0 ≤ (energyPair u u).re := by
    rw [show (energyPair u u).re = ∑ j, ‖u j‖^2 by
      simp only [energyPair, Complex.re_sum]; apply Finset.sum_congr rfl; intro j _;
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]]
    positivity
  induction T generalizing v with
  | answer b =>
    by_cases eq : b = bit
    · simpa [effect, eq, Matrix.one_mulVec] using id v
    · simp [effect, eq, energyPair, Matrix.zero_mulVec]
  | censor =>
    simp only [effect, Matrix.smul_mulVec, Matrix.one_mulVec]
    have eq : energyPair v ((1/2 : ℂ) • v) = (1/2 : ℂ) * energyPair v v := by
      simp only [energyPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [eq, show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (by norm_num) (id v)
  | instrument n K closed branch ih =>
    simp only [effect, quadratic_sum]
    apply Finset.sum_nonneg
    intro i _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, energyPair_mulVec,
      Matrix.conjTranspose_conjTranspose]
    exact ih i ((K i).mulVec v)

theorem effect_bounded_above (T : Decoder H) (v : H → ℂ) :
    0 ≤ (energyPair v (((1 : Matrix H H ℂ)-T.effect true).mulVec v)).re := by
  have eq : (1 : Matrix H H ℂ)-T.effect true = T.effect false := by
    rw [← T.effect_total, add_sub_cancel_right]
  rw [eq]
  exact effect_positive false T v

/-- Replaying the same observed finite tree therefore cannot access
more than one binary effect on the initial summary. Censoring leaves
give exactly half the trace mass of the branch, without conditioning
on nonexposure. -/
theorem censor_fair (ρ : Matrix H H ℂ) (bit : Bool) :
    (Decoder.censor : Decoder H).probability bit ρ = (1/2 : ℂ)*ρ.trace := rfl

end Decoder
end QuantumPath
