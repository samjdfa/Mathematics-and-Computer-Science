import QuantumPath.LogCompression

namespace QuantumPath

open scoped BigOperators ComplexConjugate

variable {I R S : Type} [Fintype I] [DecidableEq I] [Fintype R] [Fintype S]

/-- Spectral coordinates for one projective measurement of two
faithful states. pBasis and qBasis are the diagonal entries of the
projections in their respective eigenbases; overlap is the mixed
matrix of each projection. The two identities are P_i P_j = δ_ij P_i
expanded in the respective bases. -/
structure MeasuredSpectra (I R S : Type) [Fintype I] [DecidableEq I] [Fintype R] [Fintype S] where
  rho : R → ℝ
  sigma : S → ℝ
  rho_pos : ∀ r, 0 < rho r
  sigma_pos : ∀ s, 0 < sigma s
  pBasis : I → R → ℝ
  qBasis : I → S → ℝ
  overlap : I → S → R → ℂ
  rho_orthogonal : ∀ i j r, (∑ s, conj (overlap i s r) * overlap j s r) =
      if i = j then (pBasis i r : ℂ) else 0
  sigma_orthogonal : ∀ i j s, (∑ r, conj (overlap i s r) * overlap j s r) =
      if i = j then (qBasis i s : ℂ) else 0
  p_pos : ∀ i, 0 < ∑ r, rho r * pBasis i r
  q_pos : ∀ i, 0 < ∑ s, sigma s * qBasis i s

namespace MeasuredSpectra

variable (D : MeasuredSpectra I R S)

noncomputable def measuredP (i : I) : ℝ := ∑ r, D.rho r * D.pBasis i r
noncomputable def measuredQ (i : I) : ℝ := ∑ s, D.sigma s * D.qBasis i s

noncomputable def column (i : I) (sr : S × R) : ℂ :=
  (Real.sqrt (D.rho sr.2) : ℂ) * D.overlap i sr.1 sr.2 /
    (Real.sqrt (D.measuredP i) : ℂ)

noncomputable def combine (u : I → ℂ) (sr : S × R) : ℂ :=
  ∑ i, D.column i sr * u i

private theorem gram_expansion {J : Type} [Fintype J]
    (M : I → J → ℂ) (w : J → ℝ) (u v : I → ℂ) :
    weightedPair w (fun x => ∑ i, M i x * u i) (fun x => ∑ i, M i x * v i) =
      ∑ i, ∑ j, conj (u i) * (weightedPair w (M i) (M j)) * v j := by
  unfold weightedPair
  calc
    _ = ∑ x, ∑ i, ∑ j,
        conj (u i) * (conj (M i x) * (w x : ℂ) * M j x) * v j := by
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.sum_mul, Finset.mul_sum]

private theorem rho_gram (i j : I) :
    (∑ sr : S × R, conj (D.column i sr)*D.column j sr) =
      if i = j then 1 else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have entry (s : S) (r : R) :
      conj (D.column i (s,r))*D.column j (s,r) =
        ((D.rho r : ℂ) / ((Real.sqrt (D.measuredP i) : ℂ)*(Real.sqrt (D.measuredP j) : ℂ))) *
          (conj (D.overlap i s r)*D.overlap j s r) := by
    have h : (Real.sqrt (D.rho r) : ℂ) ^ 2 = D.rho r := by
      exact_mod_cast Real.sq_sqrt (D.rho_pos r).le
    unfold column
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Prod.fst, Prod.snd]
    rw [← h]
    ring
  simp only [entry, ← Finset.mul_sum, D.rho_orthogonal]
  by_cases eq : i = j
  · subst j
    simp only [if_true]
    have den : (Real.sqrt (D.measuredP i) : ℂ) * ↑(Real.sqrt (D.measuredP i)) =
        D.measuredP i := by
      exact_mod_cast (show Real.sqrt (D.measuredP i)*Real.sqrt (D.measuredP i)=D.measuredP i by
        rw [← pow_two, Real.sq_sqrt (D.p_pos i).le])
    rw [show D.measuredP i = ∑ r, D.rho r * D.pBasis i r by rfl] at den ⊢
    simp only [den, div_mul_eq_mul_div, ← Finset.sum_div, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum]
    apply div_self
    exact_mod_cast (D.p_pos i).ne'
  · simp [eq]

private theorem sigma_gram (i j : I) :
    weightedPair (fun sr : S × R => D.sigma sr.1 / D.rho sr.2) (D.column i) (D.column j) =
      if i = j then (D.measuredQ i / D.measuredP i : ℝ) else 0 := by
  unfold weightedPair
  rw [Fintype.sum_prod_type]
  have entry (s : S) (r : R) :
      conj (D.column i (s,r)) * ((D.sigma s/D.rho r : ℝ) : ℂ) * D.column j (s,r) =
        ((D.sigma s : ℂ) / ((Real.sqrt (D.measuredP i) : ℂ)*(Real.sqrt (D.measuredP j) : ℂ))) *
          (conj (D.overlap i s r)*D.overlap j s r) := by
    have h : (Real.sqrt (D.rho r) : ℂ) ^ 2 = D.rho r := by
      exact_mod_cast Real.sq_sqrt (D.rho_pos r).le
    have nz : (D.rho r : ℂ) ≠ 0 := by exact_mod_cast (D.rho_pos r).ne'
    unfold column
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.ofReal_div, Prod.fst, Prod.snd]
    field_simp [nz] <;> rw [← h] <;> ring
  simp only [Prod.fst, Prod.snd, entry, ← Finset.mul_sum, D.sigma_orthogonal]
  by_cases eq : i = j
  · subst j
    simp only [if_true]
    have den : (Real.sqrt (D.measuredP i) : ℂ) * ↑(Real.sqrt (D.measuredP i)) =
        D.measuredP i := by
      exact_mod_cast (show Real.sqrt (D.measuredP i)*Real.sqrt (D.measuredP i)=D.measuredP i by
        rw [← pow_two, Real.sq_sqrt (D.p_pos i).le])
    simp only [den, div_mul_eq_mul_div, ← Finset.sum_div, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, Complex.ofReal_div, measuredQ]
  · simp [eq]

noncomputable def modularCompression : Compression I (S × R) where
  embed := D.combine
  source := fun i => D.measuredQ i/D.measuredP i
  target := fun sr => D.sigma sr.1/D.rho sr.2
  source_pos := fun i => div_pos (D.q_pos i) (D.p_pos i)
  target_pos := fun sr => div_pos (D.sigma_pos sr.1) (D.rho_pos sr.2)
  isometry := by
    intro u v
    have unitPair {J : Type} [Fintype J] (u v : J → ℂ) :
        energyPair u v = weightedPair (fun _ => 1) u v := by simp [energyPair, weightedPair]
    rw [unitPair]
    unfold combine
    rw [gram_expansion]
    simp only [weightedPair, Complex.ofReal_one, mul_one, rho_gram]
    unfold energyPair
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ ne
      simp [Ne.symm ne]
    · simp
  compressed := by
    intro u v
    unfold combine
    rw [gram_expansion]
    simp only [sigma_gram]
    unfold weightedPair
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ ne
      simp [Ne.symm ne]
    · simp

noncomputable def totalOverlap (s : S) (r : R) : ℂ := ∑ i, D.overlap i s r

noncomputable def spectralRelative : ℝ :=
  ∑ sr : S × R, D.rho sr.2 * ‖D.totalOverlap sr.1 sr.2‖^2 *
    (Real.log (D.rho sr.2) - Real.log (D.sigma sr.1))

/-- Measured relative entropy is bounded by the spectral expression
for quantum relative entropy. The proof uses the relative modular
operator σ_L ρ_R⁻¹, compressed to the measured subspace. -/
theorem measured_relative_le :
    (∑ i, D.measuredP i * (Real.log (D.measuredP i) - Real.log (D.measuredQ i))) ≤
      D.spectralRelative := by
  let u (i : I) : ℂ := (Real.sqrt (D.measuredP i) : ℂ)
  have a := D.modularCompression.negative_log u
  have left (i : I) : ‖u i‖^2 = D.measuredP i := by
    rw [show ‖u i‖ = Real.sqrt (D.measuredP i) by simp [u, Complex.norm_real, Real.norm_eq_abs,
      Real.sqrt_nonneg], Real.sq_sqrt (D.p_pos i).le]
  have embedded (sr : S × R) : D.combine u sr =
      (Real.sqrt (D.rho sr.2) : ℂ) * D.totalOverlap sr.1 sr.2 := by
    unfold combine totalOverlap
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have nonzero : (Real.sqrt (D.measuredP i) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (D.p_pos i)).ne'
    unfold column u
    exact div_mul_cancel₀ _ nonzero
  have normEmbedded (sr : S × R) : ‖D.combine u sr‖^2 =
      D.rho sr.2 * ‖D.totalOverlap sr.1 sr.2‖^2 := by
    rw [embedded, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (D.rho_pos _).le]
  have logP (i : I) : -Real.log (D.measuredQ i/D.measuredP i) =
      Real.log (D.measuredP i)-Real.log (D.measuredQ i) := by
    rw [Real.log_div (D.q_pos i).ne' (D.p_pos i).ne']
    ring
  have logS (sr : S × R) : -Real.log (D.sigma sr.1/D.rho sr.2) =
      Real.log (D.rho sr.2)-Real.log (D.sigma sr.1) := by
    rw [Real.log_div (D.sigma_pos sr.1).ne' (D.rho_pos sr.2).ne']
    ring
  simpa only [modularCompression, left, normEmbedded, logP, logS, spectralRelative] using a

end MeasuredSpectra
end QuantumPath
