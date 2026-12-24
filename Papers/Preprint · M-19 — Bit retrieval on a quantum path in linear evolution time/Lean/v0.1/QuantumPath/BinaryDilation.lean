import QuantumPath.BinaryHolevo

namespace QuantumPath

open scoped BigOperators ComplexConjugate

variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def dilationWeight (λ : J → ℝ) (i : J) (b : Bool) : ℝ :=
  if b then Real.sqrt (1-λ i) else Real.sqrt (λ i)

noncomputable def binaryProjection (λ : J → ℝ) : Matrix (J × Bool) (J × Bool) ℂ :=
  fun i j => if i.1 = j.1 then (dilationWeight λ i.1 i.2 : ℂ)*dilationWeight λ j.1 j.2 else 0

theorem binaryProjection_hermitian (λ : J → ℝ) :
    (binaryProjection λ).conjTranspose = binaryProjection λ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, binaryProjection]
  by_cases eq : i.1 = j.1
  · simp [eq, ← eq, mul_comm]
  · simp [eq, Ne.symm eq]

theorem binaryProjection_idempotent (λ : J → ℝ) (h : ∀ i, 0 ≤ λ i ∧ λ i ≤ 1) :
    binaryProjection λ * binaryProjection λ = binaryProjection λ := by
  classical
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases same : i.1 = j.1
  · rw [Finset.sum_eq_single i.1]
    · have sum : ∑ r : Bool, (dilationWeight λ i.1 r)^2 = 1 := by
        rw [Fintype.sum_bool]
        simp only [dilationWeight, Bool.false_eq_true, if_false, if_true,
          Real.sq_sqrt (h i.1).1, Real.sq_sqrt (sub_nonneg.mpr (h i.1).2)]
        ring
      simp only [binaryProjection, same, ← same, if_true]
      calc
        _ = ((dilationWeight λ i.1 i.2 : ℂ) * (dilationWeight λ i.1 j.2 : ℂ)) *
            (↑(∑ r : Bool, (dilationWeight λ i.1 r)^2) : ℂ) := by
          rw [Complex.ofReal_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          push_cast
          ring
        _ = _ := by rw [sum]; simp
    · intro k _ ne
      simp [binaryProjection, Ne.symm ne]
    · simp
  · simp only [binaryProjection, if_neg same]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro flag _
    by_cases ik : i.1 = k
    · have kj : k ≠ j.1 := fun eq => same (ik.trans eq)
      simp [if_pos ik, if_neg kj]
    · simp [if_neg ik]

theorem binaryProjection_complement (λ : J → ℝ) (h : ∀ i, 0 ≤ λ i ∧ λ i ≤ 1) :
    let P := binaryProjection λ
    (1-P)*(1-P) = 1-P ∧ P*(1-P) = 0 ∧ (1-P)*P = 0 ∧
      (1-P).conjTranspose = 1-P := by
  let P := binaryProjection λ
  have sq : P*P = P := binaryProjection_idempotent λ h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sub_mul, mul_sub, mul_sub, sq]; simp
  · rw [mul_sub, mul_one, sq, sub_self]
  · rw [sub_mul, one_mul, sq, sub_self]
  · simp [P, binaryProjection_hermitian]

def embedBinary (v : J → ℂ) (i : J × Bool) : ℂ := if i.2 then 0 else v i.1

theorem embedBinary_preserves_pair (u v : J → ℂ) :
    energyPair (embedBinary u) (embedBinary v) = energyPair u v := by
  unfold energyPair
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool, embedBinary]

/-- The large-space projective measurement has exactly the original
binary effect probabilities on the isometrically embedded input. -/
theorem binaryProjection_embedded_born (λ : J → ℝ) (h : ∀ i, 0 ≤ λ i ∧ λ i ≤ 1)
    (v : J → ℂ) :
    (energyPair (embedBinary v) ((binaryProjection λ).mulVec (embedBinary v))).re =
      ∑ i, λ i*‖v i‖^2 := by
  have entry (i : J) : ((binaryProjection λ).mulVec (embedBinary v)) (i,false) = (λ i : ℂ)*v i := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp only [Fintype.sum_bool, binaryProjection, embedBinary, Prod.fst, Prod.snd,
        if_pos rfl, if_true, Bool.false_eq_true, if_false, mul_zero, add_zero, dilationWeight]
      rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (h i).1]
    · intro j _ ne
      simp [binaryProjection, Ne.symm ne]
    · simp
  simp only [energyPair, Complex.re_sum, Fintype.sum_prod_type, Fintype.sum_bool, embedBinary,
    Prod.fst, Prod.snd, if_true, if_false, Bool.false_eq_true, map_zero, zero_mul, add_zero, entry]
  apply Finset.sum_congr rfl
  intro i _
  rw [show conj (v i)*((λ i : ℂ)*v i) = (λ i : ℂ)*(v i*conj (v i)) by ring,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp

noncomputable def regularizedSpectrum {J : Type} [Fintype J] (p : J → ℝ) (ε : ℝ) (i : J) : ℝ :=
  (1-ε)*p i+ε/(Fintype.card J)

theorem regularizedSpectrum_faithful {J : Type} [Fintype J] [Nonempty J]
    (p : J → ℝ) (nonneg : ∀ i, 0 ≤ p i) {ε : ℝ} (positive : 0 < ε) (small : ε ≤ 1)
    (i : J) : 0 < regularizedSpectrum p ε i := by
  have hc : (0 : ℝ) < Fintype.card J := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr small) (nonneg i)) (div_pos positive hc)

theorem regularizedSpectrum_total {J : Type} [Fintype J] [Nonempty J]
    (p : J → ℝ) (sum : ∑ i, p i = 1) (ε : ℝ) : ∑ i, regularizedSpectrum p ε i = 1 := by
  unfold regularizedSpectrum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have ne : (Fintype.card J : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos : 0 < Fintype.card J))
  field_simp [ne] <;> ring

theorem regularized_entropy_limit {J : Type} [Fintype J] (p : J → ℝ) :
    Filter.Tendsto (fun ε => eigenEntropy (regularizedSpectrum p ε)) (𝓝 0) (𝓝 (eigenEntropy p)) := by
  have cont : Continuous (fun ε => eigenEntropy (regularizedSpectrum p ε)) :=
    continuous_eigenEntropy _ (fun i => by unfold regularizedSpectrum; fun_prop)
  simpa [regularizedSpectrum] using cont.continuousAt.tendsto (x := (0 : ℝ))

theorem embedded_eigenEntropy (p : J → ℝ) :
    eigenEntropy (fun i => (embedBinary (fun j => (p j : ℂ)) i).re) = eigenEntropy p := by
  unfold eigenEntropy
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool, embedBinary]

end QuantumPath
