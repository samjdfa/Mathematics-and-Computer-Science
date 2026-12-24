import QuantumPath.HermitianEnergy

namespace QuantumPath

open scoped BigOperators ComplexConjugate

noncomputable def stateEnergy {V : Type} [Fintype V] (v : V → ℂ) : ℝ :=
  ∑ i, ‖v i‖ ^ 2

/-- Derivative of squared norm for the finite coordinate equations. -/
theorem energy_derivative {V : Type} [Fintype V] (D : Matrix V V ℂ) (ψ : ℝ → V → ℂ)
    (t : ℝ) (re : ∀ i, HasDerivAt (fun s => (ψ s i).re) ((D.mulVec (ψ t)) i).re t)
    (im : ∀ i, HasDerivAt (fun s => (ψ s i).im) ((D.mulVec (ψ t)) i).im t) :
    HasDerivAt (fun s => stateEnergy (ψ s))
      (2 * ∑ i, ∑ j, (conj (ψ t i) * D i j * ψ t j).re) t := by
  classical
  let v := ψ t
  let dv := D.mulVec v
  have scalar (i : V) :
      HasDerivAt (fun s => (ψ s i).re ^ 2 + (ψ s i).im ^ 2)
        (2 * (v i).re * (dv i).re + 2 * (v i).im * (dv i).im) t := by
    simpa [v, dv] using ((re i).pow 2).add ((im i).pow 2)
  have total : HasDerivAt (fun s => ∑ i, (ψ s i).re ^ 2 + (ψ s i).im ^ 2)
      (∑ i, 2 * (v i).re * (dv i).re + 2 * (v i).im * (dv i).im) t := by
    first
    | exact HasDerivAt.sum (fun i _ => scalar i)
    | exact HasDerivAt.fun_sum (fun i _ => scalar i)
    | exact?
  have normEq (c : ℂ) : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq, pow_two]
  have eq (i : V) : 2 * (v i).re * (dv i).re + 2 * (v i).im * (dv i).im =
      2 * ∑ j, (conj (v i) * D i j * v j).re := by
    have inner : conj (v i) * dv i = ∑ j, conj (v i) * D i j * v j := by
      simp only [dv, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [← Complex.re_sum, ← inner]
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simpa only [stateEnergy, normEq, eq, ← Finset.mul_sum, v] using total

theorem weighted_flow_energy (N : ℕ) (θ : ℝ) (ψ : ℝ → Site N → ℂ)
    (initial : stateEnergy (ψ 0) = 1)
    (re : ∀ t i, HasDerivAt (fun s => (ψ s i).re) (((weightedRate N θ).mulVec (ψ t)) i).re t)
    (im : ∀ t i, HasDerivAt (fun s => (ψ s i).im) (((weightedRate N θ).mulVec (ψ t)) i).im t)
    {z : ℝ} (hz : 0 ≤ z) :
    stateEnergy (ψ z) ≤ Real.exp (2 * z * |Real.sinh θ|) := by
  have derivs t := energy_derivative (weightedRate N θ) ψ t (re t) (im t)
  have diff : Differentiable ℝ (fun t => stateEnergy (ψ t)) := fun t =>
    (derivs t).differentiableAt
  have bound (t : ℝ) (_ : t ∈ Set.Icc 0 z) :
      deriv (fun t => stateEnergy (ψ t)) t ≤ (2 * |Real.sinh θ|) * stateEnergy (ψ t) := by
    rw [(derivs t).deriv]
    have h := weighted_energy_rate N θ (ψ t)
    change _ ≤ |Real.sinh θ| * stateEnergy (ψ t) at h
    nlinarith only [h]
  have h := energy_growth (fun t => stateEnergy (ψ t)) (2 * |Real.sinh θ|) hz diff bound
  rw [initial, mul_one] at h
  simpa [mul_assoc, mul_left_comm, mul_comm] using h

theorem amplitudeSeries_zero (N : ℕ) (G : Matrix (Site N) (Site N) ℂ)
    (u v : Site N) :
    amplitudeSeries N G 0 u v = if u = v then 1 else 0 := by
  unfold amplitudeSeries
  rw [tsum_eq_single 0]
  · simp [Matrix.one_apply]
  · intro k hk
    have h : k ≠ 0 := by simpa using hk
    simp [zero_pow h]

/-- The coordinate ODE input to the finite propagation theorem. -/
def CoordinateFlow (N : ℕ) (θ : ℝ) (v : Site N) : Prop :=
  let ψ (s : ℝ) (i : Site N) := amplitudeSeries N (weightedGenerator N θ) s i v
  ∀ t i, HasDerivAt (fun s => (ψ s i).re) (((weightedRate N θ).mulVec (ψ t)) i).re t ∧
    HasDerivAt (fun s => (ψ s i).im) (((weightedRate N θ).mulVec (ψ t)) i).im t

theorem propagation_of_coordinate_flow (N : ℕ) {θ z : ℝ} (hθ : 0 < θ) (hz : 0 ≤ z)
    (u v : Site N) (plus : CoordinateFlow N θ v) (minus : CoordinateFlow N (-θ) v) :
    ‖amplitudeSeries N (generator N) z u v‖ ≤
      Real.exp (-θ * |(u.val : ℝ) - (v.val : ℝ)| + z * Real.sinh θ) := by
  classical
  have hsign : 0 ≤ Real.sinh θ := by
    rw [Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)
  have bound (w : ℝ) (flow : CoordinateFlow N w v) :
      ‖amplitudeSeries N (weightedGenerator N w) z u v‖ ^ 2 ≤
        Real.exp (2 * z * |Real.sinh w|) := by
    let ψ (s : ℝ) (i : Site N) := amplitudeSeries N (weightedGenerator N w) s i v
    have initial : stateEnergy (ψ 0) = 1 := by
      unfold stateEnergy
      have eq (i : Site N) : ‖ψ 0 i‖ ^ 2 = if i = v then (1 : ℝ) else 0 := by
        dsimp [ψ]
        rw [amplitudeSeries_zero]
        split <;> simp
      simp [eq]
    have E := weighted_flow_energy N w ψ initial (fun t i => (flow t i).1)
      (fun t i => (flow t i).2) hz
    exact (Finset.single_le_sum (fun i _ => sq_nonneg ‖ψ z i‖) (Finset.mem_univ u)).trans E
  apply amplitude_of_weighted_energy N u v hθ
  · simpa only [abs_of_nonneg hsign] using bound θ plus
  · simpa only [Real.sinh_neg, abs_neg, abs_of_nonneg hsign] using bound (-θ) minus

end QuantumPath
