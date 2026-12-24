import QuantumPath.MatrixHolevo

namespace QuantumPath

open Filter
open scoped BigOperators Topology

variable {I H R T S : Type} [Fintype I] [DecidableEq I]
  [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]
  [Fintype S] [DecidableEq S]

private theorem basis_card (U : SpectralBasis H R) : Fintype.card H = Fintype.card R := by
  have trace : (U.vectors*U.vectors.conjTranspose).trace =
      (U.vectors.conjTranspose*U.vectors).trace := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [mul_comm]
  rw [U.resolution, U.columns] at trace
  have cast : (Fintype.card H : ℂ) = Fintype.card R := by simpa [Matrix.trace] using trace
  exact_mod_cast cast

theorem regularized_density (U : SpectralBasis H R) (r : R → ℝ) (ε : ℝ) :
    U.density (regularizedSpectrum r ε) =
      ((1-ε : ℝ) : ℂ) • U.density r + ((ε/(Fintype.card H) : ℝ) : ℂ) • 1 := by
  unfold SpectralBasis.density
  have d : Matrix.diagonal (fun j => (regularizedSpectrum r ε j : ℂ)) =
     ((1-ε : ℝ) : ℂ) • Matrix.diagonal (fun j => (r j : ℂ)) +
       ((ε/(Fintype.card H) : ℝ) : ℂ) • (1 : Matrix R R ℂ) := by
    ext i j
    by_cases same : i = j
    · subst j
      simp [Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        regularizedSpectrum, basis_card U]
    · simp [Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply, same]
  rw [d, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    Matrix.mul_one, U.resolution]

theorem classical_relative_as_entropy (p q m : I → ℝ)
    (average : ∀ j, (p j+q j)/2 = m j) :
    ((∑ i, p i*(Real.log (p i)-Real.log (m i))) +
      (∑ i, q i*(Real.log (q i)-Real.log (m i))))/(2*Real.log 2) =
      eigenEntropy m - (eigenEntropy p+eigenEntropy q)/2 := by
  have diag :
      (∑ i, p i*Real.log (m i)) + (∑ i, q i*Real.log (m i)) =
        2*∑ i, m i*Real.log (m i) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← add_mul, show p i+q i=2*m i by linarith [average i]]
    ring
  simp only [mul_sub, Finset.sum_sub_distrib]
  have left :
      ((∑ i, p i*Real.log (p i)) - (∑ i, p i*Real.log (m i))) +
        ((∑ i, q i*Real.log (q i)) - (∑ i, q i*Real.log (m i))) =
      ((∑ i, p i*Real.log (p i))+(∑ i, q i*Real.log (q i))) -
        ((∑ i, p i*Real.log (m i))+(∑ i, q i*Real.log (m i))) := by ring
  rw [left, diag]
  unfold eigenEntropy
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] <;> ring

namespace ProjectiveMeasurement

variable (P : ProjectiveMeasurement I H)

noncomputable def born (A : Matrix H H ℂ) (i : I) : ℝ := (P.projector i * A).trace.re

theorem born_mix (A B : Matrix H H ℂ) (i : I) :
    P.born ((1/2 : ℂ) • (A+B)) i = (P.born A i+P.born B i)/2 := by
  unfold born
  rw [mul_smul_comm, mul_add, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, Complex.div_mul_eq_mul_div]
  norm_num [Complex.add_re, Complex.div_ofReal_re]
  ring

private theorem born_regularized_limit (U : SpectralBasis H R) (r : R → ℝ) (i : I) :
    Tendsto (fun ε => P.born (U.density (regularizedSpectrum r ε)) i)
      (𝓝[>] 0) (𝓝 (P.born (U.density r) i)) := by
  have eq (ε : ℝ) :
      P.born (U.density (regularizedSpectrum r ε)) i =
        (1-ε)*P.born (U.density r) i + (ε/(Fintype.card H))*P.born 1 i := by
    rw [regularized_density]
    simp [born, mul_add, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.add_re]
  simp only [eq]
  have cont : Continuous (fun ε : ℝ =>
      (1-ε)*P.born (U.density r) i + (ε/(Fintype.card H))*P.born 1 i) := by fun_prop
  simpa using (cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left inf_le_left

private theorem regularized_mean
    (U : SpectralBasis H R) (V : SpectralBasis H T) (W : SpectralBasis H S)
    (ρ : R → ℝ) (τ : T → ℝ) (σ : S → ℝ)
    (mean : W.density σ = ((1/2 : ℝ) : ℂ) • (U.density ρ+V.density τ)) (ε : ℝ) :
    W.density (regularizedSpectrum σ ε) =
      ((1/2 : ℝ) : ℂ) •
        (U.density (regularizedSpectrum ρ ε)+V.density (regularizedSpectrum τ ε)) := by
  simp only [regularized_density, mean, smul_smul, smul_add]
  let a := ((1-ε : ℝ) : ℂ)
  let b := ((ε/(Fintype.card H) : ℝ) : ℂ)
  let l := U.density ρ
  let r := V.density τ
  change (a*((1/2 : ℝ) : ℂ)) • l + ((a*((1/2 : ℝ) : ℂ)) • r) + b • 1 =
      ((((1/2 : ℝ) : ℂ)*a) • l + (((1/2 : ℝ) : ℂ)*b) • 1) +
        ((((1/2 : ℝ) : ℂ)*a) • r + (((1/2 : ℝ) : ℂ)*b) • 1)
  rw [mul_comm a ((1/2 : ℝ) : ℂ)]
  have plus : (((1/2 : ℝ) : ℂ)*b) • (1 : Matrix H H ℂ) +
      (((1/2 : ℝ) : ℂ)*b) • 1 = b • 1 := by rw [← add_smul]; congr 1; norm_num; ring
  rw [add_add_add_comm, plus]

/-- Projective data processing for arbitrary states, including zero
eigenvalues. Both ensembles and their common mean are regularized by
the same multiple of the identity, so the limiting entropy bound is
the one in the original dimension. -/
theorem matrix_binary_holevo
    (U : SpectralBasis H R) (V : SpectralBasis H T) (W : SpectralBasis H S)
    [Nonempty R] [Nonempty T] [Nonempty S]
    (ρ : R → ℝ) (τ : T → ℝ) (σ : S → ℝ)
    (rnon : ∀ r, 0 ≤ ρ r) (tnon : ∀ r, 0 ≤ τ r) (snon : ∀ r, 0 ≤ σ r)
    (traceOne : ∑ s, σ s = 1)
    (mean : W.density σ = ((1/2 : ℝ) : ℂ) • (U.density ρ+V.density τ)) :
    eigenEntropy (P.born (W.density σ)) -
      (eigenEntropy (P.born (U.density ρ)) + eigenEntropy (P.born (V.density τ)))/2 ≤
      eigenEntropy σ - (eigenEntropy ρ+eigenEntropy τ)/2 := by
  let q (ε : ℝ) := P.born (W.density (regularizedSpectrum σ ε))
  let p (ε : ℝ) := P.born (U.density (regularizedSpectrum ρ ε))
  let r (ε : ℝ) := P.born (V.density (regularizedSpectrum τ ε))
  have dom : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 := by
    have near : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
    filter_upwards [self_mem_nhdsWithin, near] with ε ep up
    exact ⟨ep, up.le⟩
  have inequalities : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      eigenEntropy (q ε)-(eigenEntropy (p ε)+eigenEntropy (r ε))/2 ≤
        eigenEntropy (regularizedSpectrum σ ε) -
          (eigenEntropy (regularizedSpectrum ρ ε)+eigenEntropy (regularizedSpectrum τ ε))/2 := by
    filter_upwards [dom] with ε he
    have rPos := regularizedSpectrum_faithful ρ rnon he.1 he.2
    have tPos := regularizedSpectrum_faithful τ tnon he.1 he.2
    have sPos := regularizedSpectrum_faithful σ snon he.1 he.2
    have avg := regularized_mean U V W ρ τ σ mean ε
    have bound := P.faithful_matrix_binary_holevo U V W _ _ _ rPos tPos sPos
      (regularizedSpectrum_total σ traceOne ε) avg
    have mass : ∑ i, q ε i = 1 := by
      simp only [q, born, ← P.projected_born]
      exact P.projected_born_total W _ (regularizedSpectrum_total σ traceOne ε)
    have qm (i : I) : q ε i = (p ε i+r ε i)/2 := by
      simp only [q, p, r, avg, born_mix]
    have posP (i : I) : 0 < p ε i := by
      simp only [p, born, ← P.projected_born]
      exact P.measured_positive U _ rPos i
    have posR (i : I) : 0 < r ε i := by
      simp only [r, born, ← P.projected_born]
      exact P.measured_positive V _ tPos i
    have id₁ := fair_relative_classical (p ε) (r ε) (q ε) posP posR qm mass
    have id₂ := classical_relative_as_entropy (p ε) (r ε) (q ε) (fun i => (qm i).symm)
    rw [id₂] at id₁
    rw [id₁]
    exact bound
  have ev {A : Type} [Fintype A] [DecidableEq A] (V : SpectralBasis H A) (v : A → ℝ) :
      Tendsto (fun ε => eigenEntropy (P.born (V.density (regularizedSpectrum v ε))))
        (𝓝[>] 0) (𝓝 (eigenEntropy (P.born (V.density v)))) := by
    have each (i : I) := P.born_regularized_limit V v i
    have prod (i : I) : Tendsto (fun ε => P.born (V.density (regularizedSpectrum v ε)) i *
        Real.log (P.born (V.density (regularizedSpectrum v ε)) i)) (𝓝[>] 0)
          (𝓝 (P.born (V.density v) i * Real.log (P.born (V.density v) i))) :=
      Real.continuous_mul_log.continuousAt.tendsto.comp (each i)
    have sum : Tendsto (fun ε => ∑ i, P.born (V.density (regularizedSpectrum v ε)) i *
        Real.log (P.born (V.density (regularizedSpectrum v ε)) i)) (𝓝[>] 0)
          (𝓝 (∑ i, P.born (V.density v) i * Real.log (P.born (V.density v) i))) := by
      first | exact tendsto_finset_sum _ (fun i _ => prod i) | exact?
    exact sum.neg.div_const _
  have src := (ev W σ).sub (((ev U ρ).add (ev V τ)).div_const 2)
  have tgt := ((regularized_entropy_limit σ).mono_left inf_le_left).sub
    ((((regularized_entropy_limit ρ).mono_left inf_le_left).add
      ((regularized_entropy_limit τ).mono_left inf_le_left)).div_const 2)
  exact le_of_tendsto_of_tendsto src tgt inequalities

end ProjectiveMeasurement
end QuantumPath
