import QuantumPath.SpectralFlow
import QuantumPath.FlowEnergy

namespace QuantumPath

open scoped BigOperators

noncomputable def weightedSpectral (N : ℕ) (θ : ℝ) (z : ℂ) (u v : Site N) : ℂ :=
  positionWeight θ u v * spectralFlow N z u v

theorem weightedSpectral_derivative (N : ℕ) (θ : ℝ) (z : ℂ) (u v : Site N) :
    HasDerivAt (fun t => weightedSpectral N θ t u v)
      ((weightedRate N θ).mulVec (fun j => weightedSpectral N θ z j v) u) z := by
  have d := (spectralFlow_derivative N z u v).const_mul (positionWeight θ u v)
  have eq :
      ((weightedRate N θ).mulVec (fun j => weightedSpectral N θ z j v) u) =
        positionWeight θ u v *
          (((-Complex.I) • generator N).mulVec (fun j => spectralFlow N z j v) u) := by
    simp only [weightedRate, Matrix.mulVec, dotProduct, Finset.mul_sum,
      Matrix.smul_apply, smul_eq_mul, weightedGenerator, weightedSpectral]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = (positionWeight θ u j * positionWeight θ j v) *
          (-Complex.I * generator N u j * spectralFlow N z j v) := by ring
      _ = _ := by rw [positionWeight_comp]
  simpa only [weightedSpectral, eq] using d

theorem restrict_complex_curve {F : ℂ → ℂ} {a : ℂ} {t : ℝ}
    (d : HasDerivAt F a (t : ℂ)) :
    HasDerivAt (fun s : ℝ => F (s : ℂ)) a t := by
  first
  | exact d.comp_ofReal
  | have hf := d.hasFDerivAt.restrictScalars ℝ
    have h := hf.comp t (Complex.ofRealCLM.hasFDerivAt (x := t))
    simpa using h.hasDerivAt
  | exact?

private theorem curve_real_part {F : ℝ → ℂ} {a : ℂ} {t : ℝ}
    (d : HasDerivAt F a t) : HasDerivAt (fun s => (F s).re) a.re t := by
  have h := (Complex.reCLM.hasFDerivAt (x := F t)).comp t d.hasFDerivAt
  simpa using h.hasDerivAt

private theorem curve_imag_part {F : ℝ → ℂ} {a : ℂ} {t : ℝ}
    (d : HasDerivAt F a t) : HasDerivAt (fun s => (F s).im) a.im t := by
  have h := (Complex.imCLM.hasFDerivAt (x := F t)).comp t d.hasFDerivAt
  simpa using h.hasDerivAt

theorem coordinateFlow_finite (N : ℕ) (θ : ℝ) (v : Site N) : CoordinateFlow N θ v := by
  intro t u
  have eq (s : ℝ) (j : Site N) :
      amplitudeSeries N (weightedGenerator N θ) s j v = weightedSpectral N θ s j v := by
    rw [amplitudeSeries_weighted, amplitudeSeries_spectral, weightedSpectral]
  have diff := restrict_complex_curve (weightedSpectral_derivative N θ (t : ℂ) u v)
  simpa only [eq] using ⟨curve_real_part diff, curve_imag_part diff⟩

/-- Finite path case of the propagation estimate, with the manuscript's
exact coefficient sinh θ in the exponent. -/
theorem finite_path_propagation (N : ℕ) {θ z : ℝ} (hθ : 0 < θ) (hz : 0 ≤ z)
    (u v : Site N) :
    ‖amplitudeSeries N (generator N) z u v‖ ≤
      Real.exp (-θ * |(u.val : ℝ) - (v.val : ℝ)| + z * Real.sinh θ) :=
  propagation_of_coordinate_flow N hθ hz u v (coordinateFlow_finite N θ v)
    (coordinateFlow_finite N (-θ) v)

end QuantumPath
