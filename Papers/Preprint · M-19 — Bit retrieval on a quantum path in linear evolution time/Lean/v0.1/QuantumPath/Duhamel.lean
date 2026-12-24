import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NoncommRing

namespace QuantumPath

open MeasureTheory Set

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R]

/-- Differentiate the product which interpolates between the two
evolutions. This simultaneously covers the position commutator
and removal of a boundary edge. -/
theorem evolution_product_derivative (U V : ℝ → R) (A B X : R)
    (dU : ∀ v, HasDerivAt U (U v * A) v)
    (dV : ∀ v, HasDerivAt V (B * V v) v)
    (z v : ℝ) :
    HasDerivAt (fun t => U (z - t) * X * V t)
      (U (z - v) * (X * B - A * X) * V v) v := by
  have inner : HasDerivAt (fun t : ℝ => z - t) (-1 : ℝ) v := by
    exact (hasDerivAt_id' v).const_sub z
  have left : HasDerivAt (fun t => U (z - t)) (-(U (z - v) * A)) v := by
    simpa only [Function.comp_def, neg_one_smul] using (dU (z - v)).scomp v inner
  convert ((left.mul_const X).mul (dV v)) using 1
  noncomm_ring

variable [CompleteSpace R]

/-- The finite Duhamel integral, with insertion of an observable X between
the left and right evolutions. -/
theorem evolution_product_integral (U V : ℝ → R) (A B X : R)
    (dU : ∀ v, HasDerivAt U (U v * A) v)
    (dV : ∀ v, HasDerivAt V (B * V v) v)
    (oneU : U 0 = 1) (oneV : V 0 = 1) (z : ℝ) :
    X * V z - U z * X =
      ∫ v in (0 : ℝ)..z, U (z - v) * (X * B - A * X) * V v := by
  have contU : Continuous U := continuous_iff_continuousAt.mpr fun v => (dU v).continuousAt
  have contV : Continuous V := continuous_iff_continuousAt.mpr fun v => (dV v).continuousAt
  have cont : Continuous (fun v => U (z - v) * (X * B - A * X) * V v) :=
    ((contU.comp (continuous_const.sub continuous_id)).mul continuous_const).mul contV
  have fundamental :
      (∫ v in (0 : ℝ)..z, U (z - v) * (X * B - A * X) * V v) =
        (fun v => U (z - v) * X * V v) z - (fun v => U (z - v) * X * V v) 0 := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => U (z - t) * X * V t)
      (f' := fun t => U (z - t) * (X * B - A * X) * V t)
      (fun t _ => evolution_product_derivative U V A B X dU dV z t) (cont.intervalIntegrable 0 z)
  simpa [oneU, oneV] using fundamental.symm

theorem evolution_product_norm (U V : ℝ → R) (A B X : R)
    (dU : ∀ v, HasDerivAt U (U v * A) v)
    (dV : ∀ v, HasDerivAt V (B * V v) v)
    (oneU : U 0 = 1) (oneV : V 0 = 1)
    (contractU : ∀ v, 0 ≤ v → ‖U v‖ ≤ 1) (contractV : ∀ v, 0 ≤ v → ‖V v‖ ≤ 1)
    {z : ℝ} (hz : 0 ≤ z) :
    ‖X * V z - U z * X‖ ≤ z * ‖X * B - A * X‖ := by
  let K := X * B - A * X
  let integrand := fun v => U (z - v) * K * V v
  have contU : Continuous U := continuous_iff_continuousAt.mpr fun v => (dU v).continuousAt
  have contV : Continuous V := continuous_iff_continuousAt.mpr fun v => (dV v).continuousAt
  have cont : Continuous integrand :=
    ((contU.comp (continuous_const.sub continuous_id)).mul continuous_const).mul contV
  have pointwise (v : ℝ) (hv : v ∈ Icc 0 z) : ‖integrand v‖ ≤ ‖K‖ := by
    calc
      _ ≤ ‖U (z - v) * K‖ * ‖V v‖ := norm_mul_le _ _
      _ ≤ ‖U (z - v) * K‖ * 1 :=
        mul_le_mul_of_nonneg_left (contractV v hv.1) (norm_nonneg _)
      _ = ‖U (z - v) * K‖ := mul_one _
      _ ≤ ‖U (z - v)‖ * ‖K‖ := norm_mul_le _ _
      _ ≤ _ := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (contractU _ (sub_nonneg.mpr hv.2)) (norm_nonneg K)
  rw [evolution_product_integral U V A B X dU dV oneU oneV z]
  change ‖∫ v in (0 : ℝ)..z, integrand v‖ ≤ z * ‖K‖
  calc
    _ ≤ ∫ v in (0 : ℝ)..z, ‖integrand v‖ := by
      exact intervalIntegral.norm_integral_le_integral_norm hz
    _ ≤ ∫ _v in (0 : ℝ)..z, ‖K‖ := by
      have hc : IntervalIntegrable (fun _ : ℝ => ‖K‖) volume 0 z := continuous_const.intervalIntegrable 0 z
      exact intervalIntegral.integral_mono_on (f := fun v => ‖integrand v‖)
        (g := fun _ => ‖K‖) hz (cont.norm.intervalIntegrable 0 z) hc pointwise
    _ = _ := by simp [intervalIntegral.integral_const, smul_eq_mul]

end QuantumPath
