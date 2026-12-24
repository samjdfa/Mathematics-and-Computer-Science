import QuantumPath.SpectralUnitarity
import QuantumPath.Duhamel

namespace QuantumPath

open MeasureTheory
open scoped BigOperators ComplexConjugate

private theorem scalar_integral_sq (f : ℝ → ℂ) (continuous : Continuous f)
    {z : ℝ} (hz : 0 ≤ z) :
    ‖∫ t in (0 : ℝ)..z, f t‖ ^ 2 ≤ z * ∫ t in (0 : ℝ)..z, ‖f t‖ ^ 2 := by
  by_cases zero : z = 0
  · simp [zero]
  have pos := lt_of_le_of_ne hz (Ne.symm zero)
  let g := fun t => ‖f t‖
  let L := ∫ t in (0 : ℝ)..z, g t
  let c := L / z
  have contG : Continuous g := continuous.norm
  have contQ : Continuous (fun t => g t ^ 2) := contG.pow 2
  have Lnonneg : 0 ≤ L := intervalIntegral.integral_nonneg hz (fun _ _ => norm_nonneg _)
  have upper : ‖∫ t in (0 : ℝ)..z, f t‖ ≤ L := by
    first | exact intervalIntegral.norm_integral_le_integral_norm hz | exact?
  have square : 0 ≤ ∫ t in (0 : ℝ)..z, (g t - c) ^ 2 :=
    intervalIntegral.integral_nonneg hz (fun _ _ => sq_nonneg _)
  have expression : (∫ t in (0 : ℝ)..z, (g t - c) ^ 2) =
      (∫ t in (0 : ℝ)..z, g t ^ 2) - 2 * c * L + z * c ^ 2 := by
    have pointwise (t : ℝ) : (g t - c) ^ 2 = g t ^ 2 - (2 * c) * g t + c ^ 2 := by ring
    simp only [pointwise]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    · simp [L, smul_eq_mul]
    · exact contQ.intervalIntegrable
    · exact (continuous_const.mul contG).intervalIntegrable
    · exact (contQ.sub (continuous_const.mul contG)).intervalIntegrable
    · exact continuous_const.intervalIntegrable
  rw [expression] at square
  have eq : z * ((∫ t in (0 : ℝ)..z, g t ^ 2) - 2 * c * L + z * c ^ 2) =
      z * (∫ t in (0 : ℝ)..z, g t ^ 2) - L ^ 2 := by
    dsimp [c]
    field_simp [zero] <;> ring
  have mult := mul_nonneg hz square
  rw [eq] at mult
  exact (pow_le_pow_left₀ (norm_nonneg _) upper 2).trans (sub_nonneg.mp mult)

theorem vector_integral_energy {V : Type} [Fintype V] (f : ℝ → V → ℂ)
    (continuous : ∀ i, Continuous (fun t => f t i)) {z : ℝ} (hz : 0 ≤ z)
    (bound : ∀ t ∈ Set.Icc 0 z, stateEnergy (f t) ≤ 1) :
    stateEnergy (fun i => ∫ t in (0 : ℝ)..z, f t i) ≤ z ^ 2 := by
  classical
  unfold stateEnergy
  have ints (i : V) : IntervalIntegrable (fun t => ‖f t i‖ ^ 2) volume 0 z :=
    ((continuous i).norm.pow 2).intervalIntegrable
  have eq :
      (∑ i, ∫ t in (0 : ℝ)..z, ‖f t i‖ ^ 2) =
        ∫ t in (0 : ℝ)..z, ∑ i, ‖f t i‖ ^ 2 := by
    symm
    first | exact intervalIntegral.integral_finset_sum _ (fun i _ => ints i) | exact?
  have integralBound : (∫ t in (0 : ℝ)..z, ∑ i, ‖f t i‖ ^ 2) ≤ z := by
    have mono : (∫ t in (0 : ℝ)..z, ∑ i, ‖f t i‖ ^ 2) ≤ ∫ _ in (0 : ℝ)..z, (1 : ℝ) := by
      have c : Continuous (fun t => ∑ i, ‖f t i‖ ^ 2) :=
        continuous_finset_sum _ (fun i _ => (continuous i).norm.pow 2)
      exact intervalIntegral.integral_mono_on hz c.intervalIntegrable
        continuous_const.intervalIntegrable bound
    simpa [intervalIntegral.integral_const, smul_eq_mul] using mono
  calc
    _ ≤ ∑ i, z * ∫ t in (0 : ℝ)..z, ‖f t i‖ ^ 2 := by
      exact Finset.sum_le_sum fun i _ => scalar_integral_sq _ (continuous i) hz
    _ = z * (∫ t in (0 : ℝ)..z, ∑ i, ‖f t i‖ ^ 2) := by rw [← Finset.mul_sum, eq]
    _ ≤ _ := by simpa only [pow_two] using mul_le_mul_of_nonneg_left integralBound hz

theorem unitary_preserves_energy {V : Type} [Fintype V] [DecidableEq V] (U : Matrix V V ℂ)
    (unitary : U.conjTranspose * U = 1) (v : V → ℂ) :
    stateEnergy (U.mulVec v) = stateEnergy v := by
  have inner (a b : V → ℂ) :
      (∑ i, conj ((U.mulVec a) i) * b i) =
        ∑ j, conj (a j) * (U.conjTranspose.mulVec b) j := by
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul,
      Finset.mul_sum, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have eq := inner v (U.mulVec v)
  rw [Matrix.mulVec_mulVec, unitary, Matrix.one_mulVec] at eq
  have re := congrArg Complex.re eq
  simpa only [stateEnergy, Complex.re_sum, mul_comm (conj _) _, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq] using re

noncomputable def coordinate (N : ℕ) : Matrix (Site N) (Site N) ℂ :=
  Matrix.diagonal fun j => j.val

noncomputable def startVector (N : ℕ) (b : Site N) : Site N → ℂ :=
  fun j => if j = b then 1 else 0

private theorem unweighted_commutator_energy (N : ℕ) (v : Site N → ℂ) :
    stateEnergy ((Complex.I • commutator (generator N) (coordinate N)).mulVec v)
      ≤ stateEnergy v := by
  have lipschitz (i j : Site N) (h : separation i j = 1) :
      |(j.val : ℝ) - i.val| ≤ 1 := by
    rcases separation_eq_one.mp h with left | right
    · have eq : (j.val : ℝ) + 1 = i.val := by exact_mod_cast left
      rw [show (j.val : ℝ) - i.val = -1 by linarith]
      norm_num
    · have eq : (i.val : ℝ) + 1 = j.val := by exact_mod_cast right
      rw [show (j.val : ℝ) - i.val = 1 by linarith]
      norm_num
  have h := generator_commutator_contraction N (fun j => (j : ℝ)) lipschitz v
  unfold stateEnergy
  have point (i : Site N) :
      ((Complex.I • commutator (generator N) (coordinate N)).mulVec v) i =
        Complex.I * ((commutator (generator N) (coordinate N)).mulVec v) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  simp only [point, norm_mul, Complex.norm_I, one_mul]
  simpa only [coordinate, Complex.ofReal_natCast] using h

/-- Duhamel applied to the starting-site column, followed by the vector
integral estimate. The displayed premise is the entrywise specialization
of the already formalized observable-insertion identity. -/
theorem displacement_from_integral (N : ℕ) (b : Site N) {z : ℝ} (hz : 0 ≤ z)
    (duhamel : ∀ j,
      (((j.val : ℂ) - b.val) * spectralFlow N z j b) =
      ∫ t in (0 : ℝ)..z,
        ((spectralFlow N (z - t)).mulVec
          ((Complex.I • commutator (generator N) (coordinate N)).mulVec
            (fun k => spectralFlow N t k b))) j) :
    (∑ j, ‖amplitudeSeries N (generator N) z j b‖ ^ 2 *
      |(j.val : ℝ) - b.val| ^ 2) ≤ z ^ 2 := by
  classical
  let f (t : ℝ) := (spectralFlow N (z - t)).mulVec
    ((Complex.I • commutator (generator N) (coordinate N)).mulVec
      (fun k => spectralFlow N t k b))
  have cont (i : Site N) : Continuous (fun t => f t i) := by
    unfold f Matrix.mulVec dotProduct spectralFlow
    fun_prop
  have h := vector_integral_energy f cont hz (fun t _ => by
    dsimp only [f]
    rw [unitary_preserves_energy _ (spectralFlow_unitary N (z - t))]
    apply (unweighted_commutator_energy N _).trans
    unfold stateEnergy
    simpa only [amplitudeSeries_spectral] using (amplitudeSeries_mass N t b).le)
  have eq (i : Site N) :
      ‖∫ t in (0 : ℝ)..z, f t i‖ ^ 2 =
        ‖amplitudeSeries N (generator N) z i b‖ ^ 2 * |(i.val : ℝ) - b.val| ^ 2 := by
    rw [← duhamel, norm_mul, mul_pow, amplitudeSeries_spectral, mul_comm]
    have cast : ((i.val : ℂ) - b.val) = (((i.val : ℝ) - b.val : ℝ) : ℂ) := by push_cast; rfl
    rw [cast]
    simp [Real.norm_eq_abs]
  simpa only [stateEnergy, eq] using h

theorem mean_abs_displacement_of_second (N : ℕ) (b : Site N) {z : ℝ} (hz : 0 ≤ z)
    (second : (∑ j, ‖amplitudeSeries N (generator N) z j b‖ ^ 2 *
      |(j.val : ℝ) - b.val| ^ 2) ≤ z ^ 2) :
    ∑ j, ‖amplitudeSeries N (generator N) z j b‖ ^ 2 * |(j.val : ℝ) - b.val| ≤ z := by
  let p (j : Site N) := ‖amplitudeSeries N (generator N) z j b‖ ^ 2
  let d (j : Site N) := |(j.val : ℝ) - b.val|
  have cs := weighted_cauchy p d (fun _ => sq_nonneg _)
  rw [show (∑ j, p j) = 1 from amplitudeSeries_mass N z b, one_mul] at cs
  have n : 0 ≤ ∑ j, p j * d j := Finset.sum_nonneg fun j _ => by dsimp [p, d]; positivity
  have sq := cs.trans second
  change ∑ j, p j * d j ≤ z
  by_contra! h
  have mul := mul_pos (sub_pos.mpr h) (show 0 < (∑ j, p j * d j) + z by linarith)
  nlinarith only [mul, sq]

end QuantumPath
