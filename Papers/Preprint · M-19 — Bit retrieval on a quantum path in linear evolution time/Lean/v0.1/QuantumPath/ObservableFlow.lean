import QuantumPath.FiniteDisplacement
import QuantumPath.FinitePropagation

namespace QuantumPath

open MeasureTheory
open scoped BigOperators

theorem spectralFlow_symm (N : ℕ) (z : ℂ) (u v : Site N) :
    spectralFlow N z u v = spectralFlow N z v u := by
  unfold spectralFlow
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem spectralFlow_right_derivative (N : ℕ) (z : ℂ) (u v : Site N) :
    HasDerivAt (fun t => spectralFlow N t u v)
      (∑ i, spectralFlow N z u i * (-Complex.I * generator N i v)) z := by
  have eq : (fun t => spectralFlow N t u v) = fun t => spectralFlow N t v u :=
    funext fun t => spectralFlow_symm N t u v
  rw [eq]
  convert spectralFlow_derivative N z v u using 1
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [generator_symmetric N v i, spectralFlow_symm N z i u]
  ring

noncomputable def insertedObservable (N : ℕ) (z : ℂ) (g : Site N → ℂ)
    (u v : Site N) (t : ℂ) : ℂ :=
  ∑ j, spectralFlow N (z - t) u j * g j * spectralFlow N t j v

/-- The derivative of an inserted diagonal observable, in entries. -/
theorem insertedObservable_derivative (N : ℕ) (z : ℂ) (g : Site N → ℂ)
    (u v : Site N) (t : ℂ) :
    HasDerivAt (insertedObservable N z g u v)
      (∑ i, ∑ j, spectralFlow N (z - t) u i *
        (Complex.I * (commutator (generator N) (Matrix.diagonal g)) i j) *
        spectralFlow N t j v) t := by
  classical
  let L := spectralFlow N (z - t)
  let R := spectralFlow N t
  let A := fun i j => -Complex.I * generator N i j
  have part (j : Site N) :
      HasDerivAt (fun s => spectralFlow N (z - s) u j * g j * spectralFlow N s j v)
        (-(∑ i, L u i * A i j) * g j * R j v +
          L u j * g j * ∑ i, A j i * R i v) t := by
    have inner : HasDerivAt (fun s : ℂ => z - s) (-1 : ℂ) t := by
      simpa using (hasDerivAt_const t z).sub (hasDerivAt_id t)
    have left := (spectralFlow_right_derivative N (z - t) u j).comp t inner
    have right := spectralFlow_derivative N t j v
    have h := (left.mul_const (g j)).mul right
    simpa [Function.comp_def, L, R, A, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul] using h
  have all : HasDerivAt (insertedObservable N z g u v)
      (∑ j, (-(∑ i, L u i * A i j) * g j * R j v +
        L u j * g j * ∑ i, A j i * R i v)) t := by
    unfold insertedObservable
    first | exact HasDerivAt.sum (fun j _ => part j) | exact?
  convert all using 1
  have minus :
      (∑ j, -(∑ i, L u i * A i j) * g j * R j v) =
        ∑ i, ∑ j, -(L u i * A i j) * g j * R j v := by
    simp only [← Finset.sum_neg_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
  have plus :
      (∑ i, L u i * g i * ∑ j, A i j * R j v) =
        ∑ i, ∑ j, L u i * g i * (A i j * R j v) := by
    simp only [Finset.mul_sum]
  rw [Finset.sum_add_distrib, minus, plus, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [commutator_diag_entry]
  dsimp [L, R, A]
  ring

/-- Entrywise observable insertion identity specialized to real time. -/
theorem observable_integral (N : ℕ) (z : ℝ) (g : Site N → ℂ) (u v : Site N) :
    (g u - g v) * spectralFlow N z u v =
      ∫ t in (0 : ℝ)..z,
        ∑ i, ∑ j, spectralFlow N ((z - t : ℝ) : ℂ) u i *
          (Complex.I * (commutator (generator N) (Matrix.diagonal g)) i j) *
          spectralFlow N t j v := by
  classical
  let f (t : ℝ) := insertedObservable N z g u v t
  let d (t : ℝ) := ∑ i, ∑ j, spectralFlow N ((z - t : ℝ) : ℂ) u i *
    (Complex.I * (commutator (generator N) (Matrix.diagonal g)) i j) * spectralFlow N t j v
  have derivative (t : ℝ) : HasDerivAt f (d t) t := by
    have ext := restrict_complex_curve (insertedObservable_derivative N (z : ℂ) g u v (t : ℂ))
    simpa only [f, d, Complex.ofReal_sub] using ext
  have cont : Continuous d := by
    unfold d spectralFlow
    fun_prop
  have eq : (∫ t in (0 : ℝ)..z, d t) = f z - f 0 := by
    first
    | exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => derivative t) cont.intervalIntegrable
    | exact?
  have zero (i j : Site N) : spectralFlow N 0 i j = if i = j then 1 else 0 := by
    simpa only [Complex.ofReal_zero, amplitudeSeries_spectral] using
      amplitudeSeries_zero N (generator N) i j
  have last : f z = g u * spectralFlow N z u v := by
    simp only [f, insertedObservable, sub_self, zero]
    rw [Finset.sum_eq_single u]
    · simp
    · intro j _ ne
      simp [Ne.symm ne]
    · simp
  have first : f 0 = spectralFlow N z u v * g v := by
    simp only [f, insertedObservable, Complex.ofReal_zero, sub_zero, zero]
    rw [Finset.sum_eq_single v]
    · simp
    · intro j _ ne
      simp [ne]
    · simp
  rw [last, first] at eq
  calc
    _ = g u * spectralFlow N z u v - spectralFlow N z u v * g v := by ring
    _ = _ := eq.symm

/-- Both finite displacement estimates of (eq:displacement). -/
theorem finite_path_displacement (N : ℕ) (b : Site N) {z : ℝ} (hz : 0 ≤ z) :
    (∑ j, ‖amplitudeSeries N (generator N) z j b‖ ^ 2 * |(j.val : ℝ) - b.val| ^ 2) ≤ z ^ 2 ∧
      (∑ j, ‖amplitudeSeries N (generator N) z j b‖ ^ 2 * |(j.val : ℝ) - b.val|) ≤ z := by
  have second := displacement_from_integral N b hz (fun j => by
    rw [observable_integral N z (fun k => (k.val : ℂ)) j b]
    change (∫ t in (0 : ℝ)..z, ∑ i, ∑ k, _) = _
    congr 1
    funext t
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, coordinate,
      Finset.mul_sum, mul_assoc])
  exact ⟨second, mean_abs_displacement_of_second N b hz second⟩

end QuantumPath
