import QuantumPath.ObservableFlow

namespace QuantumPath

open MeasureTheory
open scoped BigOperators ComplexConjugate

noncomputable def evolvedObservable (N : ℕ) (D : Matrix (Site N) (Site N) ℂ)
    (b : Site N) (t : ℂ) : ℂ :=
  (spectralFlow N (-t) * D * spectralFlow N t) b b

theorem evolvedObservable_derivative (N : ℕ) (D : Matrix (Site N) (Site N) ℂ)
    (b : Site N) (t : ℂ) :
    HasDerivAt (evolvedObservable N D b)
      (evolvedObservable N (Complex.I • commutator (generator N) D) b t) t := by
  let U := spectralFlow N (-t)
  let V := spectralFlow N t
  let H := generator N
  let A : Matrix (Site N) (Site N) ℂ := (-Complex.I) • H
  have left (j : Site N) : HasDerivAt (fun s => spectralFlow N (-s) b j) (-(U * A) b j) t := by
    have h := (spectralFlow_right_derivative N (-t) b j).comp t (hasDerivAt_id t).neg
    simpa [Function.comp_def, U, A, H, Matrix.mul_apply, smul_eq_mul] using h
  have right (j : Site N) : HasDerivAt (fun s => spectralFlow N s j b) ((A * V) j b) t := by
    simpa only [A, H, V, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
      smul_eq_mul] using spectralFlow_derivative N t j b
  have leftProduct (j : Site N) : HasDerivAt (fun s => (spectralFlow N (-s) * D) b j)
      (((-(U * A)) * D) b j) t := by
    simp only [Matrix.mul_apply, Matrix.neg_apply]
    first | exact HasDerivAt.sum (fun i _ => (left i).mul_const (D i j)) | exact?
  have terms (j : Site N) :
      HasDerivAt (fun s => (spectralFlow N (-s) * D) b j * spectralFlow N s j b)
        (((( -(U * A)) * D) b j) * V j b + (U * D) b j * (A * V) j b) t :=
    (leftProduct j).mul (right j)
  have sumDeriv :
      HasDerivAt (evolvedObservable N D b)
        (((-(U * A)) * D * V + U * D * (A * V)) b b) t := by
    unfold evolvedObservable
    simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    first | exact HasDerivAt.sum (fun j _ => terms j) | exact?
  have mat : (-(U * A)) * D * V + U * D * (A * V) =
      U * (Complex.I • commutator H D) * V := by
    have inside : -(A * D) + D * A = Complex.I • commutator H D := by
      simp only [A, smul_mul_assoc, mul_smul_comm, neg_smul, neg_neg, commutator, smul_sub,
        sub_eq_add_neg]
    rw [← inside]
    noncomm_ring
  rw [mat] at sumDeriv
  exact sumDeriv

theorem evolvedObservable_second (N : ℕ) (D : Matrix (Site N) (Site N) ℂ)
    (b : Site N) (t : ℂ) :
    HasDerivAt (evolvedObservable N (Complex.I • commutator (generator N) D) b)
      (evolvedObservable N
        (-commutator (generator N) (commutator (generator N) D)) b t) t := by
  convert evolvedObservable_derivative N (Complex.I • commutator (generator N) D) b t using 1
  have comm (T : Matrix (Site N) (Site N) ℂ) :
      commutator (generator N) (Complex.I • T) = Complex.I • commutator (generator N) T := by
    simp [commutator, mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [comm, smul_smul, Complex.I_mul_I, neg_one_smul]

theorem spectralFlow_zero_matrix (N : ℕ) : spectralFlow N 0 = 1 := by
  ext i j
  simpa [Matrix.one_apply, amplitudeSeries_spectral] using
    amplitudeSeries_zero N (generator N) i j

theorem evolvedObservable_zero (N : ℕ) (D : Matrix (Site N) (Site N) ℂ) (b : Site N) :
    evolvedObservable N D b 0 = D b b := by
  simp [evolvedObservable, spectralFlow_zero_matrix]

theorem evolvedObservable_neg_conj (N : ℕ) (t : ℝ) (i j : Site N) :
    spectralFlow N (-(t : ℂ)) i j = conj (spectralFlow N t i j) := by
  unfold spectralFlow
  simp only [map_sum, map_mul, Complex.conj_ofReal, Complex.conj_exp, map_neg, Complex.conj_I]
  apply Finset.sum_congr rfl
  intro k _
  congr 2
  ring

theorem evolvedObservable_diagonal (N : ℕ) (g : Site N → ℂ) (b : Site N) (t : ℝ) :
    evolvedObservable N (Matrix.diagonal g) b t =
      ∑ j, g j * (‖spectralFlow N t j b‖ ^ 2 : ℝ) := by
  unfold evolvedObservable
  simp only [Matrix.mul_apply, Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro j _
  rw [evolvedObservable_neg_conj, spectralFlow_symm N t b j]
  calc
    conj (spectralFlow N t j b) * g j * spectralFlow N t j b =
        g j * (spectralFlow N t j b * conj (spectralFlow N t j b)) := by ring
    _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Integrate the acceleration against the triangular time kernel. -/
theorem integrate_second_complex (f v a : ℝ → ℂ)
    (df : ∀ t, HasDerivAt f (v t) t) (dv : ∀ t, HasDerivAt v (a t) t)
    (continuous : Continuous a) (z : ℝ) :
    f z = f 0 + (z : ℂ) * v 0 + ∫ t in (0 : ℝ)..z, (z - t : ℝ) • a t := by
  let F (t : ℝ) := (z - t : ℝ) • v t + f t
  have deriv (t : ℝ) : HasDerivAt F ((z - t : ℝ) • a t) t := by
    have first : HasDerivAt (fun x : ℝ => z - x) (-1) t := by
      simpa using (hasDerivAt_const t z).sub (hasDerivAt_id t)
    convert (first.smul (dv t)).add (df t) using 1
    simp [add_assoc]
  have ci : Continuous (fun t : ℝ => (z - t) • a t) :=
    (continuous_const.sub continuous_id).smul continuous
  have eq : (∫ t in (0 : ℝ)..z, (z - t : ℝ) • a t) = F z - F 0 := by
    first | exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv t) ci.intervalIntegrable
          | exact?
  rw [eq]
  simp only [F, sub_self, zero_smul, zero_add, sub_zero, Complex.real_smul]
  abel

theorem integrated_diagonal_virial (N : ℕ) (g : Site N → ℂ) (b : Site N) (z : ℝ) :
    evolvedObservable N (Matrix.diagonal g) b z =
      g b + ∫ t in (0 : ℝ)..z, (z - t : ℝ) •
        evolvedObservable N
          (-commutator (generator N) (commutator (generator N) (Matrix.diagonal g))) b t := by
  let D := Matrix.diagonal g
  let K := -commutator (generator N) (commutator (generator N) D)
  have eq := integrate_second_complex (fun t => evolvedObservable N D b t)
    (fun t => evolvedObservable N (Complex.I • commutator (generator N) D) b t)
    (fun t => evolvedObservable N K b t)
    (fun t => restrict_complex_curve (evolvedObservable_derivative N D b t))
    (fun t => restrict_complex_curve (evolvedObservable_second N D b t))
    (by unfold evolvedObservable spectralFlow; fun_prop) z
  rw [evolvedObservable_zero, evolvedObservable_zero] at eq
  simpa [D, K, commutator_diag_entry, Matrix.smul_apply] using eq

theorem finite_mean_virial (N : ℕ) (hN : 1 ≤ N) (b : Site N) (z : ℝ) :
    (∑ j : Site N, (j.val : ℂ) * (‖spectralFlow N z j b‖ ^ 2 : ℝ)) =
      (b.val : ℂ) + ∫ t in (0 : ℝ)..z, (z - t : ℝ) •
       ((((‖spectralFlow N t 0 b‖ ^ 2 : ℝ) : ℂ) -
        (‖spectralFlow N t (Fin.last N) b‖ ^ 2 : ℝ)) / 2) := by
  have eq := integrated_diagonal_virial N (fun j => (j.val : ℂ)) b z
  rw [first_finite_virial hN, evolvedObservable_diagonal] at eq
  rw [eq]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  congr 1
  rw [evolvedObservable_diagonal]
  simp only [sub_div, Finset.sum_sub_distrib, sub_mul, ite_div, ite_mul, zero_mul, zero_div]
  congr 1
  · rw [Finset.sum_eq_single (0 : Site N)]
    · simp [div_eq_mul_inv, mul_comm]
    · intro j _ ne
      simp [show j.val ≠ 0 from fun h => ne (Fin.ext h)]
    · simp
  · rw [Finset.sum_eq_single (Fin.last N)]
    · simp [div_eq_mul_inv, mul_comm]
    · intro j _ ne
      simp [show j.val ≠ N from fun h => ne (Fin.ext h)]
    · simp

end QuantumPath
