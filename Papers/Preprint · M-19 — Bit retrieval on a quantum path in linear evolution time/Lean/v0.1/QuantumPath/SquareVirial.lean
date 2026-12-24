import QuantumPath.VirialEvolution

namespace QuantumPath

open MeasureTheory
open scoped BigOperators ComplexConjugate

private theorem evolved_sub (N : ℕ) (A B : Matrix (Site N) (Site N) ℂ) (b : Site N) (t : ℂ) :
    evolvedObservable N (A - B) b t =
      evolvedObservable N A b t - evolvedObservable N B b t := by
  simp [evolvedObservable, mul_sub, sub_mul]

private theorem evolved_scale (N : ℕ) (a : ℂ) (A : Matrix (Site N) (Site N) ℂ) (b : Site N) (t : ℂ) :
    evolvedObservable N (a • A) b t = a * evolvedObservable N A b t := by
  simp [evolvedObservable, mul_smul_comm, smul_mul_assoc, smul_eq_mul]

private theorem evolve_commuting (N : ℕ) (A : Matrix (Site N) (Site N) ℂ) (b : Site N)
    (commutes : commutator (generator N) A = 0) (t : ℝ) :
    evolvedObservable N A b t = A b b := by
  let f (s : ℝ) := evolvedObservable N A b s
  have deriv (s : ℝ) : HasDerivAt f 0 s := by
    simpa [f, commutes, evolvedObservable] using
      restrict_complex_curve (evolvedObservable_derivative N A b (s : ℂ))
  have eq : (∫ _s in (0 : ℝ)..t, (0 : ℂ)) = f t - f 0 := by
    first | exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => deriv s) continuous_const.intervalIntegrable | exact?
  have equal : f t = f 0 := sub_eq_zero.mp (by simpa using eq.symm)
  exact equal.trans (evolvedObservable_zero N A b)

theorem site_generator_energy (N : ℕ) (b : Site N) :
    (generator N ^ 2) b b =
      ((if 0 < b.val then 1 else 0) + (if b.val < N then 1 else 0)) / (4 : ℂ) := by
  rw [pow_two, Matrix.mul_apply]
  have each (i : Site N) : generator N b i * generator N i b =
      (if separation b i = 1 then (1 : ℂ) else 0) / 4 := by
    rw [generator_symmetric N i b]
    by_cases edge : separation b i = 1 <;> norm_num [generator, edge]
  simp only [each, ← Finset.sum_div]
  rw [adjacent_sum (fun _ => (1 : ℂ))]

theorem endpoint_probability (N : ℕ) (b : Site N) (t : ℝ) :
    evolvedObservable N (endpointProjection N) b t =
      ↑(‖spectralFlow N t (Fin.last N) b‖ ^ 2 : ℝ) := by
  rw [endpointProjection, evolvedObservable_diagonal, Finset.sum_eq_single (Fin.last N)]
  · simp
  · intro j _ hj
    have ne : j.val ≠ N := fun eq => hj (Fin.ext eq)
    simp [ne]
  · simp

noncomputable def virialConstant (b : ℕ) : ℝ := if b = 0 then 3 / 4 else 1 / 2

/-- The square-coordinate identity with its exact right endpoint
correction, for an initial site strictly to the left of that endpoint. -/
theorem finite_square_virial (N : ℕ) (b : Site N) (below : b.val < N) (z : ℝ) :
    (∑ j : Site N, ((j.val : ℂ) + 1)^2 * (‖spectralFlow N z j b‖ ^ 2 : ℝ)) =
      ((b.val : ℂ) + 1)^2 + (virialConstant b.val : ℂ) * (z : ℂ)^2 -
        ((N : ℂ) + 2) * ∫ t in (0 : ℝ)..z, (z - t : ℝ) •
          (↑(‖spectralFlow N t (Fin.last N) b‖ ^ 2 : ℝ) : ℂ) := by
  let P := endpointProjection N
  let H := generator N
  let f (t : ℝ) : ℂ := (‖spectralFlow N t (Fin.last N) b‖ ^ 2 : ℝ)
  have force (t : ℝ) :
      evolvedObservable N
        ((2 : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) -
          (2 : ℂ) • H ^ 2 - ((N : ℂ) + 2) • P) b t =
        2 * (virialConstant b.val : ℂ) - ((N : ℂ) + 2) * f t := by
    simp only [evolved_sub, evolved_scale]
    rw [evolve_commuting N 1 b (by simp [commutator]) t,
      evolve_commuting N (H ^ 2) b (by dsimp [H]; unfold commutator; noncomm_ring) t,
      Matrix.one_apply_eq, show P = endpointProjection N by rfl, endpoint_probability]
    unfold f
    rw [show H = generator N by rfl, site_generator_energy, if_pos below]
    by_cases zero : b.val = 0
    · simp only [virialConstant, zero, lt_self_iff_false, if_false, if_true, Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.ofReal_one, zero_add]
      ring
    · rw [if_pos (Nat.pos_of_ne_zero zero)]
      simp only [virialConstant, zero, if_false, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.ofReal_one]
      ring
  have identity := integrated_diagonal_virial N (fun j => ((j.val : ℂ) + 1)^2) b z
  rw [evolvedObservable_diagonal, ← squareCoordinate, second_finite_virial (by omega : 1 ≤ N)] at identity
  simp only [H, P] at force
  simp only [force] at identity
  rw [identity]
  let g (t : ℝ) : ℂ := (z - t : ℝ) • f t
  let a := (virialConstant b.val : ℂ)
  have cg : Continuous g := by unfold g f spectralFlow; fun_prop
  have h₁ : Continuous (fun t : ℝ => (z - t : ℝ) • (2 * a)) := by fun_prop
  have eq (t : ℝ) : (z - t : ℝ) • (2 * a - ((N : ℂ) + 2) * f t) =
      (z - t : ℝ) • (2 * a) - ((N : ℂ) + 2) * g t := by
    simp only [g, Complex.real_smul]
    ring
  change ((b.val : ℂ) + 1)^2 + (∫ t in (0 : ℝ)..z, _) = _
  simp only [eq]
  rw [intervalIntegral.integral_sub h₁.intervalIntegrable
    (continuous_const.mul cg).intervalIntegrable, intervalIntegral.integral_const_mul]
  have primitive (t : ℝ) : HasDerivAt (fun s : ℝ => ((2*z*s-s^2 : ℝ) : ℂ) * a)
      ((z - t : ℝ) • (2 * a)) t := by
    have h := ((hasDerivAt_id t).const_mul (2*z)).sub ((hasDerivAt_id t).pow 2)
    have embed := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h).mul_const a
    convert embed using 1
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have integral : (∫ t in (0 : ℝ)..z, (z - t : ℝ) • (2 * a)) = a * (z : ℂ)^2 := by
    have eq' : (∫ t in (0 : ℝ)..z, (z - t : ℝ) • (2 * a)) =
        ((2*z*z-z^2 : ℝ) : ℂ) * a - ((2*z*0-0^2 : ℝ) : ℂ) * a := by
      first | exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => primitive t) h₁.intervalIntegrable | exact?
    rw [eq']
    push_cast
    ring
  rw [integral]
  dsimp [g, f, a]
  ring

end QuantumPath
