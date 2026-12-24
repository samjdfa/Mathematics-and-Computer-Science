import QuantumPath.TimingTolerance
import QuantumPath.PathQueryModel

namespace QuantumPath

open scoped BigOperators

variable {H : Type} [Fintype H] [DecidableEq H]

namespace PathQuery

variable {N : ℕ}

theorem trace_operation_total {n : ℕ} (K : Fin n → Matrix H H ℂ)
    (closed : ∑ j, (K j).conjTranspose*K j=1) (ρ : Matrix H H ℂ) :
    (∑ j, (K j*ρ*(K j).conjTranspose).trace.re) = ρ.trace.re := by
  have cycle (A B : Matrix H H ℂ) : (A*B).trace = (B*A).trace := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [mul_comm]
  have eq (j : Fin n) : (K j*ρ*(K j).conjTranspose).trace =
      ((K j).conjTranspose*K j*ρ).trace := by
    rw [cycle (K j*ρ) _, ← Matrix.mul_assoc]
  rw [← Complex.re_sum]
  simp only [eq, ← Matrix.trace_sum, ← Finset.sum_mul, closed, Matrix.one_mul]

private theorem position_trace (z : ℝ) (from next : Site N) (ρ : Matrix H H ℂ) :
    (positionOperation from next z * ρ * (positionOperation from next z).conjTranspose).trace.re =
      bornPosition N from next z * ρ.trace.re := by
  rw [position_probability]
  simp [Complex.mul_re]

private theorem dist_triangle (a b c : ℕ) :
    displacement a c ≤ displacement a b + displacement b c := by
  unfold displacement
  convert abs_add_le ((a : ℝ)-b) ((b : ℝ)-c) using 1 <;> ring

noncomputable def expectedPath (bits : ℕ → Bool) : PathQuery N H → Site N → Matrix H H ℂ → ℝ
  | .answer _, _, _ => 0
  | .read t, x, ρ => expectedPath bits (t (bits x.val)) x ρ
  | .operation _ K _ t, x, ρ => ∑ i, expectedPath bits (t i) x (K i*ρ*(K i).conjTranspose)
  | .wait z _ t, x, ρ =>
    ∑ j, let K := positionOperation x j z
      let branch := K*ρ*K.conjTranspose
      displacement j.val x.val * branch.trace.re + expectedPath bits (t j) j branch

noncomputable def expectedTime (a : ℝ) (bits : ℕ → Bool) :
    PathQuery N H → Site N → Matrix H H ℂ → ℝ
  | .answer _, _, _ => 0
  | .read t, x, ρ => expectedTime a bits (t (bits x.val)) x ρ
  | .operation _ K _ t, x, ρ => ∑ i, expectedTime a bits (t i) x (K i*ρ*(K i).conjTranspose)
  | .wait z _ t, x, ρ =>
    (z/a)*ρ.trace.re + ∑ j, expectedTime a bits (t j) j
      (positionOperation x j z*ρ*(positionOperation x j z).conjTranspose)

theorem path_cost_le (a : ℝ) (ha : 0 < a) (bits : ℕ → Bool) (T : PathQuery N H)
    (x : Site N) (ρ : Matrix H H ℂ) (positive : QueryTree.Positive ρ) :
    T.expectedPath bits x ρ ≤ a*T.expectedTime a bits x ρ := by
  induction T generalizing x ρ with
  | answer => simp [expectedPath, expectedTime]
  | read branch ih => exact ih (bits x.val) x ρ positive
  | operation n K closed branch ih =>
    simp only [expectedPath, expectedTime, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => ih j x _ (QueryTree.positive_branch positive _)
  | wait z hz branch ih =>
    simp only [expectedPath, expectedTime, Finset.sum_add_distrib]
    have travel :
        (∑ j, displacement j.val x.val *
          (positionOperation x j z * ρ * (positionOperation x j z).conjTranspose).trace.re)
          ≤ z*ρ.trace.re := by
      simp only [position_trace, ← mul_assoc, ← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (QueryTree.trace_nonnegative positive)
      simpa only [bornPosition, ← amplitudeSeries_spectral, displacement, mul_comm] using
        (finite_path_displacement N x hz).2
    have follow : (∑ j, expectedPath bits (branch j) j
          (positionOperation x j z*ρ*(positionOperation x j z).conjTranspose)) ≤
          a*∑ j, expectedTime a bits (branch j) j
            (positionOperation x j z*ρ*(positionOperation x j z).conjTranspose) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => ih j j _ (QueryTree.positive_branch positive _)
    refine (add_le_add travel follow).trans_eq ?_
    field_simp [ha.ne'] <;> ring

/-- Probability of observing a site at distance at least r from the
initial site. The currently observed site is included. -/
noncomputable def exposure (origin : Site N) (r : ℝ) (bits : ℕ → Bool) :
    PathQuery N H → Site N → Matrix H H ℂ → ℝ
  | .answer _, x, ρ => if r ≤ displacement x.val origin.val then ρ.trace.re else 0
  | .read t, x, ρ => if r ≤ displacement x.val origin.val then ρ.trace.re
      else exposure origin r bits (t (bits x.val)) x ρ
  | .operation _ K _ t, x, ρ => if r ≤ displacement x.val origin.val then ρ.trace.re
      else ∑ i, exposure origin r bits (t i) x (K i*ρ*(K i).conjTranspose)
  | .wait z _ t, x, ρ => if r ≤ displacement x.val origin.val then ρ.trace.re
      else ∑ j, exposure origin r bits (t j) j
        (positionOperation x j z*ρ*(positionOperation x j z).conjTranspose)

theorem expectedPath_nonneg (bits : ℕ → Bool) (T : PathQuery N H) (x : Site N)
    (ρ : Matrix H H ℂ) (positive : QueryTree.Positive ρ) :
    0 ≤ T.expectedPath bits x ρ := by
  induction T generalizing x ρ with
  | answer => exact le_rfl
  | read t ih => exact ih _ _ _ positive
  | operation n K closed t ih =>
    exact Finset.sum_nonneg (fun i _ => ih i _ _ (QueryTree.positive_branch positive _))
  | wait z hz t ih =>
    exact Finset.sum_nonneg fun j _ =>
      add_nonneg (mul_nonneg (abs_nonneg _)
        (QueryTree.trace_nonnegative (QueryTree.positive_branch positive _)))
        (ih j j _ (QueryTree.positive_branch positive _))

theorem exposure_path_bound (origin : Site N) (r : ℝ) (bits : ℕ → Bool)
    (T : PathQuery N H) (x : Site N) (ρ : Matrix H H ℂ) (positive : QueryTree.Positive ρ) :
    r*T.exposure origin r bits x ρ ≤
      displacement x.val origin.val*ρ.trace.re + T.expectedPath bits x ρ := by
  have direct (T : PathQuery N H) (close : r ≤ displacement x.val origin.val) :
      r*ρ.trace.re ≤ displacement x.val origin.val*ρ.trace.re+T.expectedPath bits x ρ :=
    (mul_le_mul_of_nonneg_right close (QueryTree.trace_nonnegative positive)).trans
      (le_add_of_nonneg_right (expectedPath_nonneg bits T x ρ positive))
  induction T generalizing x ρ with
  | answer b =>
    by_cases hit : r ≤ displacement x.val origin.val
    · simpa [exposure, hit] using direct _ ρ positive (.answer b) hit
    · simp [exposure, hit, expectedPath, mul_nonneg (abs_nonneg _) (QueryTree.trace_nonnegative positive)]
  | read t ih =>
    by_cases hit : r ≤ displacement x.val origin.val
    · simpa [exposure, hit] using direct _ ρ positive (.read t) hit
    · simpa [exposure, hit, expectedPath] using ih (bits x.val) x ρ positive
  | operation n K closed t ih =>
    by_cases hit : r ≤ displacement x.val origin.val
    · simpa [exposure, hit] using direct _ ρ positive (.operation n K closed t) hit
    · simp only [exposure, if_neg hit, expectedPath, Finset.mul_sum]
      have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
        ih i x (K i*ρ*(K i).conjTranspose) (QueryTree.positive_branch positive _))
      rwa [Finset.sum_add_distrib, ← Finset.mul_sum, trace_operation_total K closed ρ] at h
  | wait z hz t ih =>
    by_cases hit : r ≤ displacement x.val origin.val
    · simpa [exposure, hit] using direct _ ρ positive (.wait z hz t) hit
    · simp only [exposure, if_neg hit, expectedPath, Finset.mul_sum, Finset.sum_add_distrib]
      let P := fun j : Site N => positionOperation (H := H) x j z
      have union := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
        ih j j (P j*ρ*(P j).conjTranspose) (QueryTree.positive_branch positive _))
      rw [Finset.sum_add_distrib] at union
      apply union.trans
      rw [← trace_operation_total P (positionOperation_closed x z) ρ, Finset.mul_sum]
      simp only [← Finset.sum_add_distrib, add_assoc]
      apply Finset.sum_le_sum
      intro j _
      rw [← add_mul, add_comm (displacement x.val origin.val)]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (dist_triangle j.val x.val origin.val)
        (QueryTree.trace_nonnegative (QueryTree.positive_branch positive _))) _

theorem actual_protocol_exposure (origin : Site N) {r a : ℝ} (r0 : 0 < r) (a0 : 0 < a)
    (bits : ℕ → Bool) (T : PathQuery N H) (ρ : Matrix H H ℂ) (positive : QueryTree.Positive ρ) :
    T.exposure origin r bits origin ρ ≤ a*T.expectedTime a bits origin ρ/r := by
  apply (le_div_iff₀ r0).mpr
  rw [mul_comm]
  have e := exposure_path_bound origin r bits T origin ρ positive
  simp only [displacement, sub_self, abs_zero, zero_mul, zero_add] at e
  exact e.trans (path_cost_le a a0 bits T origin ρ positive)

/-- At the right endpoint the distance-r event is exactly the first
observation among sites at most N-r. Thus the event bounded above is
the same event counted by the logical censor. -/
theorem exposure_equals_censor_mass (T : PathQuery N H) (m : ℕ) (inside : m < N)
    (bits : ℕ → Bool) (accept : Bool) (x : Site N) (ρ : Matrix H H ℂ) :
    T.exposure (Fin.last N) ((N : ℝ)-m) bits x ρ =
      if x.val ≤ m then ρ.trace.re else (((T.toQueryTree x).massUntil m bits accept ρ).2).re := by
  have distance (x : Site N) :
      ((N : ℝ)-m ≤ displacement x.val (Fin.last N).val) ↔ x.val ≤ m := by
    have xN : (x.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ x.isLt
    simp only [displacement, Fin.val_last, abs_of_nonpos (sub_nonpos.mpr xN)]
    exact ⟨fun h => by exact_mod_cast (show (x.val : ℝ) ≤ m by linarith), fun h => by
      have t : (x.val : ℝ) ≤ m := by exact_mod_cast h
      linarith⟩
  induction T generalizing x ρ with
  | answer b => simp [exposure, toQueryTree, QueryTree.massUntil, distance]
  | read t ih => simp [exposure,toQueryTree,QueryTree.massUntil,distance,ih]
  | operation n K closed t ih =>
    by_cases hit : x.val ≤ m <;>
      simp [exposure,toQueryTree,QueryTree.massUntil,distance,hit,ih,Complex.re_sum]
  | wait z hz t ih =>
    by_cases hit : x.val ≤ m
    · simp [exposure,distance,hit]
    · simp only [exposure,distance,if_neg hit,toQueryTree,QueryTree.massUntil,Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [ih]
      by_cases found : j.val ≤ m <;> simp [found]

end PathQuery
end QuantumPath
