import QuantumPath.HalfLineMoments
import QuantumPath.TaylorRemainder

namespace QuantumPath

open MeasureTheory

/-- Integrating the two-site edge estimate with rate s = sinh θ.
The discarded lower endpoint term is nonnegative. -/
theorem edge_integral_bound (rRate s z : ℝ) (hs : 0 < s) :
    (∫ t in (0 : ℝ)..z, Real.exp (-rRate + t * s) / Real.sqrt 2) ≤
      Real.exp (-rRate + z * s) / (Real.sqrt 2 * s) := by
  let d := Real.sqrt 2 * s
  have dpos : 0 < d := by dsimp [d]; positivity
  have deriv (x : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-rRate + t * s) / d)
      (Real.exp (-rRate + x * s) / Real.sqrt 2) x := by
    have inner : HasDerivAt (fun t : ℝ => -rRate + t * s) s x := by
      simpa using (hasDerivAt_const x (-rRate)).add ((hasDerivAt_id x).mul_const s)
    have chain := ((Real.hasDerivAt_exp (-rRate + x * s)).comp x inner).div_const d
    convert chain using 1
    dsimp [d]
    field_simp [ne_of_gt hs, show Real.sqrt (2 : ℝ) ≠ 0 by positivity]
  have cont : Continuous (fun t : ℝ => Real.exp (-rRate + t * s) / Real.sqrt 2) := by fun_prop
  have eq : (∫ t in (0 : ℝ)..z, Real.exp (-rRate + t * s) / Real.sqrt 2) =
      Real.exp (-rRate + z * s) / d - Real.exp (-rRate + 0 * s) / d := by
    first | exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => deriv x) cont.intervalIntegrable | exact?
  rw [eq]
  exact sub_le_self _ (div_nonneg (Real.exp_nonneg _) dpos.le)

private theorem exp_one_lt_three : Real.exp 1 < 3 := by
  have h := exp_le_geometric (x := (1 / 8 : ℝ)) (by norm_num) (by norm_num)
  have power := pow_le_pow_left₀ (Real.exp_nonneg _) h 8
  rw [← Real.exp_nat_mul] at power
  norm_num at power
  linarith

private theorem sinh_log_eight : Real.sinh (Real.log 8) = 63 / 16 := by
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
  norm_num

/-- From the cut-edge Duhamel bound and the two potential-vector
bounds, obtain the paper's exact remote-endpoint error. -/
theorem remote_endpoint_finish (d r : ℕ) (rge : d ≤ r) (hD : 0 < d) (err normDiff : ℝ)
    (duhamel : normDiff ≤
      Real.exp (-Real.log 8 * (r : ℝ) + ((d : ℝ) / 4) * Real.sinh (Real.log 8)) /
        (Real.sqrt 2 * Real.sinh (Real.log 8)))
    (compare : |err| ≤ 2 * Real.sqrt (5 / 4 : ℝ) * normDiff) :
    |err| ≤ (1 / 2 : ℝ) ^ (d + 1) := by
  have logr : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have rcast : (d : ℝ) ≤ r := by exact_mod_cast rge
  have expBound :
      Real.exp (-Real.log 8 * (r : ℝ) + ((d : ℝ) / 4) * Real.sinh (Real.log 8)) ≤
        (3 / 8 : ℝ) ^ d := by
    rw [sinh_log_eight]
    calc
      _ ≤ Real.exp (-(d : ℝ) * Real.log 8 + (d : ℝ)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left rcast logr]
      _ = (Real.exp 1 / 8) ^ d := by
        rw [Real.exp_add, show -(d : ℝ) * Real.log 8 = -((d : ℝ) * Real.log 8) by ring,
          Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 8),
          show (d : ℝ) = (d : ℝ) * 1 by ring, Real.exp_nat_mul, div_pow]
        ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith [exp_one_lt_three]) _
  have factor : 2 * Real.sqrt (5 / 4 : ℝ) /
      (Real.sqrt 2 * Real.sinh (Real.log 8)) ≤ 1 / 2 := by
    rw [sinh_log_eight]
    apply (div_le_iff₀ (by positivity)).2
    have sqrt2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have sqrt125 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 4)
    by_contra! fail
    have q := mul_pos (sub_pos.mpr fail)
      (show 0 < 2 * Real.sqrt (5 / 4 : ℝ) + 1 / 2 * (Real.sqrt 2 * (63 / 16)) by positivity)
    nlinarith only [sqrt2, sqrt125, q]
  have denPos : 0 < Real.sqrt 2 * Real.sinh (Real.log 8) := by rw [sinh_log_eight]; positivity
  calc
    _ ≤ 2 * Real.sqrt (5 / 4 : ℝ) * normDiff := compare
    _ ≤ 2 * Real.sqrt (5 / 4 : ℝ) * ((3 / 8 : ℝ) ^ d /
        (Real.sqrt 2 * Real.sinh (Real.log 8))) :=
      mul_le_mul_of_nonneg_left
        (duhamel.trans (div_le_div_of_nonneg_right expBound denPos.le)) (by positivity)
    _ = (2 * Real.sqrt (5 / 4 : ℝ) /
        (Real.sqrt 2 * Real.sinh (Real.log 8))) * (3 / 8 : ℝ) ^ d := by ring
    _ ≤ (1 / 2 : ℝ) * (3 / 8 : ℝ) ^ d := mul_le_mul_of_nonneg_right factor (by positivity)
    _ ≤ _ := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)

theorem long_contraction_from_comparison (d : ℕ) (hd : 16 ≤ d) (half finite : ℝ)
    (halfBound : half ≤ 1 - 3 / 8192)
    (remoteBound : |finite - half| ≤ (1 / 2 : ℝ) ^ (d + 1)) :
    finite ≤ 1 - 1 / 4096 := by
  have small : (1 / 2 : ℝ) ^ (d + 1) ≤ 1 / 8192 := by
    have p : (1 / 2 : ℝ) ^ (d + 1) ≤ (1 / 2 : ℝ) ^ 13 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    norm_num at p
    exact p
  linarith [(le_abs_self (finite - half)).trans (remoteBound.trans small)]

end QuantumPath
