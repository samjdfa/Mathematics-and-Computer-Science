import QuantumPath.ContractionArithmetic

namespace QuantumPath

/-- The factorial inequality used to majorize the Taylor tail. -/
theorem factorial_three_shift (n : ℕ) :
    6 * n.factorial ≤ (n + 3).factorial := by
  rw [show n + 3 = (n + 2) + 1 by omega, Nat.factorial_succ,
    show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  have first : 1 ≤ n + 1 := by omega
  have second : 2 ≤ n + 1 + 1 := by omega
  have third : 3 ≤ n + 1 + 1 + 1 := by omega
  calc
    _ = 3 * (2 * (1 * n.factorial)) := by ring
    _ ≤ _ := Nat.mul_le_mul third
      (Nat.mul_le_mul second (Nat.mul_le_mul first le_rfl))

theorem taylor_term_bound (ν : ℝ) (hν : 0 ≤ ν) (n : ℕ) :
    (2 * ν) ^ (n + 4) * Real.sqrt (n + 4 : ℕ) / ((n + 4).factorial : ℝ) ≤
      ((2 * ν) ^ 4 / 6) * ((2 * ν) ^ n / (n.factorial : ℝ)) := by
  let m := n + 4
  have sqrt_le : Real.sqrt (m : ℝ) ≤ m := by
    have ge : (1 : ℝ) ≤ m := by exact_mod_cast (by dsimp [m]; omega : 1 ≤ n + 4)
    have nonneg : (0 : ℝ) ≤ m := by positivity
    have hs := Real.sq_sqrt nonneg
    by_contra! h
    have mul := mul_pos (sub_pos.mpr h)
      (show 0 < Real.sqrt (m : ℝ) + m by linarith [Real.sqrt_nonneg (m : ℝ)])
    nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) by positivity) (show 0 ≤ (m : ℝ) - 1 by linarith)]
  have fact : (6 : ℝ) * n.factorial ≤ (n + 3).factorial := by
    exact_mod_cast factorial_three_shift n
  have fpos (k : ℕ) : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  calc
    _ ≤ (2 * ν) ^ (n + 4) * (m : ℝ) / ((n + 4).factorial : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sqrt_le (by positivity)) (fpos _).le
    _ = (2 * ν) ^ (n + 4) / ((n + 3).factorial : ℝ) := by
      have eq : ((n + 4).factorial : ℝ) = (m : ℝ) * ((n + 3).factorial : ℝ) := by
        change ((Nat.succ (n + 3)).factorial : ℝ) = _
        rw [Nat.factorial_succ, Nat.cast_mul]
        rfl
      rw [eq]
      field_simp [ne_of_gt (show (0 : ℝ) < m by dsimp [m]; positivity),
        ne_of_gt (fpos (n + 3))] <;> ring
    _ ≤ (2 * ν) ^ (n + 4) / (6 * (n.factorial : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) fact
    _ = _ := by
      rw [pow_add]
      ring

private theorem real_exp_series (a : ℝ) :
    (∑' n : ℕ, a ^ n / (n.factorial : ℝ)) = Real.exp a := by
  first | exact (Real.exp_eq_tsum_div a).symm | exact (Real.exp_eq_tsum a).symm | exact?

private theorem real_exp_summable (a : ℝ) :
    Summable (fun n : ℕ => a ^ n / (n.factorial : ℝ)) := by
  first | exact Real.summable_pow_div_factorial a | exact (Real.hasSum_pow_div_factorial a).summable | exact?

theorem Taylor_tail_exp_majorant (ν : ℝ) (hν : 0 ≤ ν) :
    (∑' n : ℕ, (2 * ν) ^ (n + 4) * Real.sqrt (n + 4 : ℕ) / ((n + 4).factorial : ℝ)) ≤
      ((2 * ν) ^ 4 / 6) * Real.exp (2 * ν) := by
  let f := fun n : ℕ => (2 * ν) ^ (n + 4) * Real.sqrt (n + 4 : ℕ) / ((n + 4).factorial : ℝ)
  let g := fun n : ℕ => ((2 * ν) ^ 4 / 6) * ((2 * ν) ^ n / (n.factorial : ℝ))
  have gs : Summable g := (real_exp_summable (2 * ν)).mul_left _
  have fs : Summable f := Summable.of_nonneg_of_le (fun _ => by dsimp [f]; positivity)
    (taylor_term_bound ν hν) gs
  have bound := tsum_le_tsum (taylor_term_bound ν hν) fs gs
  change (∑' n, f n) ≤ (∑' n, g n) at bound
  simpa only [g, tsum_mul_left, real_exp_series] using bound

theorem exp_le_geometric {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x < 1) :
    Real.exp x ≤ 1 / (1 - x) := by
  have geom : Summable (fun n : ℕ => x ^ n) := summable_geometric_of_lt_one h₀ h₁
  have bound (n : ℕ) : x ^ n / (n.factorial : ℝ) ≤ x ^ n := by
    apply (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos n)).mpr
    have size : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    simpa using mul_le_mul_of_nonneg_left size (pow_nonneg h₀ n)
  have h := tsum_le_tsum bound (real_exp_summable x) geom
  rw [real_exp_series, tsum_geometric_of_lt_one h₀ h₁] at h
  simpa [one_div] using h

/-- The paper's 3ν⁴ remainder at the actual short wait ν=1/64. -/
theorem short_Taylor_tail :
    (∑' n : ℕ, (2 * (1 / 64 : ℝ)) ^ (n + 4) * Real.sqrt (n + 4 : ℕ) /
      ((n + 4).factorial : ℝ)) ≤ 3 * (1 / 64 : ℝ) ^ 4 := by
  have tail := Taylor_tail_exp_majorant (1 / 64 : ℝ) (by norm_num)
  have expBound := exp_le_geometric (x := (1 / 32 : ℝ)) (by norm_num) (by norm_num)
  norm_num at expBound tail ⊢
  linarith

end QuantumPath
