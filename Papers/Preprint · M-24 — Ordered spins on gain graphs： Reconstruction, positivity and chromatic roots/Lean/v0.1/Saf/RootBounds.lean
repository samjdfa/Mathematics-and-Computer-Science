import Saf.TrialWindows

open scoped BigOperators

namespace Saf.RootBounds

def evaluations (a : ℕ → ℝ) (d : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (d+1), (a j : ℂ)*z^j

/-- The coefficient-ratio condition makes the coefficients after
rescaling to the radius eta/d weakly decreasing. -/
theorem scaled_decreasing (c : ℕ → ℝ) (d : ℕ) (η : ℝ)
    (hd : 0 < d) (hη : 0 < η) (hc : ∀ j ≤ d, 0 ≤ c j)
    (h : ∀ j < d, η*((j:ℝ)+1)*c (j+1) ≤ ((d:ℝ)-j)*c j) :
    ∀ j < d, c (j+1)*(η/(d:ℝ))^(j+1) ≤ c j*(η/(d:ℝ))^j := by
  intro j hj
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hc₀ := hc j hj.le
  have hc₁ := hc (j+1) (by omega)
  have hleft : η*c (j+1) ≤ η*((j:ℝ)+1)*c (j+1) := by
    have hj0 : 0 ≤ (j:ℝ) := by positivity
    nlinarith [mul_nonneg (mul_nonneg hη.le hj0) hc₁]
  have hright : ((d:ℝ)-j)*c j ≤ (d:ℝ)*c j := by
    exact mul_le_mul_of_nonneg_right (by positivity : (d:ℝ)-j ≤ (d:ℝ)) hc₀
  have hratio : c (j+1)*(η/(d:ℝ)) ≤ c j := by
    rw [← mul_div_assoc,div_le_iff₀ hdR,mul_comm (c (j+1)) η]
    exact (hleft.trans ((h j hj).trans hright)).trans_eq (mul_comm _ _)
  rw [pow_succ, mul_left_comm (c (j+1)),mul_comm ((η/(d:ℝ))^j)]
  exact mul_le_mul_of_nonneg_right hratio (by positivity)

private theorem factor_eval (a : ℕ → ℝ) (d : ℕ) (z : ℂ) :
    (1-z)*evaluations a d z =
      (a 0 : ℂ) - (∑ j ∈ Finset.range d, ((a j-a (j+1):ℝ):ℂ)*z^(j+1)) -
        (a d : ℂ)*z^(d+1) := by
  induction d with
  | zero => simp [evaluations]; ring
  | succ d ih =>
    unfold evaluations at ih ⊢
    rw [Finset.sum_range_succ,Finset.sum_range_succ,mul_add,ih]
    push_cast
    rw [show d+1+1 = d+2 by omega,show z^(d+2) = z^(d+1)*z by rw [pow_succ]]
    ring

private theorem differences_sum (a : ℕ → ℝ) (d : ℕ) :
    (∑ j ∈ Finset.range d, (a j-a (j+1))) + a d = a 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    linarith

private theorem norm_complex_real_nonneg (x : ℝ) (hx : 0 ≤ x) : ‖(x:ℂ)‖ = x := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]

/-- Elementary Eneström--Kakeya bound for decreasing nonnegative
coefficients. The telescoping differences put the entire nonconstant
part strictly below the positive constant coefficient. -/
theorem monotone_coefficients_disk (a : ℕ → ℝ) (d : ℕ)
    (h₀ : 0 < a 0) (ha : ∀ j ≤ d, 0 ≤ a j)
    (hd : ∀ j < d, a (j+1) ≤ a j) (z : ℂ) (hz : ‖z‖ < 1) :
    evaluations a d z ≠ 0 := by
  intro H
  let b := (∑ j ∈ Finset.range d, ((a j-a (j+1):ℝ):ℂ)*z^(j+1)) + (a d:ℂ)*z^(d+1)
  have hb : b = (a 0 : ℂ) := by
    have h := factor_eval a d z
    rw [H,mul_zero] at h
    dsimp [b]
    linear_combination -h
  have hpow (j : ℕ) : ‖z‖^(j+1) ≤ ‖z‖ := by
    rw [pow_succ]
    apply (mul_le_mul_of_nonneg_right
      (pow_le_one₀ (norm_nonneg z) hz.le) (norm_nonneg z)).trans_eq
    rw [one_mul]
  have hterm (j : ℕ) (hj : j < d) :
      ‖((a j-a (j+1):ℝ):ℂ)*z^(j+1)‖ ≤ (a j-a (j+1))*‖z‖ := by
    rw [norm_mul,norm_pow,norm_complex_real_nonneg _ (sub_nonneg.mpr (hd j hj))]
    exact mul_le_mul_of_nonneg_left (hpow j) (sub_nonneg.mpr (hd j hj))
  have hlast : ‖(a d:ℂ)*z^(d+1)‖ ≤ a d * ‖z‖ := by
    rw [norm_mul,norm_pow,norm_complex_real_nonneg _ (ha d le_rfl)]
    exact mul_le_mul_of_nonneg_left (hpow d) (ha d le_rfl)
  have hbound : ‖b‖ ≤ a 0 * ‖z‖ := by
    calc
      _ ≤ ‖∑ j ∈ Finset.range d, ((a j-a (j+1):ℝ):ℂ)*z^(j+1)‖ +
          ‖(a d:ℂ)*z^(d+1)‖ := norm_add_le _ _
      _ ≤ (∑ j ∈ Finset.range d, ((a j-a (j+1))*‖z‖)) + a d*‖z‖ :=
        add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum
          (fun j hj => hterm j (Finset.mem_range.mp hj)))) hlast
      _ = _ := by rw [← Finset.sum_mul,← add_mul,differences_sum]
  rw [hb,norm_complex_real_nonneg _ h₀.le] at hbound
  exact (not_lt_of_ge hbound) (by simpa using mul_lt_mul_of_pos_left hz h₀)

/-- The disk bound for the unscaled normalized polynomial from the
manuscript's coefficient-ratio inequality. -/
theorem ratio_excludes_disk (c : ℕ → ℝ) (d : ℕ) (η : ℝ)
    (hd : 0 < d) (hη : 0 < η) (h₀ : 0 < c 0) (hc : ∀ j ≤ d, 0 ≤ c j)
    (h : ∀ j < d, η*((j:ℝ)+1)*c (j+1) ≤ ((d:ℝ)-j)*c j)
    (z : ℂ) (hz : ‖z‖ < η/(d:ℝ)) : evaluations c d z ≠ 0 := by
  let R := η/(d:ℝ)
  have hR : 0 < R := div_pos hη (by exact_mod_cast hd)
  let a j := c j * R^j
  let w := z/(R:ℂ)
  have hw : ‖w‖ < 1 := by
    dsimp [w]
    rw [norm_div,norm_complex_real_nonneg _ hR.le]
    exact (div_lt_iff₀ hR).mpr (by simpa using hz)
  have heval : evaluations a d w = evaluations c d z := by
    unfold evaluations
    apply Finset.sum_congr rfl
    intro i _
    have hh : (R:ℂ) * w = z := by
      dsimp [w]
      rw [mul_comm,div_mul_cancel₀]
      exact_mod_cast hR.ne'
    simp only [a,Complex.ofReal_mul,Complex.ofReal_pow,mul_assoc,← mul_pow,hh]
  rw [← heval]
  refine monotone_coefficients_disk a d ?_ (fun i hi => mul_nonneg (hc i hi) (pow_nonneg hR.le _))
    (scaled_decreasing c d η hd hη hc h) w hw
  simpa [a] using h₀

/-- An alternating sum of weakly decreasing, nonnegative magnitudes
is nonnegative, including finite lists ending in zero. -/
def alternating : List ℝ → ℝ
  | [] => 0
  | [x] => x
  | x :: y :: rest => x-y+alternating rest

theorem alternating_nonneg (l : List ℝ) (h : l.Pairwise (· ≥ ·))
    (hn : ∀ x ∈ l, 0 ≤ x) : 0 ≤ alternating l := by
  induction l with
  | nil => exact le_rfl
  | cons x xs ih =>
    cases xs with
    | nil => exact hn x (by simp)
    | cons y ys =>
      obtain ⟨hx,hxs⟩ := List.pairwise_cons.mp h
      have hxy := hx y (by simp)
      have htail := ih hxs (fun z hz => hn z (List.mem_cons_of_mem _ hz))
      have hyp : 0 ≤ alternating ys := by
        cases ys with
        | nil => exact le_rfl
        | cons z zs =>
          have hyz := (List.pairwise_cons.mp hxs).1 z (by simp)
          have hz := hn z (by simp)
          have hpair : 0 ≤ y-z := sub_nonneg.mpr hyz
          -- The two-step form below descends by dropping the first pair.
          exact alternating_nonneg (z::zs) (List.pairwise_cons.mp hxs).2
            (fun x hx => hn x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
      exact add_nonneg (sub_nonneg.mpr hxy) hyp
termination_by l.length

end Saf.RootBounds
