import SmoothEntropyRelease.EntropyComparison
import SmoothEntropyRelease.PositiveOrders

namespace SmoothEntropyRelease

open Finset Set
open scoped BigOperators

noncomputable section

/-- The two-point exponential moment after centering. Its logarithm
has second derivative p_s(1-p_s), where p_s is the tilted mass. -/
theorem bernoulli_centered_moment {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (t : ℝ) :
    Real.exp (-p * t) * (1 - p + p * Real.exp t) ≤ Real.exp (t ^ 2 / 8) := by
  let D (s : ℝ) := 1 - p + p * Real.exp s
  let q (s : ℝ) := p * Real.exp s / D s
  let g (s : ℝ) := q s - p - s / 4
  let f (s : ℝ) := Real.log (D s) - p * s - s ^ 2 / 8
  have Dpos (s : ℝ) : 0 < D s := by
    dsimp [D]
    rcases hp.eq_or_lt with he | h
    · rw [← he]; norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp') (mul_pos h (Real.exp_pos s))
  have dq (s : ℝ) : HasDerivAt D (p * Real.exp s) s := by
    simpa [D] using (Real.hasDerivAt_exp s).const_mul p |>.const_add (1 - p)
  have qderiv (s : ℝ) : HasDerivAt q (q s * (1 - q s)) s := by
    have h := ((Real.hasDerivAt_exp s).const_mul p).div (dq s) (Dpos s).ne'
    convert h using 1
    dsimp [q]
    field_simp [(Dpos s).ne']
    ring
  have gderiv (s : ℝ) : HasDerivAt g (q s * (1 - q s) - 1 / 4) s := by
    have h := ((qderiv s).sub_const p).sub ((hasDerivAt_id s).div_const 4)
    simpa [g] using h
  have fderiv (s : ℝ) : HasDerivAt f (g s) s := by
    have hl := (Real.hasDerivAt_log (Dpos s).ne').comp s (dq s)
    have hs := (hasDerivAt_id s).const_mul p
    have hs₂ := ((hasDerivAt_id s).pow 2).div_const 8
    convert (hl.sub hs).sub hs₂ using 1
    simp [g, q, div_eq_mul_inv]
    ring
  have gdown {a b : ℝ} (hab : a < b) : g b ≤ g a := by
    obtain ⟨s, _, hs⟩ := exists_deriv_eq_slope g hab
      (fun x _ => (gderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (gderiv x).differentiableAt.differentiableWithinAt)
    rw [(gderiv s).deriv] at hs
    have hsign : q s * (1 - q s) - 1 / 4 ≤ 0 := by nlinarith [sq_nonneg (q s - 1 / 2)]
    have h := (eq_div_iff (sub_ne_zero.mpr hab.ne')).1 hs
    have h' := mul_nonpos_of_nonpos_of_nonneg hsign (sub_nonneg.mpr hab.le)
    linarith
  have hq0 : q 0 = p := by simp [q, D]
  have hg0 : g 0 = 0 := by simp [g, hq0]
  have hf0 : f 0 = 0 := by simp [f, D]
  have hup : f t ≤ 0 := by
    rcases lt_trichotomy t 0 with h | rfl | h
    · obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope f h
        (fun x _ => (fderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (fderiv x).differentiableAt.differentiableWithinAt)
      rw [(fderiv s).deriv] at he
      have hgs : 0 ≤ g s := by simpa [hg0] using gdown hs.2
      have he' := (eq_div_iff (sub_ne_zero.mpr h.ne')).1 he
      have hnon := mul_nonneg hgs (sub_nonneg.mpr h.le)
      rw [hf0] at he'
      linarith
    · exact hf0.le
    · obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope f h
        (fun x _ => (fderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (fderiv x).differentiableAt.differentiableWithinAt)
      rw [(fderiv s).deriv] at he
      have hgs : g s ≤ 0 := by simpa [hg0] using gdown hs.1
      have he' := (eq_div_iff (sub_ne_zero.mpr h.ne')).1 he
      have hnon := mul_nonpos_of_nonpos_of_nonneg hgs (sub_nonneg.mpr h.le)
      rw [hf0] at he'
      linarith
  have hlog : -p * t + Real.log (D t) ≤ t ^ 2 / 8 := by dsimp [f] at hup; linarith
  rw [← Real.exp_log (Dpos t), ← Real.exp_add]
  exact Real.exp_le_exp.mpr hlog

private theorem exp_interval_chord {x B t : ℝ} (hB : 0 < B) (hx : 0 ≤ x) (hx' : x ≤ B) :
    Real.exp (t * x) ≤ (1 - x / B) + (x / B) * Real.exp (t * B) := by
  let q := x / B
  have hq : 0 ≤ q := div_nonneg hx hB.le
  have hq' : q ≤ 1 := (div_le_iff₀ hB).2 (by simpa using hx')
  have hrel : q * B = x := div_mul_cancel₀ _ hB.ne'
  have tangent (a b : ℝ) : Real.exp a * (1 + (b - a)) ≤ Real.exp b := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - a)) (Real.exp_pos a).le
    rw [← Real.exp_add, show a + (b - a) = b by ring] at h
    simpa [add_comm] using h
  have h0 := mul_le_mul_of_nonneg_left (tangent (t * x) 0) (sub_nonneg.mpr hq')
  have h1 := mul_le_mul_of_nonneg_left (tangent (t * x) (t * B)) hq
  have he :
      (1 - q) * (Real.exp (t * x) * (1 + (0 - t * x))) +
        q * (Real.exp (t * x) * (1 + (t * B - t * x))) = Real.exp (t * x) := by
    calc
      _ = Real.exp (t * x) * (1 + t * (q * B - x)) := by ring
      _ = _ := by rw [hrel, sub_self, mul_zero, add_zero, mul_one]
  rw [Real.exp_zero] at h0
  have h := add_le_add h0 h1
  rw [he, mul_one] at h
  exact h

/-- Hoeffding's lemma for any finite probability law and a bounded
observable, including negative moment parameters and zero masses. -/
theorem bounded_centered_moment {X : Type*} [Fintype X] (p I : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    {B : ℝ} (hB : 0 ≤ B) (hI : ∀ x, 0 ≤ I x ∧ I x ≤ B) (t : ℝ) :
    (∑ x, p x * Real.exp (t * (I x - ∑ y, p y * I y))) ≤ Real.exp (t ^ 2 * B ^ 2 / 8) := by
  rcases hB.eq_or_lt with he | hB
  · have hall (x : X) : I x = 0 := le_antisymm ((hI x).2.trans (le_of_eq he.symm)) (hI x).1
    simp [hall, ← he, hs]
  let m := ∑ x, p x * I x
  let q := m / B
  have hm : 0 ≤ m := sum_nonneg fun x _ => mul_nonneg (hp x) (hI x).1
  have hm' : m ≤ B := by
    calc
      _ ≤ ∑ x, p x * B := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hI x).2 (hp x)
      _ = _ := by rw [← sum_mul, hs, one_mul]
  have hq : 0 ≤ q := div_nonneg hm hB.le
  have hq' : q ≤ 1 := (div_le_iff₀ hB).2 (by simpa using hm')
  have hchord (x : X) := mul_le_mul_of_nonneg_left
    (exp_interval_chord hB (hI x).1 (hI x).2 (t := t)) (hp x)
  have hsum := sum_le_sum (s := (univ : Finset X)) (fun x _ => hchord x)
  have final : (∑ x, p x * Real.exp (t * I x)) ≤ 1 - q + q * Real.exp (t * B) := by
    have hcoord (x : X) :
        p x * (1 - I x / B + I x / B * Real.exp (t * B)) =
          p x - (p x * I x) / B + (p x * I x) / B * Real.exp (t * B) := by ring
    simp_rw [hcoord] at hsum
    simpa only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_div, hs, m, q] using hsum
  have hqm : q * B = m := div_mul_cancel₀ _ hB.ne'
  have hfactor : (∑ x, p x * Real.exp (t * (I x - m))) =
      Real.exp (-t * m) * (∑ x, p x * Real.exp (t * I x)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [show t * (I x - m) = -t * m + t * I x by ring, Real.exp_add]
    ring
  change (∑ x, p x * Real.exp (t * (I x - m))) ≤ _
  rw [hfactor]
  apply (mul_le_mul_of_nonneg_left final (Real.exp_pos _).le).trans
  rw [show -t * m = -q * (t * B) by rw [← hqm]; ring, show t ^ 2 * B ^ 2 / 8 = (t * B) ^ 2 / 8 by ring]
  exact bernoulli_centered_moment hq hq' (t * B)

theorem renyi_shannon_bounded_information {X : Type*} [Fintype X] {p : X → ℝ}
    (hp : ∀ x, 0 < p x) (hs : ∑ x, p x = 1) {B v : ℝ} (hB : 0 ≤ B) (hv : v ≠ 0)
    (hI : ∀ x, 0 ≤ information p x ∧ information p x ≤ B) :
    |renyiEntropy (1 + v) p - shannonEntropy p| ≤ Real.log 2 / 8 * |v| * B ^ 2 := by
  apply renyi_near_shannon hp hs hv
  have h := bounded_centered_moment p (information p) (fun x => (hp x).le) hs hB hI (-v * Real.log 2)
  change centeredInformationMoment p v ≤ _ at h
  convert h using 2
  ring

end
end SmoothEntropyRelease
