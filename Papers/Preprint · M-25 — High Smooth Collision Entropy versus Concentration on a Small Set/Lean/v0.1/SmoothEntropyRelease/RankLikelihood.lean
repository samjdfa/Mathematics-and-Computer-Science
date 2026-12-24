import SmoothEntropyRelease.BoundedMoment

namespace SmoothEntropyRelease

open Set

noncomputable section

private def expGap (v : ℝ) := Real.exp v-1
private def expSlopeNumerator (v : ℝ) := v*Real.exp v-expGap v
private def expCurvature (v : ℝ) := v*(Real.exp v+1)-2*expGap v
private def bernoulliQuotient (v : ℝ) := v/expGap v
private def quotientSlope (v : ℝ) := -expSlopeNumerator v/(expGap v)^2

private theorem expGap_pos {v : ℝ} (hv : 0 < v) : 0 < expGap v :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr hv)

private theorem expSlope_nonneg (v : ℝ) : 0 ≤ expSlopeNumerator v := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-v)) (Real.exp_pos v).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  dsimp [expSlopeNumerator,expGap]
  linarith

private theorem expCurvature_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ expCurvature v := by
  rcases hv.eq_or_lt with he | hv
  · simp [← he,expCurvature,expGap]
  have hd (z : ℝ) : HasDerivAt expCurvature (expSlopeNumerator z) z := by
    have h := ((hasDerivAt_id z).mul ((Real.hasDerivAt_exp z).add_const 1)).sub
      (((Real.hasDerivAt_exp z).sub_const 1).const_mul 2)
    convert h using 1 <;> simp [expCurvature,expSlopeNumerator,expGap] <;> ring
  obtain ⟨s,_,hs⟩ := exists_deriv_eq_slope expCurvature hv
    (fun z _ => (hd z).continuousAt.continuousWithinAt)
    (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
  rw [(hd s).deriv] at hs
  have h := (eq_div_iff (sub_ne_zero.mpr hv.ne')).mp hs
  have hz : expCurvature 0=0 := by simp [expCurvature,expGap]
  nlinarith [mul_nonneg (expSlope_nonneg s) hv.le]

private theorem quotient_deriv {v : ℝ} (hv : 0 < v) :
    HasDerivAt bernoulliQuotient (quotientSlope v) v := by
  have h := (hasDerivAt_id v).div ((Real.hasDerivAt_exp v).sub_const 1) (expGap_pos hv).ne'
  convert h using 1 <;> simp [bernoulliQuotient,quotientSlope,expSlopeNumerator,expGap] <;> ring

private theorem quotient_second {v : ℝ} (hv : 0 < v) : HasDerivAt quotientSlope
    (Real.exp v*expCurvature v/(expGap v)^3) v := by
  have hB := (Real.hasDerivAt_exp v).sub_const 1
  have hD := ((hasDerivAt_id v).mul (Real.hasDerivAt_exp v)).sub hB
  have h := hD.neg.div (hB.pow 2) (pow_ne_zero 2 (expGap_pos hv).ne')
  convert h using 1
  · rfl
  · dsimp [quotientSlope,expCurvature,expSlopeNumerator,expGap]
    field_simp [(expGap_pos hv).ne',show Real.exp v - 1 ≠ 0 from (expGap_pos hv).ne'] <;> ring

private theorem quotientSlope_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    quotientSlope a ≤ quotientSlope b := by
  rcases hab.eq_or_lt with rfl | h
  · rfl
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope quotientSlope h
    (fun z hz => (quotient_second (ha.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => (quotient_second (ha.trans hz.1)).differentiableAt.differentiableWithinAt)
  have hs' := ha.trans hs.1
  rw [(quotient_second hs').deriv] at he
  have hnn := div_nonneg (mul_nonneg (Real.exp_pos _).le (expCurvature_nonneg hs'.le))
    (pow_nonneg (expGap_pos hs').le 3)
  have hh := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he
  linarith only [hh,mul_nonneg hnn (sub_nonneg.mpr h.le)]


private theorem quotient_tangent {s v : ℝ} (hs : 0 < s) (hv : 0 < v) :
    bernoulliQuotient s + quotientSlope s*(v-s) ≤ bernoulliQuotient v := by
  have slope {a b : ℝ} (ha : 0 < a) (hab : a < b) :
      ∃ r ∈ Ioo a b, quotientSlope r*(b-a) = bernoulliQuotient b-bernoulliQuotient a := by
    obtain ⟨r,hr,he⟩ := exists_deriv_eq_slope bernoulliQuotient hab
      (fun z hz => (quotient_deriv (ha.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => (quotient_deriv (ha.trans hz.1)).differentiableAt.differentiableWithinAt)
    rw [(quotient_deriv (ha.trans hr.1)).deriv] at he
    exact ⟨r,hr,(eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he⟩
  rcases lt_trichotomy s v with h | rfl | h
  · obtain ⟨r,hr,he⟩ := slope hs h
    linarith only [he,mul_le_mul_of_nonneg_right (quotientSlope_mono hs hr.1.le) (sub_nonneg.mpr h.le)]
  · simp
  · obtain ⟨r,hr,he⟩ := slope hv h
    linarith only [he,mul_le_mul_of_nonneg_right (quotientSlope_mono (hv.trans hr.1) hr.2.le)
      (sub_nonneg.mpr h.le)]

/-- A single tilt works at every rank cutoff. Here q is the fraction
of ranks still hidden, and y the observed fraction still hidden. -/
theorem exists_rank_likelihood_tilt {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ q y : ℝ, 0 < q → q+ε ≤ y →
      2*ε^2 ≤ y*Real.log (1+c/q)-Real.log (1+c) := by
  let s := 4*ε
  have hs : 0 < s := by dsimp [s]; positivity
  have hB := expGap_pos hs
  have hK := expCurvature_nonneg hs.le
  have hid : 2*expSlopeNumerator s - s*expGap s = expCurvature s := by
    dsimp [expSlopeNumerator,expCurvature,expGap]; ring
  have hD : 0 < expSlopeNumerator s := by nlinarith only [hK,hid,mul_pos hs hB]
  let c := ε*(expGap s)^2/expSlopeNumerator s
  have hc : 0 < c := div_pos (mul_pos hε (sq_pos_of_pos hB)) hD
  let p := c/expGap s
  have hp : 0 < p := div_pos hc hB
  have hps : p = ε*expGap s/expSlopeNumerator s := by
    dsimp [p,c]; field_simp [hD.ne',hB.ne'] <;> ring
  have hp1 : p ≤ 1 := by
    rw [hps]
    apply (div_le_one hD).mpr
    change 2*expSlopeNumerator s - (4*ε)*expGap s = expCurvature s at hid
    nlinarith only [hid,hK,mul_nonneg hε.le hB.le]
  have hmean : 1-p+p*Real.exp s=1+c := by
    have hpc : p*expGap s=c := div_mul_cancel₀ _ hB.ne'
    dsimp [expGap] at hpc
    linarith
  have hm := bernoulli_centered_moment hp.le hp1 s
  rw [hmean] at hm
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) (by linarith : 0<1+c)) hm
  rw [Real.log_mul (Real.exp_pos _).ne' (by linarith : 1+c ≠ 0),Real.log_exp,Real.log_exp] at hlog
  have hslope : c*quotientSlope s = -ε := by
    dsimp [quotientSlope,c]; field_simp [hB.ne',hD.ne'] <;> ring
  refine ⟨c,hc,?_⟩
  intro q y hq hy
  let v := Real.log (1+c/q)
  have hv : 0 < v := Real.log_pos (by have := div_pos hc hq; linarith)
  have hgap : expGap v = c/q := by
    dsimp [expGap,v]; rw [Real.exp_log (by positivity)]; ring
  have hqv : c*bernoulliQuotient v=q*v := by
    rw [bernoulliQuotient,hgap]; field_simp [hc.ne',hq.ne'] <;> ring
  have hps' : c*bernoulliQuotient s=p*s := by dsimp [bernoulliQuotient,p]; ring
  have htan := mul_le_mul_of_nonneg_left (quotient_tangent hs hv) hc.le
  rw [mul_add,← mul_assoc,hslope,hps',hqv] at htan
  have hlow : 2*ε^2 ≤ (p+ε)*s-Real.log (1+c) := by
    dsimp [s] at hlog ⊢
    linarith
  change _ ≤ y*v-Real.log (1+c)
  nlinarith only [htan,hlow,mul_le_mul_of_nonneg_right hy hv.le]

end
end SmoothEntropyRelease
