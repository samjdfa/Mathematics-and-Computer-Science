import SmoothEntropyRelease.DistinguishedOrders
import SmoothEntropyRelease.FiberQueryBudget

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

def rootGridTest (x : ℝ) (a b w j : ℕ) : Bool :=
  decide (x^a < ((j : ℝ)/(2 : ℝ)^w)^b)

def rationalPowerFloor (x : ℝ) (a b w : ℕ) : ℝ :=
  let bracket := firstTrueSearch (rootGridTest x a b w) (w+1) 0 (2^w+1)
  (bracket.1 : ℝ)/(2 : ℝ)^w

/-- An exact dyadic lower approximation to a fixed rational power.
The false sentinel is valid at zero, and the true sentinel is valid
even when the true power is one. -/
theorem rationalPowerFloor_error {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    {a b w : ℕ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ rationalPowerFloor x a b w ∧
      rationalPowerFloor x a b w ≤ x^((a : ℝ)/b) ∧
      x^((a : ℝ)/b) < rationalPowerFloor x a b w + (1 : ℝ)/2^w := by
  let u (j : ℕ) := (j : ℝ)/(2 : ℝ)^w
  have hLo : rootGridTest x a b w 0 = false := by
    have hx0 : 0 ≤ x^a := by positivity
    simp [rootGridTest,zero_pow hb.ne',not_lt.mpr hx0]
  have hHi : rootGridTest x a b w (2^w+1) = true := by
    have hu : 1 < u (2^w+1) := by
      unfold u
      apply (one_lt_div₀ (by positivity)).mpr
      push_cast
      linarith
    have hP : 1 < (u (2^w+1))^b := one_lt_pow₀ hu hb.ne'
    have hxP : x^a ≤ 1 := pow_le_one₀ hx hx1 _
    exact decide_eq_true (hxP.trans_lt hP)
  have hwidth : 2^w+1-0 ≤ 2^(w+1) := by
    rw [pow_succ,Nat.sub_zero]
    have h : 0 < (2 : ℕ)^w := by positivity
    omega
  let p := firstTrueSearch (rootGridTest x a b w) (w+1) 0 (2^w+1)
  obtain ⟨_,_,hs,hf,ht⟩ := firstTrueSearch_spec (rootGridTest x a b w) (w+1) 0 (2^w+1)
    hLo hHi (by positivity) hwidth
  change p.2 = p.1+1 at hs
  have hf' : (u p.1)^b ≤ x^a := le_of_not_gt (of_decide_eq_false hf)
  have ht' : x^a < (u p.2)^b := of_decide_eq_true ht
  let y := x^((a : ℝ)/b)
  have he : y^b = x^a := by
    unfold y
    rw [← Real.rpow_natCast,← Real.rpow_mul hx,div_mul_cancel₀ _ (by exact_mod_cast hb.ne'),Real.rpow_natCast]
  rw [← he] at hf' ht'
  have hy : 0 ≤ y := Real.rpow_nonneg hx _
  have hlow : u p.1 ≤ y := by
    by_contra! hh
    exact (not_lt_of_ge hf') (pow_lt_pow_left₀ hh hy hb.ne')
  have hhigh : y < u p.2 := by
    by_contra! hh
    exact (not_lt_of_ge (pow_le_pow_left₀ (by unfold u; positivity) hh b)) ht'
  change 0 ≤ u p.1 ∧ u p.1 ≤ y ∧ y < u p.1+1/(2 : ℝ)^w
  refine ⟨by unfold u; positivity,hlow,?_⟩
  rwa [hs,show u (p.1+1) = u p.1+1/(2 : ℝ)^w by
    unfold u; push_cast; rw [add_div]] at hhigh

def atomPowerEstimate (D : ℕ) (z : ℝ) (a b w : ℕ) : ℝ :=
  rationalPowerFloor z a b w +
    ((D : ℝ)-1)*rationalPowerFloor ((1-z)/((D : ℝ)-1)) a b w

theorem atomPowerEstimate_error {D a b w : ℕ} (hD : 2 ≤ D) (ha : 0 < a) (hb : 0 < b)
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    let α := (a : ℝ)/b
    let S := z^α + ((D : ℝ)-1)^(1-α)*(1-z)^α
    0 ≤ atomPowerEstimate D z a b w ∧ atomPowerEstimate D z a b w ≤ S ∧
      S-atomPowerEstimate D z a b w < (D : ℝ)/2^w := by
  intro α S
  let L := (D : ℝ)-1
  let x := (1-z)/L
  have hD' : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hL : 0 < L := by unfold L; linarith
  have hx₀ : 0 ≤ x := div_nonneg (sub_nonneg.mpr hz1) hL.le
  have hx₁ : x ≤ 1 := (div_le_one hL).mpr (by dsimp [L]; linarith)
  obtain ⟨ha₀,ha₁,ha₂⟩ := rationalPowerFloor_error (w := w) hz hz1 ha hb
  obtain ⟨hb₀,hb₁,hb₂⟩ := rationalPowerFloor_error (w := w) hx₀ hx₁ ha hb
  have hS : S = z^α + L*x^α := by
    dsimp [S,x]
    rw [Real.rpow_sub hL,Real.rpow_one,Real.div_rpow (by linarith) hL.le]
    ring
  rw [hS]
  change 0 ≤ rationalPowerFloor z a b w+L*rationalPowerFloor x a b w ∧ _ ∧ _
  refine ⟨by positivity, add_le_add ha₁ (mul_le_mul_of_nonneg_left hb₁ hL.le),?_⟩
  have hh := mul_lt_mul_of_pos_left hb₂ hL
  have hDdiv : (D : ℝ)/2^w = 1/2^w+L*(1/(2 : ℝ)^w) := by
    unfold L
    field_simp
    ring
  rw [hDdiv]
  linarith only [ha₂,hh]

/-- A dyadic relative approximation to the power sum yields a
uniform entropy approximation. This is the conditioning estimate
needed before implementing the rational-family threshold search. -/
theorem renyi_power_relative_log_error {S z α θ : ℝ} (hS : 0 < S) (hα : 1 < α)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2) (hzL : (1-θ)*S ≤ z) (hzU : z ≤ S) :
    0 < z ∧
      |(-Real.log z / Real.log 2)/(α-1) - (-Real.log S / Real.log 2)/(α-1)| ≤
        2*θ/((α-1)*Real.log 2) := by
  have hz : 0 < z := mul_pos (by linarith) hS |>.trans_le hzL
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < α-1 := by linarith
  have hratio : 1 ≤ S/z := (le_div_iff₀ hz).mpr (by simpa using hzU)
  have hr : S/z ≤ (1-θ)⁻¹ := by
    apply (div_le_iff₀ hz).mpr
    have h := mul_le_mul_of_nonneg_right hzL (show 0 ≤ (1-θ)⁻¹ by positivity)
    have he : (1-θ)*S*(1-θ)⁻¹ = S := by field_simp [show 1-θ ≠ 0 by linarith]; ring
    rw [he] at h
    simpa [mul_comm] using h
  have hlogratio : Real.log (S/z) ≤ 2*θ := by
    have h := Real.log_le_sub_one_of_pos (div_pos hS hz)
    have hh : (1-θ)⁻¹-1 ≤ 2*θ := by
      have hnum : θ ≤ 2*θ*(1-θ) := by nlinarith only [mul_nonneg hθ (show 0 ≤ 1-2*θ by linarith)]
      have he : (1-θ)⁻¹-1 = θ/(1-θ) := by field_simp [show 1-θ ≠ 0 by linarith]; ring
      rw [he]
      exact (div_le_iff₀ (by linarith)).mpr hnum
    linarith only [h,hr,hh]
  have he : (-Real.log z / Real.log 2)/(α-1) - (-Real.log S / Real.log 2)/(α-1) =
      Real.log (S/z)/((α-1)*Real.log 2) := by
    rw [Real.log_div hS.ne' hz.ne']
    field_simp [hlog.ne',hA.ne'] <;> ring
  rw [he,abs_of_nonneg (div_nonneg (Real.log_nonneg hratio) (mul_nonneg hA.le hlog.le))]
  exact ⟨hz,div_le_div_of_nonneg_right hlogratio (by positivity)⟩

end
end SmoothEntropyRelease
