import SmoothEntropyRelease.FamilyCutoff
import SmoothEntropyRelease.RationalPowerApproximation

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

/-- A rational circuit for the dyadic lower root. Inputs and every
midpoint comparison use rational arithmetic; the returned denominator
is a power of two. -/
def rationalRootLower (x : ℚ) (a b w : ℕ) : ℚ :=
  let r := firstTrueSearch (fun j => decide (x^a < ((j:ℚ)/(2:ℚ)^w)^b)) (w+1) 0 (2^w+1)
  (r.1:ℚ)/(2:ℚ)^w

theorem rationalRootLower_cast (x : ℚ) (a b w : ℕ) :
    (rationalRootLower x a b w:ℝ) = rationalPowerFloor (x:ℝ) a b w := by
  have hf : (fun j : ℕ => decide (x^a < ((j:ℚ)/(2:ℚ)^w)^b)) = rootGridTest (x:ℝ) a b w := by
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [rootGridTest,decide_eq_true_eq]
    exact_mod_cast Iff.rfl
  unfold rationalRootLower rationalPowerFloor
  rw [hf]
  push_cast
  rfl

def fixedOrderTrial (m S t a b : ℕ) (ρ : ℚ) (h : ℕ) : Bool :=
  let D := 2^m
  let z := max (1/(D:ℚ)) ((h:ℚ)/S-ρ)
  let w := m+(a-b)*t+b+1
  let v := rationalRootLower z a b w +
    ((D:ℚ)-1)*rationalRootLower ((1-z)/((D:ℚ)-1)) a b w
  decide (v^b * (2:ℚ)^((a-b)*t) ≤ 1)

private theorem power_lipschitz_one {x y : ℝ} (hx : 0≤x) (hxy : x≤y) (hy : y≤1) (b : ℕ) :
    y^b-x^b ≤ (b:ℝ)*(y-x) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h₁ := mul_le_mul_of_nonneg_right ih (hx.trans hxy)
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_one₀ hx (hxy.trans hy) b) (sub_nonneg.mpr hxy)
    have h₃ := mul_le_mul_of_nonneg_left hy
      (mul_nonneg (Nat.cast_nonneg b) (sub_nonneg.mpr hxy))
    rw [pow_succ,pow_succ,Nat.cast_succ]
    nlinarith only [h₁,h₂,h₃]

private theorem nat_le_two_pow (b : ℕ) : b≤2^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h : 0<(2:ℕ)^b := by positivity
    rw [pow_succ]
    omega

/-- Testing the b-th power removes the logarithm from the actual
decision. At the chosen precision its error, after multiplication by
the threshold denominator, is strictly less than one. -/
theorem fixedOrder_power_comparison {m S t a b h : ℕ} {ρ : ℚ}
    (hD : 2≤2^m) (hb : 0<b) (hab : b<a)
    (z : ℚ) (hz : z=max (1/((2^m:ℕ):ℚ)) ((h:ℚ)/S-ρ)) (hz₀ : 0≤z) (hz₁ : z≤1) :
    let D := (2^m:ℕ)
    let α := (a:ℝ)/b
    let F := (z:ℝ)^α+((D:ℝ)-1)^(1-α)*(1-(z:ℝ))^α
    F≤1 →
      (F^b * (2:ℝ)^((a-b)*t) ≤ 1 → fixedOrderTrial m S t a b ρ h=true) ∧
      (2 ≤ F^b * (2:ℝ)^((a-b)*t) → fixedOrderTrial m S t a b ρ h=false) := by
  intro D α F hF
  let w := m+(a-b)*t+b+1
  let v := atomPowerEstimate D (z:ℝ) a b w
  let T := (2:ℝ)^((a-b)*t)
  have hT : 0<T := by unfold T; positivity
  obtain ⟨hv₀,hv₁,he⟩ := atomPowerEstimate_error (w := w) hD (hb.trans hab) hb
    (show (0:ℝ)≤(z:ℝ) by exact_mod_cast hz₀) (show (z:ℝ)≤1 by exact_mod_cast hz₁)
  change 0≤v at hv₀
  change v≤F at hv₁
  change F-v<(D:ℝ)/(2:ℝ)^w at he
  have hcast : fixedOrderTrial m S t a b ρ h=true ↔ v^b*T ≤ 1 := by
    unfold fixedOrderTrial
    rw [← hz,decide_eq_true_eq]
    have hroot : ((rationalRootLower z a b w +
        ((D:ℚ)-1)*rationalRootLower ((1-z)/((D:ℚ)-1)) a b w : ℚ):ℝ)=v := by
      push_cast
      simp [v,atomPowerEstimate,rationalRootLower_cast]
    rw [←hroot]
    dsimp only [T]
    exact_mod_cast Iff.rfl
  have hprecision : (b:ℝ)*((D:ℝ)/(2:ℝ)^w)*T ≤ 1 := by
    have hpow : (2:ℝ)^w=(D:ℝ)*T*(2:ℝ)^b*2 := by
      simp [w,D,T,pow_add]
    rw [hpow]
    have hDpos : 0<(D:ℝ) := by dsimp [D]; positivity
    field_simp [hDpos.ne',hT.ne']
    have h := nat_le_two_pow b
    have hr : (b:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast h
    first | positivity | nlinarith [mul_le_mul_of_nonneg_right hr (mul_nonneg hDpos.le hT.le)]
  constructor
  · intro hh
    exact hcast.mpr ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv₀ hv₁ b) hT.le).trans hh)
  · intro hh
    apply Bool.eq_false_iff.mpr
    intro ht
    have hval := hcast.mp ht
    have hgap := power_lipschitz_one hv₀ hv₁ hF b
    have hsmall := mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left he (by exact_mod_cast hb : 0<(b:ℝ))) hT
    have hunit := (mul_le_mul_of_nonneg_right hgap hT.le).trans_lt (hsmall.trans_le hprecision)
    linarith

theorem fixedOrder_entropy_margins {a b t : ℕ} {F : ℝ} (hb : 0<b) (hab : b<a) (hF : 0<F) :
    let H := -(Real.log F / Real.log 2)/((a:ℝ)/b-1)
    let v := F^b*(2:ℝ)^((a-b)*t)
    ((t:ℝ)+1≤H → v≤1) ∧ (H≤(t:ℝ)-1 → 2≤v) := by
  intro H v
  have hb' : 0<(b:ℝ) := by exact_mod_cast hb
  have ha : 0<(a:ℝ)/b-1 := sub_pos.mpr ((one_lt_div₀ hb').mpr (by exact_mod_cast hab))
  have hln : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hv : 0<v := by dsimp [v]; positivity
  have hlog : Real.log v = (b:ℝ)*Real.log F+((a:ℝ)-b)*t*Real.log 2 := by
    rw [Real.log_mul (pow_pos hF _).ne' (by positivity : (2:ℝ)^((a-b)*t) ≠ 0),
      Real.log_pow,Real.log_pow,Nat.cast_mul,Nat.cast_sub hab.le]
  have he : H * (((a:ℝ)-b)*Real.log 2) = -(b:ℝ)*Real.log F := by
    dsimp [H]
    field_simp [hb'.ne',hln.ne',ha.ne',show (a:ℝ)-(b:ℝ)≠0 by have hh : (b:ℝ)<a := by exact_mod_cast hab; linarith]
    <;> ring
  have hdiff : 1≤(a:ℝ)-b := by
    have hh : (b:ℝ)+1≤a := by exact_mod_cast (show b+1≤a by omega)
    linarith
  have hco : 0≤((a:ℝ)-b)*Real.log 2 := mul_nonneg (by linarith) hln.le
  constructor
  · intro h
    apply (Real.log_le_log_iff hv zero_lt_one).mp
    rw [Real.log_one,hlog]
    nlinarith only [he,mul_le_mul_of_nonneg_right h hco,hco]
  · intro h
    apply (Real.log_le_log_iff (by norm_num) hv).mp
    rw [hlog]
    nlinarith only [he,mul_le_mul_of_nonneg_right h hco,mul_le_mul_of_nonneg_right hdiff hln.le]

end
end SmoothEntropyRelease
