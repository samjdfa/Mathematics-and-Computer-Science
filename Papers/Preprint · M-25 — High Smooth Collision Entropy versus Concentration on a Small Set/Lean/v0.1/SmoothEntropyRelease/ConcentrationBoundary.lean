import SmoothEntropyRelease.RationalPowerApproximation

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

/-- The square contribution of a finite list is strictly too large
at mass one half if the complement still carries any mass. -/
theorem concentrated_mass_strict {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (A : Finset X) {p q : X → ℝ} {K : ℕ} {ρ : ℝ}
    (hK : 0 < K) (hA : A.card ≤ K) (hp : probability p) (hq : probability q)
    (htv : totalVariationMass p q ≤ ρ) (hQ : collisionMass q ≤ 1/(4*(K : ℝ))) :
    groupMass A p < 1/2+ρ := by
  have htrans := (group_mass_le_variation A hp hq).trans htv
  have hρ : 0 ≤ ρ := (by unfold totalVariationMass; positivity : 0 ≤ totalVariationMass p q).trans htv
  by_cases hA₀ : A = ∅
  · simp [groupMass,hA₀]; linarith
  have hA₁ : 0 < A.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hA₀)
  have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
  have hA' : 0 < (A.card : ℝ) := by exact_mod_cast hA₁
  let x := groupMass A q
  have hx : 0 ≤ x := sum_nonneg fun i _ => hq.1 i
  have hpart := (sum_square_ge_mean A q hA₁)
  have hrest : ∑ i ∈ A, q i ^ 2 ≤ collisionMass q := by
    unfold collisionMass
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
  have hfirst : x^2/(A.card : ℝ) ≤ 1/(4*(K : ℝ)) := hpart.trans (hrest.trans hQ)
  have hx2 : x^2 ≤ 1/4 := by
    have h := mul_le_mul_of_nonneg_right hfirst hA'.le
    have hK₀ : 0 < 4*(K : ℝ) := by positivity
    have hratio : (A.card : ℝ)/(4*(K : ℝ)) ≤ 1/4 := by
      apply (div_le_iff₀ hK₀).mpr
      have hAreal : (A.card : ℝ) ≤ K := by exact_mod_cast hA
      linarith
    have h' : x^2 ≤ (A.card : ℝ)/(4*(K : ℝ)) := by
      convert h using 1 <;> field_simp [hA'.ne',hK'.ne'] <;> ring
    exact h'.trans hratio
  have hxlt : x < 1/2 := by
    by_contra! hn
    have hx' : x = 1/2 := by nlinarith only [hx2,hx,hn,mul_nonneg hx (sub_nonneg.mpr hn)]
    have hc : 0 < Aᶜ.card := by
      by_contra! hz
      have he : Aᶜ = ∅ := card_eq_zero.mp (by omega)
      have he' : A = univ := by simpa using congrArg Compl.compl he
      have hh : x = 1 := by simp [x,groupMass,he',hq.2]
      linarith
    have hGroup := joint_group_collision_bound A q hq hA₁ hc
    have hcomp : 0 < (1-x)^2/(Aᶜ.card : ℝ) := by
      rw [hx']
      exact div_pos (by norm_num) (by exact_mod_cast hc)
    have hhalf : 1/(4*(K : ℝ)) ≤ x^2/(A.card : ℝ) := by
      rw [hx']
      have hAreal : (A.card : ℝ) ≤ K := by exact_mod_cast hA
      have hh := one_div_le_one_div_of_le (show 0 < 4*(A.card : ℝ) by positivity)
        (mul_le_mul_of_nonneg_left hAreal (by norm_num : (0 : ℝ) ≤ 4))
      convert hh using 1 <;> field_simp [hA'.ne'] <;> ring
    unfold groupCollision at hGroup
    linarith only [hGroup,hQ,hcomp,hhalf]
  change groupMass A p-groupMass A q ≤ ρ at htrans
  change x < 1/2 at hxlt
  dsimp [x] at hxlt
  linarith only [hxlt,htrans]

/-- Hence the two concentration clauses are disjoint at and above
the stated margin, including the boundary d = rho. -/
theorem concentration_margin_disjoint {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (A : Finset X) {K : ℕ} {p q : X → ℝ} {ρ d : ℝ}
    (hK : 0 < K) (hA : A.card ≤ K) (hp : probability p) (hq : probability q)
    (htv : totalVariationMass p q ≤ ρ) (hQ : collisionMass q ≤ 1/(4*(K : ℝ)))
    (hd : ρ ≤ d) :
    ¬ 1/2+d ≤ groupMass A p := by
  have h := concentrated_mass_strict A hK hA hp hq htv hQ
  linarith only [h,hd]

/-- The strict overlap estimate on the large atom and the M distinct
positive residual labels. This is the exact arithmetic used by the
threshold sampler in the near-half leakage example. -/
theorem concentration_margin_witness_arithmetic {S M : ℕ} {p ρ d : ℝ}
    (hS : 0 < S) (hM : 0 < M) (hcount : (S : ℝ)/4 ≤ M)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1/2) (hd : 0 ≤ d)
    (hmarg : d ≤ ρ-16/(S : ℝ))
    (hp : 1/2+d ≤ p) (hround : p ≤ 1/2+d+1/(S : ℝ)) :
    let v := ρ-(p-1/2)
    0 ≤ p-ρ ∧ 15/(S : ℝ) ≤ v ∧ v ≤ ρ ∧
      (p-ρ)^2 + (1-(p-ρ))^2/(M : ℝ) < 1/4 := by
  intro v
  have hS' : 0 < (S : ℝ) := by exact_mod_cast hS
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hv0 : 15/(S : ℝ) ≤ v := by
    dsimp [v]
    have he : 16/(S : ℝ)-1/(S : ℝ) = 15/(S : ℝ) := by ring
    linarith only [hmarg,hround,he]
  have hv' : v ≤ ρ := by unfold v; linarith only [hp,hd]
  have hv : 0 ≤ v := (by positivity : 0 ≤ 15/(S : ℝ)).trans hv0
  have ha : p-ρ = 1/2-v := by unfold v; ring
  have hrem : (1-(p-ρ))^2 ≤ 1 := by
    rw [ha]
    have hl : 0 ≤ 1-(1/2-v) := by linarith
    have hh : 1-(1/2-v) ≤ 1 := by linarith only [hv',hρ1]
    simpa using pow_le_pow_left₀ hl hh 2
  have hm' : 1/(M : ℝ) ≤ 4/(S : ℝ) := by
    have h := one_div_le_one_div_of_le (show 0 < (S : ℝ)/4 by positivity) hcount
    simpa [one_div_div] using h
  have hcut : 15/(2*(S : ℝ)) ≤ v*(1-v) := by
    have h₁ := mul_le_mul_of_nonneg_right hv0 (show (0 : ℝ) ≤ 1/2 by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left (show (1/2 : ℝ) ≤ 1-v by linarith only [hv',hρ1]) hv
    have he : 15/(2*(S : ℝ)) = (15/(S : ℝ))*(1/2) := by field_simp; ring
    rw [he]
    exact h₁.trans h₂
  have hx : 4/(S : ℝ) < 15/(2*(S : ℝ)) := by
    rw [show 15/(2*(S : ℝ)) = (15/2)/(S : ℝ) by field_simp; ring]
    exact div_lt_div_of_pos_right (by norm_num) hS'
  have hremain := (div_le_div_of_nonneg_right hrem hM'.le).trans hm'
  refine ⟨by rw [ha]; linarith only [hv',hρ1],hv0,hv',?_⟩
  rw [ha] at *
  nlinarith only [hremain,hcut,hx]

end
end SmoothEntropyRelease
