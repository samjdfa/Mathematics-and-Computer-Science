import SmoothEntropyRelease.RationalFamilyCutoff
import SmoothEntropyRelease.SampledPrimalWitness

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

def labelHits {N m k : ℕ} (C : BitStrings N → BitStrings m) (x : BitStrings m)
    (s : Fin k → BitStrings N) : ℕ := (univ.filter fun i => C (s i)=x).card

/-- The same dyadic-power test can be run on a frequency with an arbitrary
positive denominator, in particular the rounded sample size. -/
theorem empirical_atom_decision {N m k t a b : ℕ} (C : BitStrings N → BitStrings m)
    (x : BitStrings m) (hm : 0<m) (hk : 0<k) (hb : 0<b) (hab : b<a)
    (Y L : ℚ) (hY : 0≤Y) (hYL : Y<L)
    (hfamily : circuitLaw C=atomLaw x (circuitLaw C x))
    (ha : uniformHeight (BitStrings m)≤circuitLaw C x) :
    let α := (a:ℝ)/b
    let δ := (L:ℝ)-(Y:ℝ)
    let test := fun s => fixedOrderTrial m k t a b ((Y+L)/2) (labelHits C x s)
    let err := fun s : Fin k → BitStrings N =>
      (smoothEntropyHigh (circuitLaw C) (Y:ℝ) α t ∧ test s=false) ∨
      (smoothEntropyLow (circuitLaw C) (L:ℝ) α t ∧ test s=true)
    finiteEventMass (tensorLaw (uniformLaw (BitStrings N))) err ≤
      2*Real.exp (-(k:ℝ)*δ^2/8) := by
  intro α δ test err
  let μ := uniformLaw (BitStrings N)
  let f := fun i : BitStrings N => if C i=x then (1:ℝ) else 0
  let A := circuitLaw C x
  let w := uniformHeight (BitStrings m)
  let mid := (Y+L)/2
  have hδ : 0<δ := by dsimp [δ]; exact_mod_cast sub_pos.mpr hYL
  have hmid : 0≤mid := by dsimp [mid]; linarith
  have hmid' : (mid:ℝ)=((Y:ℝ)+(L:ℝ))/2 := by simp [mid]
  have hd : 2≤Fintype.card (BitStrings m) := by
    simpa [BitStrings,Fintype.card_pi,F₂] using
      (pow_le_pow_right₀ (by decide : 1≤(2:ℕ)) hm : 2^1≤2^m)
  have hw : w≤1 := by
    apply (div_le_one (by exact_mod_cast (show 0<Fintype.card (BitStrings m) by omega))).mpr
    exact_mod_cast (show 1≤Fintype.card (BitStrings m) by omega)
  have hp := pushLaw_probability C (uniformLaw_probability (BitStrings N))
  have hA : A≤1 := (single_le_sum (fun i _ => hp.1 i) (mem_univ x)).trans_eq hp.2
  have hα : 0<α := div_pos (by exact_mod_cast hb.trans hab) (by exact_mod_cast hb)
  have hμ := uniformLaw_probability (BitStrings N)
  have hs := drawMean_tails μ f hμ hk zero_lt_one hδ (by intro i; by_cases hi : C i=x <;> simp [f,hi])
  have hmean : (∑ i, μ i*f i)=A := by
    simpa [f,μ,A] using circuit_observable_mean C (fun y => if y=x then (1:ℝ) else 0)
  simp only [hmean,one_mul] at hs
  let hi := fun s : Fin k → BitStrings N => A+δ/4 < drawMean s f
  let lo := fun s : Fin k → BitStrings N => drawMean s f < A-δ/4
  have hneg := (tensor_probability hμ k).1
  apply (sampleEvent_subset (tensorLaw μ) hneg (E := err) (F := fun s => hi s ∨ lo s) ?_).trans
  · have hsum := (sampleEvent_union (tensorLaw μ) hneg hi lo).trans (add_le_add hs.1 hs.2)
    linarith
  intro s herr
  by_contra hbad
  obtain ⟨hupper,hlower⟩ := not_or.mp hbad
  let R := (labelHits C x s:ℝ)/(k:ℝ)
  have hR : drawMean s f=R := by
    simp [drawMean,R,f,labelHits,Finset.card_filter]
  change ¬ A+δ/4 < drawMean s f at hupper
  change ¬ drawMean s f < A-δ/4 at hlower
  rw [hR] at hupper hlower
  have hh : labelHits C x s≤k := by simpa [labelHits] using
    card_le_univ (univ.filter fun i : Fin k => C (s i)=x)
  have hr : R≤1 := (div_le_one (by exact_mod_cast hk)).mpr (by exact_mod_cast hh)
  let z := max w (R-(mid:ℝ))
  have hz : z≤1 := max_le hw (by have h : (0:ℝ)≤mid := by exact_mod_cast hmid; linarith)
  have hcmp := fixedOrder_atom_test (t := t) x hm hb hab hk hh mid hmid
  have opt (ρ : ℚ) (hρ : 0≤ρ) :
      MaximizesSmoothOrders (circuitLaw C) (ρ:ℝ) (atomLaw x (max w (A-(ρ:ℝ)))) := by
    change MaximizesSmoothOrders (circuitLaw C) _ (atomLaw x (max w (A-_)))
    exact Eq.mpr (congrArg (fun P => MaximizesSmoothOrders P (ρ:ℝ)
      (atomLaw x (max w (A-(ρ:ℝ))))) hfamily)
      (distinguished_all_orders x hd ha hA (by exact_mod_cast hρ))
  rcases herr with ⟨⟨q,hq,htv,he⟩,hfail⟩ | ⟨hl,hpass⟩
  · have he' := he.trans ((opt Y hY).2.2 α hα q hq htv)
    have horder : z≤max w (A-(Y:ℝ)) := max_le_max_left _ (by
      rw [hmid']; dsimp [δ] at hupper; linarith)
    have hp' := hcmp.1 (he'.trans (distinguished_entropy_antitone x hd hα
      (le_max_left _ _) horder (max_le hw (by have := (show (0:ℝ)≤Y by exact_mod_cast hY); linarith))))
    change fixedOrderTrial m k t a b mid (labelHits C x s)=false at hfail
    simp [hp'] at hfail
  · have hopt := opt L (hY.trans hYL.le)
    have he := hl _ hopt.1 hopt.2.1
    have horder : max w (A-(L:ℝ))≤z := max_le_max_left _ (by
      rw [hmid']; dsimp [δ] at hlower; linarith)
    have hf' := hcmp.2 ((distinguished_entropy_antitone x hd hα (le_max_left _ _) horder hz).trans he)
    change fixedOrderTrial m k t a b mid (labelHits C x s)=true at hpass
    simp [hf'] at hpass

theorem empirical_atom_sample_budget {δ : ℝ} (hδ : 0<δ) :
    let k := ⌈16/δ^2⌉₊
    0<k ∧ 2*Real.exp (-(k:ℝ)*δ^2/8)<1/3 := by
  intro k
  have hk : 16/δ^2 ≤ (k:ℝ) := Nat.le_ceil _
  have h := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hk
  have hkp : (0:ℝ)<k := (by positivity : (0:ℝ)<16/δ^2).trans_le hk
  refine ⟨by exact_mod_cast hkp,?_⟩
  have he := Real.exp_le_exp.mpr (show -(k:ℝ)*δ^2/8 ≤ -2 by linarith)
  have h6 : (6:ℝ)<Real.exp 2 := by
    have h1 := Real.exp_one_gt_d9
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [sq_nonneg (Real.exp 1-2.718281828)]
  rw [Real.exp_neg] at he
  have hsmall := (inv_lt_inv₀ (Real.exp_pos 2) (by norm_num : (0:ℝ)<6)).mpr h6
  linarith

end
end SmoothEntropyRelease
