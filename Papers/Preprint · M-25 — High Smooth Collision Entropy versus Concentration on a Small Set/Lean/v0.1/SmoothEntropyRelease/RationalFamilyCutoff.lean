import SmoothEntropyRelease.RationalFamilyTest

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

theorem fixedOrder_atom_test {S m t a b h : ℕ} (x : BitStrings m) (hm : 0<m)
    (hb : 0<b) (hab : b<a) (hS : 0<S) (hh : h≤S) (ρ : ℚ) (hρ : 0≤ρ) :
    let α := (a:ℝ)/b
    let z := max (uniformHeight (BitStrings m)) ((h:ℝ)/(S:ℝ)-(ρ:ℝ))
    let H := orderedEntropy α (atomLaw x z)
    (((t:ℝ)+1≤H) → fixedOrderTrial m S t a b ρ h=true) ∧
      ((H≤(t:ℝ)-1) → fixedOrderTrial m S t a b ρ h=false) := by
  intro α z H
  let D := 2^m
  have hD' : 2≤D := pow_le_pow_right₀ (by decide : 1≤(2:ℕ)) hm
  have hcard : Fintype.card (BitStrings m)=D := by simp [D,BitStrings,Fintype.card_pi,F₂]
  let zq := max (1/(D:ℚ)) ((h:ℚ)/(S:ℚ)-ρ)
  have hzcast : (zq:ℝ)=z := by
    simp [zq,z,uniformHeight,hcard]
  have hratio : (h:ℚ)/(S:ℚ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hh)
  have hzq₀ : 0≤zq := (by positivity : (0:ℚ)≤1/(D:ℚ)).trans (le_max_left _ _)
  have hzq₁ : zq≤1 := max_le ((div_le_one (by positivity : 0<(D:ℚ))).mpr
    (by exact_mod_cast (show 1≤D by omega))) (by linarith)
  have hz₀ : 0≤z := hzcast ▸ (by exact_mod_cast hzq₀ : (0:ℝ)≤(zq:ℝ))
  have hz₁ : z≤1 := hzcast ▸ (by exact_mod_cast hzq₁ : (zq:ℝ)≤1)
  have hd : 2≤Fintype.card (BitStrings m) := by rwa [hcard]
  have hα : 1<α := (one_lt_div₀ (by exact_mod_cast hb)).mpr (by exact_mod_cast hab)
  let P := atomLaw x z
  let F := ∑ y, P y^α
  have hp : probability P := twoGroup_probability {x} hz₀ hz₁ (by simp)
    (by rw [card_compl,card_singleton]; omega)
  have hF₀ : 0<F := power_sum_pos P α hp.1 hp.2
  have hF₁ : F≤1 := by
    apply le_trans _ hp.2.le
    apply sum_le_sum
    intro y _
    have hpy : P y≤1 := (single_le_sum (fun i _ => hp.1 i) (mem_univ y)).trans_eq hp.2
    simpa using Real.rpow_le_rpow_of_exponent_ge (hp.1 y) hpy hα.le
  have hval := atomLaw_power x (α := α) hd hz₀ hz₁
  change F=_ at hval
  rw [hcard] at hval
  have hcmp := fixedOrder_power_comparison (S := S) (t := t) (ρ := ρ) (h := h) hD' hb hab
    zq rfl hzq₀ hzq₁
  rw [hzcast,← hval] at hcmp
  have hmargin := fixedOrder_entropy_margins (t := t) hb hab hF₀
  have he : H= -(Real.log F/Real.log 2)/(α-1) := by
    simp only [H,orderedEntropy,if_neg hα.ne',renyiEntropy,P,F]
  rw [he]
  exact ⟨fun h => (hcmp hF₁).1 (hmargin.1 h),fun h => (hcmp hF₁).2 (hmargin.2 h)⟩

/-- Rounding in the promise gap need not be monotone. All counts
below a promised high count pass, and all counts above a promised
low count fail. Those are precisely the two bisection invariants. -/
theorem rational_family_majority {N m t a b : ℕ} (C : BitStrings N → BitStrings m)
    (x : BitStrings m) (hm : 0<m) (hb : 0<b) (hab : b<a)
    (ρY ρN : ℚ) (hy : 0≤ρY) (hyn : ρY≤ρN)
    (hfamily : circuitLaw C=atomLaw x (circuitLaw C x))
    (ha : uniformHeight (BitStrings m)≤circuitLaw C x) :
    let α := (a:ℝ)/b
    let ρ := (ρY+ρN)/2
    let P := fixedOrderTrial m (2^N) t a b ρ
    let machine := familyMajority C x (cutoffPadding N P)
    machine.width=1+N ∧
      (smoothEntropyHigh (circuitLaw C) (ρY:ℝ) α t → 2^N<machine.count) ∧
      (smoothEntropyLow (circuitLaw C) (ρN:ℝ) α t → machine.count≤2^N) := by
  intro α ρ P machine
  let h := fiberCount C x
  let S := 2^N
  let z (j : ℕ) := max (uniformHeight (BitStrings m)) ((j:ℝ)/(S:ℝ)-(ρ:ℝ))
  have hc : Fintype.card (BitStrings N)=S := by simp [S,BitStrings,Fintype.card_pi,F₂]
  have hh : h≤S := by simpa [←hc,h] using card_le_univ ((univ : Finset (BitStrings N)).filter fun s => C s=x)
  have he : (h:ℝ)/(S:ℝ)=circuitLaw C x := by simpa [hc,h] using congrFun (fiberCount_law C) x
  have hd : 2≤Fintype.card (BitStrings m) := by
    simpa [BitStrings,Fintype.card_pi,F₂] using (pow_le_pow_right₀ (by decide : 1≤(2:ℕ)) hm :
      2^1≤2^m)
  have ha' : 1<α := (one_lt_div₀ (by exact_mod_cast hb)).mpr (by exact_mod_cast hab)
  have hρ : 0≤ρ := by dsimp [ρ]; linarith
  have h₁ : (ρY:ℝ)≤(ρ:ℝ) := by exact_mod_cast (show ρY≤ρ by dsimp [ρ]; linarith)
  have h₂ : (ρ:ℝ)≤(ρN:ℝ) := by exact_mod_cast (show ρ≤ρN by dsimp [ρ]; linarith)
  have hp := pushLaw_probability C (uniformLaw_probability (BitStrings N))
  have ha1 : circuitLaw C x≤1 := (single_le_sum (fun i _ => hp.1 i) (mem_univ x)).trans_eq hp.2
  have hopt : MaximizesSmoothOrders (circuitLaw C) (ρ:ℝ) (atomLaw x (z h)) := by
    change MaximizesSmoothOrders _ _ (atomLaw x (max _ ((h:ℝ)/S-_)))
    rw [he]
    exact Eq.mpr (congrArg (fun p => MaximizesSmoothOrders p (ρ:ℝ)
      (atomLaw x (max (uniformHeight _) (circuitLaw C x-(ρ:ℝ))))) hfamily)
      (distinguished_all_orders x hd ha ha1 (by exact_mod_cast hρ))
  have hanti {i j : ℕ} (hij : i≤j) (hj : j≤S) :
      orderedEntropy α (atomLaw x (z j)) ≤ orderedEntropy α (atomLaw x (z i)) := by
    have hcard : 1≤(Fintype.card (BitStrings m):ℝ) := by exact_mod_cast (show 1≤Fintype.card _ by omega)
    apply distinguished_entropy_antitone x hd (zero_lt_one.trans ha') (le_max_left _ _)
      (max_le_max_left _ (sub_le_sub_right (div_le_div_of_nonneg_right
        (by exact_mod_cast hij) (by positivity)) _))
    apply max_le ((div_le_one (by positivity)).mpr hcard)
    have hratio : (j:ℝ)/(S:ℝ)≤1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hj)
    have hρ' : 0≤(ρ:ℝ) := by exact_mod_cast hρ
    linarith
  have hs := cutoff_padding_spec N P hh
  have htest (j) (hj : j≤S) := fixedOrder_atom_test (t := t) x hm hb hab (by positivity : 0<S) hj ρ hρ
  have hmch := familyMajority_spec C x (cutoffPadding N P)
  refine ⟨hmch.1,?_,?_⟩
  · rintro ⟨q,hq,htv,hhigh⟩
    have hh₁ := hhigh.trans (hopt.2.2 α (zero_lt_one.trans ha') q hq (htv.trans h₁))
    apply hmch.2.mpr
    apply hs.1
    intro j hj
    exact (htest j (hj.trans hh)).1 (hh₁.trans (hanti hj hh))
  · intro hlow
    have hh₂ := hlow _ hopt.1 (hopt.2.1.trans h₂)
    have hcut := hs.2 (fun j hj hjs => (htest j hjs).2 ((hanti hj hjs).trans hh₂))
    exact le_of_not_gt fun hh => (not_lt_of_ge hcut) (hmch.2.mp hh)

end
end SmoothEntropyRelease
