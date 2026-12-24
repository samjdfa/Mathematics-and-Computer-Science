import SmoothEntropyRelease.CommonOptimizer

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

private theorem atomLaw_other (zero x : X) (h : x ≠ zero) (hD : 2 ≤ Fintype.card X) (a : ℝ) :
    atomLaw zero a x = (1-a)/((Fintype.card X : ℝ)-1) := by
  have hc : (({zero}ᶜ : Finset X).card : ℝ) = (Fintype.card X : ℝ)-1 := by
    rw [card_compl,card_singleton,Nat.cast_sub (by omega : 1 ≤ Fintype.card X),Nat.cast_one]
  simp [atomLaw,twoGroup,h,hc]

private theorem atomLaw_at (zero : X) (a : ℝ) : atomLaw zero a zero = a := by
  simp [atomLaw,twoGroup]

theorem atomLaw_power (zero : X) {a α : ℝ} (hD : 2 ≤ Fintype.card X) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (∑ x, atomLaw zero a x ^ α) = a^α+((Fintype.card X : ℝ)-1)^(1-α)*(1-a)^α := by
  let D := (Fintype.card X : ℝ)-1
  have hD0 : 0 < D := by unfold D; exact sub_pos.mpr (by exact_mod_cast (show 1 < Fintype.card X by omega))
  rw [← sum_compl_add_sum ({zero} : Finset X)]
  have he : (∑ x ∈ ({zero}ᶜ : Finset X), atomLaw zero a x ^ α) =
      D*((1-a)/D)^α := by
    have hcard : (({zero}ᶜ : Finset X).card : ℝ) = D := by
      simp [D,card_compl,Nat.cast_sub (by omega : 1 ≤ Fintype.card X)]
    rw [show (∑ x ∈ ({zero}ᶜ : Finset X), atomLaw zero a x ^ α) =
      ∑ _ ∈ ({zero}ᶜ : Finset X), ((1-a)/D)^α from sum_congr rfl (fun x hx => by
        rw [atomLaw_other zero x (by simpa using hx) hD])]
    simp [hcard,nsmul_eq_mul]
  rw [he,sum_singleton,atomLaw_at,Real.div_rpow (sub_nonneg.mpr ha1) hD0.le,
    Real.rpow_sub hD0,Real.rpow_one]
  ring

/-- The same specified-label optimizer works for every positive order,
with exactly the collision-family clipping parameter. -/
theorem distinguished_all_orders (zero : X) {a ρ : ℝ}
    (hD : 2 ≤ Fintype.card X) (ha : uniformHeight X ≤ a) (ha1 : a ≤ 1) (hρ : 0 ≤ ρ) :
    MaximizesSmoothOrders (atomLaw zero a) ρ
      (atomLaw zero (max (uniformHeight X) (a-ρ))) := by
  let D := (Fintype.card X : ℝ)-1
  let w := uniformHeight X
  have hD0 : 0 < D := by
    unfold D
    exact sub_pos.mpr (by exact_mod_cast (show 1 < Fintype.card X by omega))
  have hw : w = 1/(1+D) := by unfold w uniformHeight D; congr 1; ring
  have hw0 : 0 < w := by rw [hw]; positivity
  have hcomp : 0 < ({zero}ᶜ : Finset X).card := by rw [card_compl,card_singleton]; omega
  have hp : probability (atomLaw zero a) :=
    twoGroup_probability {zero} (hw0.le.trans ha) ha1 (by simp) hcomp
  let b := max w (a-ρ)
  have hs := (distinguished_optimizer zero hD ha ha1 hρ).1
  refine ⟨⟨hs.1,hs.2.1⟩,hs.2.2.1,?_⟩
  intro α hα y hy hTV
  by_cases hρ0 : ρ = 0
  · subst ρ
    have he := eq_of_variation_le_zero hTV
    rw [he,sub_zero,max_eq_right ha]
  · by_cases hU : a-ρ ≤ w
    · rw [max_eq_left hU]
      have he : atomLaw zero w = uniformLaw X := by
        funext x
        by_cases hx : x = zero
        · subst x
          exact atomLaw_at _ _
        · rw [atomLaw_other zero x hx hD]
          change (1-w)/D = w
          rw [hw]
          field_simp [hD0.ne'] <;> ring
      rw [he]
      exact uniform_maximizes_order y hy hα
    · have hρ' := lt_of_le_of_ne hρ (Ne.symm hρ0)
      have hUW : w < a-ρ := lt_of_not_ge hU
      have hb : b = a-ρ := max_eq_right hUW.le
      let l := (1-b)/D
      let u := b
      have hbu : b < 1 := by rw [hb]; linarith
      have hl : 0 < l := div_pos (sub_pos.mpr hbu) hD0
      have hlu : l ≤ u := by
        apply (div_le_iff₀ hD0).mpr
        change 1-b ≤ b*D
        have he : 1 ≤ b*(1+D) :=
          (div_le_iff₀ (by positivity)).mp (hw ▸ le_max_left w (a-ρ))
        nlinarith only [he]
      have houter : (1-a)/D ≤ l := div_le_div_of_nonneg_right
        (sub_le_sub_left (by rw [hb]; linarith) 1) hD0.le
      have hB : b ≤ a := by rw [hb]; linarith
      have hclip : (fun x => clip l u (atomLaw zero a x)) = atomLaw zero b := by
        funext x
        by_cases hx : x=zero
        · subst x
          rw [atomLaw_at,atomLaw_at,clip,max_eq_right (hlu.trans hB),min_eq_left hB]
        · rw [atomLaw_other zero x hx hD,atomLaw_other zero x hx hD,clip,
            max_eq_left houter,min_eq_right hlu]
      have hE : excess (atomLaw zero a) u = ρ := by
        unfold excess lowerMass
        rw [← sum_compl_add_sum ({zero} : Finset X)]
        have hz : (∑ x ∈ ({zero}ᶜ : Finset X), pos (atomLaw zero a x-u)) = 0 := by
          apply sum_eq_zero
          intro x hx
          rw [atomLaw_other zero x (by simpa using hx) hD, pos,max_eq_right]
          exact sub_nonpos.mpr (houter.trans hlu)
        rw [hz,zero_add,sum_singleton,atomLaw_at,pos,max_eq_left (sub_nonneg.mpr hB)]
        rw [show u = a-ρ from hb]
        ring
      have hJ : deficit (atomLaw zero a) l = ρ := by
        unfold deficit raiseMass
        rw [← sum_compl_add_sum ({zero} : Finset X)]
        have hL : (({zero}ᶜ : Finset X).card : ℝ) = D := by
          simp [D,card_compl,Nat.cast_sub (by omega : 1 ≤ Fintype.card X)]
        have hh :
            (∑ x ∈ ({zero}ᶜ : Finset X), pos (l-atomLaw zero a x)) =
              D*(l-(1-a)/D) := by
          have he (x : X) (hx : x ∈ ({zero}ᶜ : Finset X)) :
              pos (l-atomLaw zero a x) = l-(1-a)/D := by
            rw [atomLaw_other zero x (by simpa using hx) hD,pos,max_eq_left (sub_nonneg.mpr houter)]
          rw [show (∑ x ∈ ({zero}ᶜ : Finset X), pos (l-atomLaw zero a x)) =
            ∑ _ ∈ ({zero}ᶜ : Finset X), l-(1-a)/D from sum_congr rfl he]
          simp [hL,nsmul_eq_mul]
        rw [hh,sum_singleton,atomLaw_at,pos,max_eq_right (sub_nonpos.mpr (hlu.trans hB)),add_zero]
        dsimp [l]
        field_simp [hD0.ne']
        nlinarith only [hb]
      change orderedEntropy α y ≤ orderedEntropy α (atomLaw zero b)
      rw [← hclip]
      by_cases he : α = 1
      · simp only [orderedEntropy,if_pos he]
        exact clipped_shannon_ge _ _ hl hlu hJ hE hy.1 (hy.2.trans hp.2.symm) hTV
      · simp only [orderedEntropy,if_neg he]
        exact clipped_renyi_ge _ _ hl hlu hJ hE hy.1 hp.2 hy.2 hTV hα he

theorem distinguished_entropy_antitone (zero : X) {α a b : ℝ}
    (hD : 2 ≤ Fintype.card X) (hα : 0 < α)
    (hb : uniformHeight X ≤ b) (hab : b ≤ a) (ha : a ≤ 1) :
    orderedEntropy α (atomLaw zero a) ≤ orderedEntropy α (atomLaw zero b) := by
  have hr : 0 ≤ a-b := sub_nonneg.mpr hab
  have hs := distinguished_all_orders zero hD (hb.trans hab) ha hr
  have hp : probability (atomLaw zero a) := by
    apply twoGroup_probability {zero} _ ha (by simp)
    · exact (show 0 ≤ uniformHeight X by unfold uniformHeight; positivity).trans (hb.trans hab)
    · rw [card_compl,card_singleton]; omega
  have hTV : totalVariationMass (atomLaw zero a) (atomLaw zero a) ≤ a-b := by
    simpa [totalVariationMass] using hr
  have h := hs.2.2 α hα (atomLaw zero a) hp hTV
  rwa [show a-(a-b) = b by ring,max_eq_right hb] at h

end
end SmoothEntropyRelease
