import SmoothEntropyRelease.RobustSampler

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

theorem pushLaw_equiv_apply {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) (p : X → ℝ) (y : Y) :
    pushLaw e p y = p (e.symm y) := by
  unfold pushLaw
  rw [sum_eq_single (e.symm y)]
  · simp
  · intro z _ h
    have hz : e z ≠ y := fun hz => h (e.apply_eq_iff_eq_symm_apply.mp hz)
    simp [hz]
  · simp

private theorem relabel_probability {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (p : Y → ℝ) : probability (p ∘ e) ↔ probability p := by
  have he : (∑ x, (p ∘ e) x) = ∑ y, p y := Fintype.sum_equiv e _ _ fun _ => rfl
  rw [probability, probability, he]
  exact and_congr ⟨fun h y => by simpa using h (e.symm y), fun h x => h (e x)⟩ Iff.rfl

private theorem relabel_collision {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (p : Y → ℝ) : collisionMass (p ∘ e) = collisionMass p := by
  unfold collisionMass
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem relabel_tv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (p q : Y → ℝ) :
    totalVariationMass (p ∘ e) (q ∘ e) = totalVariationMass p q := by
  unfold totalVariationMass
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem relabel_smooth_minimum {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) {p q : Y → ℝ} {ρ : ℝ} (h : IsSmoothMinimum p ρ q) :
    IsSmoothMinimum (p ∘ e) ρ (q ∘ e) := by
  have hq := (relabel_probability e q).2 ⟨h.1, h.2.1⟩
  refine ⟨hq.1, hq.2, by rw [relabel_tv]; exact h.2.2.1, ?_⟩
  intro u hu₀ hu₁ hu
  have he : (u ∘ e.symm) ∘ e = u := by funext x; simp
  have hqU : probability (u ∘ e.symm) := (relabel_probability e.symm u).2 ⟨hu₀, hu₁⟩
  have hU : totalVariationMass p (u ∘ e.symm) ≤ ρ := by
    rw [← relabel_tv e p (u ∘ e.symm), he]
    exact hu
  have hh := h.2.2.2 _ hqU.1 hqU.2 hU
  rwa [relabel_collision e.symm, ← relabel_collision e q] at hh

private theorem sampler_information_bound {q ℓ : ℕ} (C : BitStrings q → BitStrings ℓ)
    {s : ℕ} (hqs : q ≤ s) :
    ∀ x, 0 ≤ information (pushLaw C (uniformLaw (BitStrings q))) x ∧
      information (pushLaw C (uniformLaw (BitStrings q))) x ≤ s := by
  let p := pushLaw C (uniformLaw (BitStrings q))
  have hp : probability p := pushLaw_probability C (uniformLaw_probability _)
  intro x
  by_cases hx : p x = 0
  · simp [information, p, hx]
  have hpos := lt_of_le_of_ne (hp.1 x) (Ne.symm hx)
  have hcap : p x ≤ 1 := (single_le_sum (fun y _ => hp.1 y) (mem_univ x)).trans_eq hp.2
  have hcell : p x = (fiberCount C x : ℝ) / (2 : ℝ) ^ q := by
    unfold p pushLaw uniformLaw uniformHeight
    rw [← sum_filter]
    simp [fiberCount, BitStrings, F₂, Fintype.card_pi, Nat.cast_pow, div_eq_mul_inv]
  have hcnt : 1 ≤ fiberCount C x := by
    by_contra! hn
    have hz : fiberCount C x = 0 := by omega
    exact hx (by simp [hcell, hz])
  have hlo : (2 : ℝ) ^ (-(s : ℝ)) ≤ p x := by
    calc
      _ ≤ (2 : ℝ) ^ (-(q : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast (neg_le_neg (show (q : ℤ) ≤ s by exact_mod_cast hqs)))
      _ = 1 / (2 : ℝ) ^ q := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
      _ ≤ _ := by rw [hcell]; exact div_le_div_of_nonneg_right (by exact_mod_cast hcnt) (by positivity)
  change 0 ≤ -Real.log (p x) / Real.log 2 ∧ _ ≤ _
  have hn := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨div_nonneg (neg_nonneg.mpr (Real.log_nonpos hpos.le hcap)) hn.le, ?_⟩
  have hg := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) _) hlo
  rw [Real.log_rpow (by norm_num)] at hg
  exact (div_le_iff₀ hn).2 (by linarith)

/-- The full finite-product entropy interval for the actual padded
sampler, with the radius computed from its final seed length. -/
theorem robust_sampler_entropy_window {q ℓ : ℕ} (C : BitStrings q → BitStrings ℓ) :
    let s := robustBlockWidth q ℓ
    let r := robustCopies q ℓ
    let N := robustSeedLength q ℓ
    let b := robustSelectorLength q ℓ
    let h := robust_product_padding q ℓ
    let Y := pushLaw (robustSampler C h.1 h.2.1 h.2.2.2.2.2.2.1)
      (uniformLaw ((Fin r → BitStrings s) × BitStrings (r * s)))
    let H := shannonEntropy (pushLaw C (uniformLaw (BitStrings q)))
    (∀ y, 0 < Y y) ∧
      ∀ (ρ : ℝ), ((N : ℝ) ^ 2)⁻¹ ≤ ρ → ρ ≤ 1 - ((N : ℝ) ^ 2)⁻¹ →
        ∀ w, IsSmoothMinimum Y ρ w →
          (r : ℝ) * H - r / 4 ≤ collisionEntropy w ∧ collisionEntropy w ≤ (r : ℝ) * H + r / 4 := by
  intro s r N b h Y H
  obtain ⟨hqs, hℓs, hu, hr, hN, hout, hfit, hθlo, hθhi, htail, hlog⟩ := h
  let p := pushLaw C (uniformLaw (BitStrings q))
  let θ : ℝ := ((2 : ℝ) ^ b)⁻¹
  let e := concatenateBits r ℓ
  have hp := pushLaw_probability C (uniformLaw_probability (BitStrings q))
  have ht : θ = uniformHeight (BitStrings b) := by
    simp [θ, uniformHeight, BitStrings, F₂, Fintype.card_pi, one_div, Nat.cast_pow]
  have law :
      Y = mixLaw θ (pushLaw e (tensorLaw (n := r) p)) (uniformLaw (BitStrings (r * ℓ))) := by
    rw [ht]
    exact robust_sampler_law C hqs hℓs hfit
  have θ0 : 0 < θ := by dsimp [θ]; positivity
  have θ1 : θ ≤ 1 := by
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hε : ((N : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hn)
    linarith
  constructor
  · rw [law]
    exact mix_full_support (pushLaw_probability e (tensor_probability hp r))
      (fun _ => by unfold uniformLaw uniformHeight; positivity) θ0 θ1
  · intro ρ hρ hρ' w hw
    have hY : Y ∘ e = mixLaw θ (tensorLaw p) (uniformLaw (Fin r → BitStrings ℓ)) := by
      funext x
      rw [law]
      simp [mixLaw, Function.comp_def, pushLaw_equiv_apply, e, uniformLaw, uniformHeight,
        Fintype.card_congr (concatenateBits r ℓ)]
    have hw' := relabel_smooth_minimum e hw
    rw [hY] at hw'
    have hs0 : 0 < (s : ℝ) := by
      have hs : 0 < s := lt_of_lt_of_le (by decide : 0 < 16) (le_max_left _ _)
      exact_mod_cast hs
    have hh := finite_product_entropy_window p hp (uniformLaw (Fin r → BitStrings ℓ))
      (uniformLaw_probability _) hN hr hs0 (sampler_information_bound C hqs)
      θ0.le hθhi htail hlog hρ hρ' (w ∘ e) hw'
    simpa [collisionEntropy, relabel_collision, H, p] using hh

end
end SmoothEntropyRelease
