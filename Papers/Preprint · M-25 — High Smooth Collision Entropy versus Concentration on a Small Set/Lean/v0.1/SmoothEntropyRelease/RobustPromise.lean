import SmoothEntropyRelease.RobustSamplerWindow

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

theorem smooth_minimum_exists {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    {p : X → ℝ} (hp : probability p) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ q, IsSmoothMinimum p ρ q := by
  let w := uniformHeight X
  have hU := uniformLaw_probability X
  have hw0 : 0 ≤ w := by unfold w uniformHeight; positivity
  have hw1 : w ≤ 1 := (single_le_sum (s := (univ : Finset X))
    (f := fun _ => w) (fun _ _ => hw0) (mem_univ (Classical.choice inferInstance))).trans_eq hU.2
  obtain ⟨zero, uni, interior⟩ := smoothing_clipping p hp.1 hp.2 hU.2 hw0 hw1 (R := ρ)
  rcases hρ.eq_or_lt with h | h
  · exact ⟨p, zero h.symm⟩
  by_cases hu : excess p w ≤ ρ
  · exact ⟨fun _ => w, (uni hu).1⟩
  · obtain ⟨⟨l, hl, _⟩, ⟨u, hu', _⟩, clip⟩ := interior h (lt_of_not_ge hu)
    exact ⟨_, clip l u hl.1 hl.2.1 hu'.1 hl.2.2 hu'.2.2⟩

def robustPaddedSampler {q ℓ : ℕ} (C : BitStrings q → BitStrings ℓ) :
    ((Fin (robustCopies q ℓ) → BitStrings (robustBlockWidth q ℓ)) ×
      BitStrings (robustCopies q ℓ * robustBlockWidth q ℓ)) →
      BitStrings (robustCopies q ℓ * ℓ) :=
  let h := robust_product_padding q ℓ
  robustSampler C h.1 h.2.1 h.2.2.2.2.2.2.1

def robustPaddedLaw {q ℓ : ℕ} (C : BitStrings q → BitStrings ℓ) :
    BitStrings (robustCopies q ℓ * ℓ) → ℝ :=
  pushLaw (robustPaddedSampler C) (uniformLaw _)

theorem robust_sampler_seed_card (q ℓ : ℕ) :
    Fintype.card ((Fin (robustCopies q ℓ) → BitStrings (robustBlockWidth q ℓ)) ×
      BitStrings (robustCopies q ℓ * robustBlockWidth q ℓ)) = 2 ^ robustSeedLength q ℓ := by
  simp only [BitStrings, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fintype.card_zmod]
  rw [← pow_mul, ← pow_add]
  unfold robustSeedLength
  congr 1
  ring

/-- Exact promise transfer for the actual full-support sampler. The
entropy margins hold for all radii in the manuscript's interval
and for every optimizing law, with an optimizer always attained. -/
theorem robust_shannon_promise_transfer {q ℓ : ℕ} (C : BitStrings q → BitStrings ℓ)
    {k : ℕ} (hk : 1 ≤ k) (hkℓ : k ≤ ℓ) :
    let r := robustCopies q ℓ
    let N := robustSeedLength q ℓ
    let t := r * k
    let ε := ((N : ℝ) ^ 2)⁻¹
    let H := shannonEntropy (pushLaw C (uniformLaw (BitStrings q)))
    let Y := robustPaddedLaw C
    1 ≤ t ∧ t ≤ r * ℓ ∧ probability Y ∧ (∀ y, 0 < Y y) ∧
      ∀ ρ : ℝ, ε ≤ ρ → ρ ≤ 1 - ε →
        (∃ w, IsSmoothMinimum Y ρ w) ∧
        ∀ w, IsSmoothMinimum Y ρ w →
          ((k : ℝ) + 1 < H → (t : ℝ) + 3 * (r : ℝ) / 4 < collisionEntropy w) ∧
          (H < (k : ℝ) - 1 → collisionEntropy w < (t : ℝ) - 3 * (r : ℝ) / 4) ∧
          ((t : ℝ) + r / 2 ≤ collisionEntropy w → (k : ℝ) + 1 / 4 ≤ H) ∧
          (collisionEntropy w ≤ (t : ℝ) - r / 2 → H ≤ (k : ℝ) - 1 / 4) := by
  intro r N t ε H Y
  have hR := (robust_product_padding q ℓ).2.2.2.1
  have hr : 0 < r := by change 8 ≤ r at hR; omega
  have ht : 1 ≤ t := Nat.mul_pos hr hk
  have hY : probability Y := pushLaw_probability _ (uniformLaw_probability _)
  have hwin := robust_sampler_entropy_window C
  change (∀ y, 0 < Y y) ∧ _ at hwin
  refine ⟨ht, Nat.mul_le_mul_left _ hkℓ, hY, hwin.1, ?_⟩
  intro ρ hρ hρ'
  have hw := smooth_minimum_exists hY ((by dsimp [ε]; positivity : 0 ≤ ε).trans hρ)
  refine ⟨hw, ?_⟩
  intro w hw
  obtain ⟨h₁,h₂⟩ := hwin.2 ρ hρ hρ' w hw
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have htx : (t : ℝ) = (r : ℝ) * (k : ℝ) := by dsimp [t]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hh
    rw [htx]
    nlinarith only [h₁, mul_lt_mul_of_pos_left hh hr']
  · intro hh
    rw [htx]
    nlinarith only [h₂, mul_lt_mul_of_pos_left hh hr']
  · intro hh
    rw [htx] at hh
    by_contra! hn
    nlinarith only [h₂, hh, mul_lt_mul_of_pos_left hn hr']
  · intro hh
    rw [htx] at hh
    by_contra! hn
    nlinarith only [h₁, hh, mul_lt_mul_of_pos_left hn hr']

theorem robust_two_bit_transfer {q ℓ : ℕ} (C : BitStrings q → BitStrings ℓ)
    {k : ℕ} (hk : 1 ≤ k) (hkℓ : k ≤ ℓ)
    {ρY ρN : ℝ}
    (hY : (robustSeedLength q ℓ : ℝ)⁻¹ ^ 2 ≤ ρY) (hYN : ρY ≤ ρN)
    (hN : ρN ≤ 1 - (robustSeedLength q ℓ : ℝ)⁻¹ ^ 2) :
    ∃ wY wN, IsSmoothMinimum (robustPaddedLaw C) ρY wY ∧ IsSmoothMinimum (robustPaddedLaw C) ρN wN ∧
      ((k : ℝ) + 1 < shannonEntropy (pushLaw C (uniformLaw (BitStrings q))) →
        (robustCopies q ℓ : ℝ) * k + 1 ≤ collisionEntropy wY) ∧
      (shannonEntropy (pushLaw C (uniformLaw (BitStrings q))) < (k : ℝ) - 1 →
        collisionEntropy wN ≤ (robustCopies q ℓ : ℝ) * k - 1) := by
  obtain ⟨_, _, _, _, transfer⟩ := robust_shannon_promise_transfer C hk hkℓ
  simp only [← inv_pow] at hY hN
  obtain ⟨⟨wY, hwY⟩, winY⟩ := transfer ρY hY (hYN.trans hN)
  obtain ⟨⟨wN, hwN⟩, winN⟩ := transfer ρN (hY.trans hYN) hN
  have hr : (8 : ℝ) ≤ robustCopies q ℓ := by exact_mod_cast (robust_product_padding q ℓ).2.2.2.1
  refine ⟨wY, wN, hwY, hwN, ?_, ?_⟩
  · intro h
    have hh := (winY wY hwY).1 h
    push_cast at hh
    linarith
  · intro h
    have hh := (winN wN hwN).2.1 h
    push_cast at hh
    linarith

end
end SmoothEntropyRelease
