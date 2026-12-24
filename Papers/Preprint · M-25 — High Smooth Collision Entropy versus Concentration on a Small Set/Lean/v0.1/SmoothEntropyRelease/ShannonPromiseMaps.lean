import SmoothEntropyRelease.CommonOptimizer
import SmoothEntropyRelease.RobustSamplerWindow

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

def paddedProductSampler {q ℓ b N : ℕ} (C : BitStrings q → BitStrings ℓ)
    (h : b*q ≤ N) : BitStrings N → BitStrings (b*ℓ) :=
  concatenateBits b ℓ ∘ (fun x : Fin b → BitStrings q => fun i => C (x i)) ∘
    (concatenateBits b q).symm ∘ takeBits h

def circuitLaw {q ℓ : ℕ} (C : BitStrings q → BitStrings ℓ) : BitStrings ℓ → ℝ :=
  pushLaw C (uniformLaw (BitStrings q))

theorem padded_product_entropy {q ℓ b N : ℕ} (C : BitStrings q → BitStrings ℓ) (h : b*q ≤ N) :
    shannonEntropy (circuitLaw (paddedProductSampler C h)) =
      b * shannonEntropy (circuitLaw C) := by
  let e := concatenateBits b ℓ
  let f (x : Fin b → BitStrings q) := fun i => C (x i)
  let g := (concatenateBits b q).symm
  have hunif : pushLaw g (uniformLaw (BitStrings (b*q))) = uniformLaw (Fin b → BitStrings q) := by
    funext y
    rw [pushLaw_equiv_apply]
    simp [uniformLaw,uniformHeight,Fintype.card_congr g]
  have hpush :
      circuitLaw (paddedProductSampler C h) =
        pushLaw e (tensorLaw (n := b) (circuitLaw C)) := by
    unfold circuitLaw paddedProductSampler
    rw [← pushLaw_comp,uniform_takeBits,← pushLaw_comp,hunif,uniform_tensor,
      ← pushLaw_comp,finite_push_product]
  rw [hpush]
  have he : shannonEntropy (pushLaw e (tensorLaw (n := b) (circuitLaw C))) =
      shannonEntropy (tensorLaw (n := b) (circuitLaw C)) := by
    unfold shannonEntropy information
    apply Fintype.sum_equiv e.symm
    intro y
    rw [pushLaw_equiv_apply,pushLaw_equiv_apply]
  rw [he]
  exact tensor_shannon (pushLaw_probability _ (uniformLaw_probability _)) b

def smoothEntropyHigh {X : Type*} [Fintype X] (p : X → ℝ) (ρ α t : ℝ) : Prop :=
  ∃ y, probability y ∧ totalVariationMass p y ≤ ρ ∧ t+1 ≤ orderedEntropy α y

def smoothEntropyLow {X : Type*} [Fintype X] (p : X → ℝ) (ρ α t : ℝ) : Prop :=
  ∀ y, probability y → totalVariationMass p y ≤ ρ → orderedEntropy α y ≤ t-1

/-- The forward reduction for the whole near-one interval, using
the same 64-copy sampler for every admissible order. -/
theorem near_one_to_entropy_approximation {N m : ℕ}
    (C : BitStrings N → BitStrings m) (hN : 64 ≤ N) (hm : m ≤ 3*N) (hm0 : 0 < m)
    {α t : ℝ} (hα : 0 < α) (hlo : 1-inverseSquare N ≤ α) (hhi : α ≤ 1+inverseSquare N) :
    let T := paddedProductSampler (b := 64) C (N := 64*N) le_rfl
    (smoothEntropyHigh (circuitLaw C) (inverseSquare N) α t →
      64*t+1 < shannonEntropy (circuitLaw T)) ∧
    (smoothEntropyLow (circuitLaw C) (inverseSquare N) α t →
      shannonEntropy (circuitLaw T) < 64*t-1) := by
  intro T
  have hp := pushLaw_probability C (uniformLaw_probability (BitStrings N))
  have hcard : Fintype.card (BitStrings m) = 2^m := by simp [BitStrings,Fintype.card_pi]
  obtain ⟨y,hy,hclose⟩ := near_one_common_optimizer (circuitLaw C) hp hN hm hcard hm0
  have hclos := abs_lt.mp (hclose α hlo hhi)
  rw [show T = paddedProductSampler (b := 64) C (N := 64*N) le_rfl from rfl, padded_product_entropy]
  constructor
  · rintro ⟨q,hq,htv,h⟩
    have he := h.trans (hy.2.2 α hα q hq htv)
    norm_num
    linarith only [he,hclos.2]
  · intro h
    have he := h y hy.1 hy.2.1
    norm_num
    linarith only [he,hclos.1]

/-- The reverse map uses four copies and ignores the extra seed bits.
The smoothing radius and order refer to the final padded wire length. -/
theorem entropy_approximation_to_near_one {q m N : ℕ} (C : BitStrings q → BitStrings m)
    (hN : 64 ≤ N) (hSeed : 4*q ≤ N) (hOut : 4*m ≤ N) (hm : 0 < m)
    {α t : ℝ} (hα : 0 < α) (hlo : 1-inverseSquare N ≤ α) (hhi : α ≤ 1+inverseSquare N) :
    let T := paddedProductSampler (b := 4) C hSeed
    (t+1 < shannonEntropy (circuitLaw C) →
      smoothEntropyHigh (circuitLaw T) (inverseSquare N) α (4*t)) ∧
    (shannonEntropy (circuitLaw C) < t-1 →
      smoothEntropyLow (circuitLaw T) (inverseSquare N) α (4*t)) := by
  intro T
  have hp := pushLaw_probability T (uniformLaw_probability (BitStrings N))
  have hd : Fintype.card (BitStrings (4*m)) = 2^(4*m) := by simp [BitStrings,Fintype.card_pi]
  obtain ⟨y,hy,hclose⟩ := near_one_common_optimizer (circuitLaw T) hp hN
    (show 4*m ≤ 3*N by omega) hd (by omega)
  have ht : shannonEntropy (circuitLaw T) = 4*shannonEntropy (circuitLaw C) :=
    padded_product_entropy C hSeed
  have hc := abs_lt.mp (hclose α hlo hhi)
  rw [ht] at hc
  constructor
  · intro h
    refine ⟨y,hy.1,hy.2.1,?_⟩
    linarith only [h,hc.1]
  · intro h z hz htv
    have he := hy.2.2 α hα z hz htv
    linarith only [h,hc.2,he]

end
end SmoothEntropyRelease
