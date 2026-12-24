import SmoothEntropyRelease.MarkedCounter

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

def collisionPromiseHigh {X : Type*} [Fintype X] (p : X → ℝ) (ρ τ : ℝ) : Prop :=
  ∃ q : X → ℝ, probability q ∧ totalVariationMass p q ≤ ρ ∧ collisionMass q ≤ τ/2

def collisionPromiseLow {X : Type*} [Fintype X] (p : X → ℝ) (ρ τ : ℝ) : Prop :=
  ∀ q : X → ℝ, probability q → totalVariationMass p q ≤ ρ → 2*τ ≤ collisionMass q

theorem collision_promises_common_radius {X : Type*} [Fintype X] (p : X → ℝ) {ρY ρ ρN τ : ℝ}
    (hy : ρY ≤ ρ) (hn : ρ ≤ ρN) :
    (collisionPromiseHigh p ρY τ → collisionPromiseHigh p ρ τ) ∧
    (collisionPromiseLow p ρN τ → collisionPromiseLow p ρ τ) := by
  constructor
  · rintro ⟨q,hq,htv,hc⟩
    exact ⟨q,hq,htv.trans hy,hc⟩
  · intro h q hq htv
    exact h q hq (htv.trans hn)

theorem fiberCount_law {N m : ℕ} (C : BitStrings N → BitStrings m) :
    (fun x => (fiberCount C x : ℝ)/Fintype.card (BitStrings N)) = circuitLaw C := by
  funext x
  unfold circuitLaw pushLaw uniformLaw uniformHeight
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem collision_optimizer_exists {X : Type*} [Fintype X] [Nonempty X]
    (p : X → ℝ) (hp : probability p) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ q, IsSmoothMinimum p ρ q := by
  let w := uniformHeight X
  have hw := uniformLaw_probability X
  have hw₀ : 0 ≤ w := hw.1 (Classical.choice inferInstance)
  have hW : ∑ _ : X, w = 1 := hw.2
  have hw₁ : w ≤ 1 := by
    rw [← hW]
    exact single_le_sum (fun x _ => hw₀) (mem_univ (Classical.choice inferInstance))
  have h := smoothing_clipping p hp.1 hp.2 hW hw₀ hw₁ (R := ρ)
  by_cases hU : excess p w ≤ ρ
  · exact ⟨_,(h.2.1 hU).1⟩
  · obtain ⟨⟨l,⟨hl,hlw,hdef⟩,_⟩,⟨u,⟨hwu,hu,hex⟩,_⟩,hopt⟩ :=
      h.2.2 hρ (lt_of_not_ge hU)
    exact ⟨_,hopt l u hl hlw hwu hdef hex⟩

/-- The fixed-radius mathematical decision on the actual marked
counter. The positive and complementary path signs refer to the same
finite affine estimates and the same list of rational heights. -/
theorem interior_collision_oracle_decision {N m c d t : ℕ}
    (C : BitStrings N → BitStrings m) (hc : 0 < c) (hcd : c < d) (ht : t < m) :
    let ρ := (c : ℝ)/d
    let τ := 1/(2 : ℝ)^t
    let p := circuitLaw C
    ∃ high low : SignedPaths,
      (collisionPromiseHigh p ρ τ → 0 < high.value ∧ low.value ≤ 0) ∧
      (collisionPromiseLow p ρ τ → 0 < low.value ∧ high.value ≤ 0) := by
  intro ρ τ p
  let D := (2 : ℝ)^m
  let β := 1/(64*D^2)
  let n := fiberRepetitions N β
  let z := fiberTapeBits N n
  let hn : 0 < n := by unfold n fiberRepetitions; omega
  let estimate := probabilityEstimate (B := fiberSamplingB (1/8)) C hn
  let w := binaryCeiling d
  have hd : 0 < d := hc.trans hcd
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hr : d ≤ 2^w := Nat.find_spec _
  have hρ : 0 < ρ := div_pos (by exact_mod_cast hc) hd'
  have hp : probability p := pushLaw_probability C (uniformLaw_probability (BitStrings N))
  have hCard : Fintype.card (BitStrings m) = 2^m := by simp [BitStrings,Fintype.card_pi]
  have hD : (Fintype.card (BitStrings m) : ℝ) = D := by simp [D,hCard]
  obtain ⟨q,hq⟩ := collision_optimizer_exists p hp hρ
  have hβ : ∀ x, badCoins (uniformLaw (BitStrings z)) (p x) (9/8) (estimate x) ≤
      1/(64*(Fintype.card (BitStrings m) : ℝ)^2) := by
    rw [hD]
    intro x
    have hx := (marked_counter_budget C).2 x
    rw [fiberCount_law C] at hx
    exact hx
  have hcap : 1/(Fintype.card (BitStrings m) : ℝ) ≤ τ/2 := by
    rw [hD]
    unfold D τ
    rw [div_div_eq_mul_div,one_mul,← pow_succ]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ht)
  obtain ⟨L,hL,hHi,hLo⟩ := marked_grid_decision p q hp.1 hp.2 (uniformLaw (BitStrings z)) estimate
    (uniformLaw_probability _).1 (uniformLaw_probability _).2 hCard hc hcd hr
    (show 0 < τ by unfold τ; positivity) hcap hq hβ
  by_cases hL0 : L = 0
  · have hNoLow : ¬ collisionPromiseLow p ρ τ := by
      intro h
      obtain ⟨j,hj,_⟩ := hLo (h q ⟨hq.1,hq.2.1⟩ hq.2.2.1)
      omega
    exact ⟨SignedPaths.natural 1,SignedPaths.natural 0,
      fun _ => by simp [SignedPaths.natural_value],fun h => (hNoLow h).elim⟩
  · obtain ⟨A,B,hA,hB⟩ := marked_grid_path_signs C estimate L c d t (Nat.pos_of_ne_zero hL0) hd
    rw [fiberCount_law C] at hA hB
    refine ⟨B,A,?_ ,?_⟩
    · rintro ⟨v,hv,hvs,hvc⟩
      have hhigh : collisionMass q ≤ τ/2 := (hq.2.2.2 v hv.1 hv.2 hvs).trans hvc
      have hall := hHi hhigh
      have hnb : ∀ i : Fin L, oracleDual p ρ ((8/9 : ℝ)^i.val) (9/8)
          (uniformLaw (BitStrings z)) estimate ≤ τ := fun i => (hall i i.isLt).trans (by positivity)
      exact ⟨hB.mpr hnb,le_of_not_gt (fun h => by
        obtain ⟨i,hi⟩ := hA.mp h
        exact (not_lt_of_ge (hnb i)) hi)⟩
    · intro h
      obtain ⟨i,hi,his⟩ := hLo (h q ⟨hq.1,hq.2.1⟩ hq.2.2.1)
      let j : Fin L := ⟨i,hi⟩
      exact ⟨hA.mpr ⟨j,his⟩,le_of_not_gt (fun h => (not_lt_of_ge (hB.mp h j)) his)⟩

end
end SmoothEntropyRelease
