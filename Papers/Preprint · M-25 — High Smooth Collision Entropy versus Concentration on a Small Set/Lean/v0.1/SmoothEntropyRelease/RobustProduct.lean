import SmoothEntropyRelease.DistinguishedAtom

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem variation_triangle (p q r : X → ℝ) :
    totalVariationMass p r ≤ totalVariationMass p q + totalVariationMass q r := by
  unfold totalVariationMass
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro x _
  have h : r x - p x = (q x - p x) + (r x - q x) := by ring
  rw [h]
  exact abs_add_le _ _

def mixLaw (θ : ℝ) (p u : X → ℝ) : X → ℝ := fun x => (1 - θ) * p x + θ * u x

theorem mix_probability {p u : X → ℝ} (hp : probability p) (hu : probability u)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) : probability (mixLaw θ p u) := by
  refine ⟨fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr hθ') (hp.1 x))
    (mul_nonneg hθ (hu.1 x)), ?_⟩
  unfold mixLaw
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2, hu.2]
  ring

theorem mix_variation_le {p u : X → ℝ} (hp : probability p) (hu : probability u)
    {θ : ℝ} (hθ : 0 ≤ θ) : totalVariationMass (mixLaw θ p u) p ≤ θ := by
  have hpoint (x : X) :
      |p x - mixLaw θ p u x| ≤ θ * (p x + u x) := by
    rw [show p x - mixLaw θ p u x = θ * (p x - u x) by unfold mixLaw; ring,
      abs_mul, abs_of_nonneg hθ]
    apply mul_le_mul_of_nonneg_left _ hθ
    calc
      _ ≤ |p x| + |-u x| := abs_add_le _ _
      _ = _ := by rw [abs_neg, abs_of_nonneg (hp.1 x), abs_of_nonneg (hu.1 x)]
  have hsum := sum_le_sum (s := (univ : Finset X)) (fun x _ => hpoint x)
  simp only [← mul_sum, sum_add_distrib, hp.2, hu.2] at hsum
  unfold totalVariationMass
  linarith only [hsum]

theorem mix_full_support {p u : X → ℝ} (hp : probability p) (hu : ∀ x, 0 < u x)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    ∀ x, 0 < mixLaw θ p u x := by
  intro x
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hθ') (hp.1 x)) (mul_pos hθ (hu x))

def conditionOn (p : X → ℝ) (A : Finset X) : X → ℝ :=
  fun x => if x ∈ A then p x / groupMass A p else 0

theorem conditioning_probability {p : X → ℝ} (hp : probability p) (A : Finset X)
    (hA : 0 < groupMass A p) : probability (conditionOn p A) := by
  refine ⟨?_, ?_⟩
  · intro x
    unfold conditionOn
    split
    · exact div_nonneg (hp.1 x) hA.le
    · exact le_rfl
  · unfold conditionOn
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div]
    exact div_self hA.ne'

theorem conditioning_variation {p : X → ℝ} (hp : probability p) (A : Finset X)
    (hm : 0 < groupMass A p) :
    totalVariationMass p (conditionOn p A) = 1 - groupMass A p := by
  let q := conditionOn p A
  have hq := conditioning_probability hp A hm
  have hA : groupMass A p ≤ 1 := by
    unfold groupMass
    calc
      _ ≤ ∑ x, p x := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hp.1 x
      _ = 1 := hp.2
  have hl (x : X) : pos (p x - q x) = if x ∈ A then 0 else p x := by
    by_cases hx : x ∈ A
    · have hd : p x ≤ p x / groupMass A p := (le_div_iff₀ hm).2
        (by nlinarith only [mul_nonneg (hp.1 x) (sub_nonneg.mpr hA)])
      simp [q, conditionOn, hx, pos, max_eq_right (sub_nonpos.mpr hd)]
    · simp [q, conditionOn, hx, pos, max_eq_left (hp.1 x)]
  have hsum : lowerMass p q = groupMass Aᶜ p := by
    unfold lowerMass groupMass
    simp_rw [hl]
    simp [sum_filter, mem_compl]
  have hcomp := sum_compl_add_sum A p
  change groupMass Aᶜ p + groupMass A p = _ at hcomp
  rw [hp.2] at hcomp
  have hs := mass_difference p q
  rw [hp.2, hq.2, sub_self] at hs
  have hv := variation_eq_average p q
  change totalVariationMass p q = _
  linarith only [hs, hv, hsum, hcomp]

theorem collision_le_largest {p : X → ℝ} (hp : probability p) {M : ℝ}
    (cap : ∀ x, p x ≤ M) : collisionMass p ≤ M := by
  unfold collisionMass
  calc
    _ ≤ ∑ x, p x * M :=
      sum_le_sum fun x _ => by simpa [pow_two] using mul_le_mul_of_nonneg_left (cap x) (hp.1 x)
    _ = _ := by rw [← sum_mul, hp.2, one_mul]

/-- The high side of the finite-product lemma after the first tail
estimate: conditioning on the lower bound on self-information gives
the smooth collision witness, even after mixing uniform mass. -/
theorem product_high_witness {p u : X → ℝ} (hp : probability p) (hu : probability u)
    (A : Finset X) {ξ θ ε α : ℝ} (hξ : 0 ≤ ξ) (hξ' : ξ < 1)
    (hθ : 0 ≤ θ) (hallow : ξ + θ ≤ ε)
    (mass : 1 - ξ ≤ groupMass A p) (atom : ∀ x ∈ A, p x ≤ α) :
    ∃ q, probability q ∧ totalVariationMass (mixLaw θ p u) q ≤ ε ∧
      collisionMass q ≤ α / (1 - ξ) := by
  have hM := (sub_pos.mpr hξ').trans_le mass
  let q := conditionOn p A
  have hq := conditioning_probability hp A hM
  refine ⟨q, hq, ?_, collision_le_largest hq ?_⟩
  · have h := variation_triangle (mixLaw θ p u) p q
    have h₁ := mix_variation_le hp hu hθ
    have h₂ := conditioning_variation hp A hM
    change totalVariationMass p q = _ at h₂
    linarith only [h, h₁, h₂, mass, hallow]
  · intro x
    by_cases hx : x ∈ A
    · simp only [q, conditionOn, if_pos hx]
      exact (div_le_div_of_nonneg_right (atom x hx) hM.le).trans
        (div_le_div_of_nonneg_left ((hp.1 x).trans (atom x hx)) (sub_pos.mpr hξ') mass)
    · simp only [q, conditionOn, if_neg hx]
      have hA : A.Nonempty := by
        by_contra! he
        have hzero : A = ∅ := not_nonempty_iff_eq_empty.mp he
        simp [hzero, groupMass] at hM
      obtain ⟨x, hx⟩ := hA
      exact div_nonneg ((hp.1 x).trans (atom x hx)) (sub_nonneg.mpr hξ'.le)

/-- The low side survives any redistribution of mass up to 1-ε. A
single small set carrying almost all product probability forces a
uniform lower bound on the collision sum of every such witness. -/
theorem product_low_collision {p u q : X → ℝ} (hp : probability p)
    (hu : probability u) (hq : probability q) (A : Finset X) {ξ θ ε M : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hε : 0 < ε) (hsmall : ξ + θ ≤ ε / 2)
    (mass : 1 - ξ ≤ groupMass A p) (size : (A.card : ℝ) ≤ M)
    (close : totalVariationMass (mixLaw θ p u) q ≤ 1 - ε) :
    (ε / 2) ^ 2 / M ≤ collisionMass q := by
  have hmix := mix_probability hp hu hθ hθ'
  have hmv := mix_variation_le hp hu hθ
  have hlost := group_mass_le_variation A hp hmix
  have hlost' : totalVariationMass p (mixLaw θ p u) ≤ θ := by
    unfold totalVariationMass at *
    simpa only [abs_sub_comm] using hmv
  have hqmass := group_mass_le_variation A hmix hq
  have lower : ε / 2 ≤ groupMass A q := by linarith
  have hA : 0 < A.card := by
    by_contra! hz
    have he : A = ∅ := card_eq_zero.mp (by omega)
    rw [he] at lower
    simp [groupMass] at lower
    linarith
  have hAc : 0 < (A.card : ℝ) := by exact_mod_cast hA
  have hsq := pow_le_pow_left₀ (show 0 ≤ ε / 2 by positivity) lower 2
  calc
    _ ≤ (ε / 2) ^ 2 / (A.card : ℝ) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hAc size
    _ ≤ (groupMass A q) ^ 2 / (A.card : ℝ) := div_le_div_of_nonneg_right hsq hAc.le
    _ ≤ ∑ x ∈ A, q x ^ 2 := sum_square_ge_mean A q hA
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

end
end SmoothEntropyRelease
