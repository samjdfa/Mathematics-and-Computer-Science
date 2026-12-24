import Mathlib

namespace ConditionalKolmogorov

open scoped Classical

/-- UNCHECKED. Half the finite L¹ distance of two probability mass functions. -/
noncomputable def variation {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (∑ x, |p x - q x|) / 2

/-- UNCHECKED. The total variation budget for replacing two independent
marginals adds. Iteration gives the product estimate in thm:window. -/
theorem variation_product_le {α β : Type*} [Fintype α] [Fintype β]
    (p q : α → ℝ) (r s : β → ℝ) (hq : ∀ x, 0 ≤ q x) (hr : ∀ y, 0 ≤ r y)
    (hq' : ∑ x, q x = 1) (hr' : ∑ y, r y = 1) :
    variation (fun z : α × β => p z.1 * r z.2) (fun z => q z.1 * s z.2) ≤
      variation p q + variation r s := by
  unfold variation
  have h : (∑ z : α × β, |p z.1 * r z.2 - q z.1 * s z.2|) ≤
      (∑ x, |p x - q x|) + ∑ y, |r y - s y| := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ x, ∑ y, (|p x - q x| * r y + q x * |r y - s y|) := by
        apply Finset.sum_le_sum
        intro x _
        apply Finset.sum_le_sum
        intro y _
        have he : p x * r y - q x * s y = (p x - q x) * r y + q x * (r y - s y) := by ring
        rw [he]
        simpa [abs_mul, abs_of_nonneg (hq x), abs_of_nonneg (hr y)] using
          abs_add_le ((p x - q x) * r y) (q x * (r y - s y))
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hq', hr',
          mul_one, one_mul]
  linarith

/-- UNCHECKED. A fair bit and its observation have half the channel distance
from the law where the bit is independent of the mixture (thm:window). -/
theorem variation_low_channel {α : Type*} [Fintype α] (p₀ p₁ : α → ℝ) :
    variation (fun z : Bool × α => (if z.1 then p₁ z.2 else p₀ z.2) / 2)
      (fun z => (p₀ z.2 + p₁ z.2) / 4) = variation p₀ p₁ / 2 := by
  unfold variation
  rw [Fintype.sum_prod_type]
  rw [show ∀ f : Bool → ℝ, (∑ b, f b) = f false + f true from fun f => by
    rw [show (Finset.univ : Finset Bool) = {false, true} by decide]
    simp]
  simp only [Bool.false_eq_true, if_false, if_true]
  have h₀ (x : α) : p₀ x / 2 - (p₀ x + p₁ x) / 4 = (p₀ x - p₁ x) / 4 := by ring
  have h₁ (x : α) : p₁ x / 2 - (p₀ x + p₁ x) / 4 = -(p₀ x - p₁ x) / 4 := by ring
  simp only [h₀, h₁, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  ring

/-- UNCHECKED. Conditioning on a positive-mass event removes exactly the
discarded mass in total variation. -/
theorem variation_condition {α : Type*} [Fintype α] (p : α → ℝ) (E : α → Prop)
    (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1)
    (hpos : 0 < ∑ x, if E x then p x else 0) :
    variation p (fun x => if E x then p x / (∑ y, if E y then p y else 0) else 0) =
      1 - ∑ x, if E x then p x else 0 := by
  let k : ℝ := ∑ x, if E x then p x else 0
  change variation p (fun x => if E x then p x / k else 0) = 1 - k
  have hk : 0 < k := hpos
  have hk₁ : k ≤ 1 := by
    rw [← ht]
    exact Finset.sum_le_sum fun x _ => by split <;> simp [hp x]
  have hpoint (x : α) : |p x - (if E x then p x / k else 0)| =
      (if E x then p x else 0) * (k⁻¹ - 1) + (p x - (if E x then p x else 0)) := by
    by_cases hx : E x
    · have hh : p x ≤ p x / k := (le_div_iff₀ hk).mpr
        (by simpa using mul_le_mul_of_nonneg_left hk₁ (hp x))
      simp only [if_pos hx, abs_of_nonpos (sub_nonpos.mpr hh), div_eq_mul_inv]
      ring
    · simp [hx, abs_of_nonneg (hp x)]
  unfold variation
  simp only [hpoint, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ht]
  change (k * (k⁻¹ - 1) + (1 - k)) / 2 = 1 - k
  rw [mul_sub, mul_inv_cancel₀ hk.ne', mul_one]
  ring

/-- UNCHECKED. The more likely bit for a paired observation, with ties
assigned to zero. -/
noncomputable def likelyBit {α : Type*} (p₀ p₁ : α → ℝ) (x : α) : Bool :=
  if p₀ x < p₁ x then true else false

/-- UNCHECKED. Maximum-likelihood error for a fair bit, the high-channel
replacement estimate in thm:window. -/
theorem likelyBit_error {α : Type*} [Fintype α] (p₀ p₁ : α → ℝ)
    (h₀ : ∑ x, p₀ x = 1) (h₁ : ∑ x, p₁ x = 1) :
    (∑ x, if likelyBit p₀ p₁ x then p₀ x / 2 else p₁ x / 2) =
      (1 - variation p₀ p₁) / 2 := by
  have he (x : α) :
      (if likelyBit p₀ p₁ x then p₀ x / 2 else p₁ x / 2) =
        (p₀ x + p₁ x - |p₀ x - p₁ x|) / 4 := by
    unfold likelyBit
    by_cases hh : p₀ x < p₁ x
    · rw [if_pos hh, abs_of_nonpos (sub_nonpos.mpr hh.le)]
      simp
      ring
    · rw [if_neg hh, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hh))]
      simp
      ring
  unfold variation
  simp only [he, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, h₀, h₁]
  ring

/-- UNCHECKED. Variation controls the probability of every event, for
normalized finite masses. -/
theorem event_difference_le_variation {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) (E : α → Prop) :
    (∑ x, if E x then p x else 0) - (∑ x, if E x then q x else 0) ≤ variation p q := by
  have hzero : (∑ x, (p x - q x)) = 0 := by rw [Finset.sum_sub_distrib, hp, hq, sub_self]
  have hsum : (∑ x, (if E x then p x else 0) - (if E x then q x else 0)) ≤
      ∑ x, (|p x - q x| + (p x - q x)) / 2 := by
    apply Finset.sum_le_sum
    intro x _
    split <;> rename_i h
    · rw [if_pos h]
      linarith [le_abs_self (p x - q x)]
    · rw [if_neg h]
      linarith [neg_le_abs (p x - q x)]
  rw [← Finset.sum_sub_distrib]
  simp only [← Finset.sum_div, Finset.sum_add_distrib, hzero, add_zero] at hsum
  exact hsum

/-- UNCHECKED. Finite union bound for the catalogue, before transferring
back to the original experiment. -/
theorem catalogue_union_bound {α ι : Type*} [Fintype α] [Fintype ι]
    (p : α → ℝ) (hp : ∀ x, 0 ≤ p x) (bad : ι → α → Prop) (ε : ℝ)
    (hbad : ∀ i, (∑ x, if bad i x then p x else 0) ≤ ε) :
    (∑ x, if ∃ i, bad i x then p x else 0) ≤ (Fintype.card ι : ℝ) * ε := by
  calc
    _ ≤ ∑ x, ∑ i, if bad i x then p x else 0 := by
      apply Finset.sum_le_sum
      intro x _
      split
      · rename_i he
        obtain ⟨i, hi⟩ := he
        simpa only [if_pos hi] using
          (Finset.single_le_sum (s := Finset.univ)
            (f := fun j => if bad j x then p x else 0)
            (fun j _ => by split <;> simp [hp x]) (Finset.mem_univ i))
      · exact Finset.sum_nonneg fun i _ => by split <;> simp [hp x]
    _ = ∑ i, ∑ x, if bad i x then p x else 0 := Finset.sum_comm
    _ ≤ ∑ i : ι, ε := Finset.sum_le_sum fun i _ => hbad i
    _ = _ := by simp [nsmul_eq_mul]

end ConditionalKolmogorov
