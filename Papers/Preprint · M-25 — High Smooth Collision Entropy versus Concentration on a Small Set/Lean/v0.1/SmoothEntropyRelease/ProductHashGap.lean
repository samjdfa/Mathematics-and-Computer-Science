import SmoothEntropyRelease.PublicContinuity

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

variable {X Y H : Type*} [Fintype X] [Fintype Y] [Fintype H]

def tensorBox [DecidableEq X] (A : Finset X) (b : ℕ) : Finset (Fin b → X) :=
  univ.filter fun x => ∀ j, x j ∈ A

theorem tensorBox_card [DecidableEq X] (A : Finset X) (b : ℕ) :
    (tensorBox A b).card = A.card ^ b := by
  classical
  let e : tensorBox A b ≃ (Fin b → A) where
    toFun x i := ⟨x.val i, (mem_filter.mp x.property).2 i⟩
    invFun x := ⟨fun i => (x i).val, mem_filter.mpr ⟨mem_univ _, fun i => (x i).property⟩⟩
    left_inv x := by apply Subtype.ext; rfl
    right_inv x := by rfl
  simpa [Fintype.card_pi] using Fintype.card_congr e

theorem tensorBox_mass [DecidableEq X] (A : Finset X) (p : X → ℝ) (b : ℕ) :
    groupMass (tensorBox A b) (tensorLaw p) = groupMass A p ^ b := by
  unfold groupMass tensorBox tensorLaw
  rw [sum_filter]
  have point (x : Fin b → X) :
      (if ∀ j, x j ∈ A then ∏ j, p (x j) else 0) = ∏ j, if x j ∈ A then p (x j) else 0 := by
    by_cases h : ∀ j, x j ∈ A
    · simp [h]
    · push_neg at h
      obtain ⟨j, hj⟩ := h
      rw [if_neg (fun h => hj (h j))]
      exact (prod_eq_zero (mem_univ j) (if_neg hj)).symm
  simp_rw [point, sum_product_coordinates, ← sum_filter, filter_mem_eq_inter, univ_inter, prod_const,
    card_univ, Fintype.card_fin]

theorem tensor_collision (p : X → ℝ) (b : ℕ) :
    collisionMass (tensorLaw (n := b) p) = collisionMass p ^ b := by
  unfold collisionMass tensorLaw
  simp_rw [pow_two, ← prod_mul_distrib, sum_product_coordinates, prod_const, card_univ,
    Fintype.card_fin]

theorem tensor_shannon {p : X → ℝ} (hp : probability p) (b : ℕ) :
    shannonEntropy (tensorLaw (n := b) p) = b * shannonEntropy p := by
  classical
  have point (x : Fin b → X) :
      tensorLaw p x * Real.log (tensorLaw p x) =
        ∑ j, tensorLaw p x * Real.log (p (x j)) := by
    by_cases h : ∃ i, p (x i) = 0
    · obtain ⟨i, hi⟩ := h
      have hzero : tensorLaw p x = 0 := prod_eq_zero (mem_univ i) hi
      simp [hzero]
    · push_neg at h
      unfold tensorLaw
      rw [Real.log_prod (fun i _ => h i), mul_sum]
  have weighted (j : Fin b) :
      (∑ x : Fin b → X, tensorLaw p x * Real.log (p (x j))) = ∑ y, p y * Real.log (p y) := by
    let f (i : Fin b) (y : X) := if i = j then p y * Real.log (p y) else p y
    have q (x : Fin b → X) :
        tensorLaw p x * Real.log (p (x j)) = ∏ i, f i (x i) := by
      unfold tensorLaw
      rw [← prod_erase_mul (s := univ) _ (mem_univ j), mul_assoc]
      rw [← prod_erase_mul (s := univ) (fun i => f i (x i)) (mem_univ j)]
      have hor : (∏ i ∈ univ.erase j, p (x i)) = ∏ i ∈ univ.erase j, f i (x i) := by
        apply prod_congr rfl
        intro i hi
        simp [f, (mem_erase.mp hi).1]
      simp [hor, f]
    simp_rw [q, sum_product_coordinates]
    rw [prod_eq_single j]
    · simp [f]
    · intro i _ hi
      simp [f, hi, hp.2]
    · simp
  rw [shannon_cost_identity, shannon_cost_identity]
  simp only [point]
  rw [sum_comm]
  simp [weighted, mul_div_assoc, mul_neg]

def publicProductHash [DecidableEq Y] (b : ℕ) (hash : H → (Fin b → X) → Y) (p : X → ℝ) :
    H × Y → ℝ := publicLaw hash (tensorLaw p)

theorem productHash_collision [DecidableEq Y] [Nonempty H] [Nonempty Y]
    {p : X → ℝ} (hp : probability p) (b t : ℕ)
    (hash : H → (Fin b → X) → Y) (hY : Fintype.card Y = 2 ^ (b * t))
    (off : ∀ x x', x ≠ x' →
      (∑ h : H, if hash h x = hash h x' then (1 : ℝ) else 0) =
        (Fintype.card H : ℝ) / (Fintype.card Y : ℝ))
    (hc : collisionMass p ≤ (1 : ℝ) / 2 ^ (t + 1)) :
    (Fintype.card (H × Y) : ℝ) * collisionMass (publicProductHash b hash p) ≤
      1 + (1 : ℝ) / 2 ^ b := by
  rw [publicProductHash, public_collision_identity hash (tensor_probability hp b) off, tensor_collision]
  have hY' : (Fintype.card Y : ℝ) = 2 ^ (b * t) := by exact_mod_cast hY
  have hnon : 0 ≤ collisionMass p := sum_nonneg fun _ _ => sq_nonneg _
  have hpw := pow_le_pow_left₀ hnon hc b
  have hmul : 0 ≤ (Fintype.card Y : ℝ) - 1 := by
    rw [hY']
    exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hh : (2 : ℝ) ^ (b * t) * (1 / 2 ^ (t + 1)) ^ b = 1 / 2 ^ b := by
    rw [div_pow, one_pow, ← pow_mul, ← pow_mul, Nat.add_mul, Nat.one_mul, pow_add, Nat.mul_comm b t]
    field_simp
  calc
    _ ≤ 1 + ((Fintype.card Y : ℝ) - 1) * (1 / 2 ^ (t + 1)) ^ b :=
      add_le_add_left (mul_le_mul_of_nonneg_left hpw hmul) _
    _ ≤ 1 + (Fintype.card Y : ℝ) * (1 / 2 ^ (t + 1)) ^ b :=
      add_le_add_left (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)) _
    _ = _ := by rw [hY', hh]

theorem productHash_event [DecidableEq X] [DecidableEq Y] [Nonempty H] [Nonempty Y]
    (p : X → ℝ) (hp : probability p) {b t : ℕ} (ht : 0 < t)
    (hash : H → (Fin b → X) → Y) (hY : Fintype.card Y = 2 ^ (b * t))
    (A : Finset X) (hA : A.card ≤ 2 ^ (t - 1)) {η : ℝ} (hη : η ≤ 1)
    (mass : 1 - η ≤ groupMass A p) :
    ∃ E : Finset (H × Y), (1 - η) ^ b ≤ groupMass E (publicProductHash b hash p) ∧
      groupMass E (fun _ => uniformHeight (H × Y)) ≤ (1 : ℝ) / 2 ^ b := by
  let S := tensorBox A b
  let E := publicImage hash S
  have h₁ := publicImage_mass hash (tensor_probability hp b) S
  have h₂ := publicImage_card hash S
  have hC : (0 : ℝ) < Fintype.card H := by positivity
  have hD : (0 : ℝ) < Fintype.card Y := by positivity
  have hbound : (S.card : ℝ) ≤ (2 : ℝ) ^ ((t - 1) * b) := by
    rw [tensorBox_card, pow_mul]
    exact_mod_cast (pow_le_pow_left' hA b)
  have hr : (2 : ℝ) ^ ((t - 1) * b) / (Fintype.card Y : ℝ) = 1 / 2 ^ b := by
    rw [hY, Nat.cast_pow, Nat.cast_ofNat, show b * t = (t - 1) * b + b by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.mul_comm], pow_add]
    field_simp
  refine ⟨E, (pow_le_pow_left₀ (sub_nonneg.mpr hη) mass b).trans ?_, ?_⟩
  · simpa [S, tensorBox_mass, publicProductHash, E] using h₁
  · unfold groupMass uniformHeight
    simp only [sum_const, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
    have h₂' : (E.card : ℝ) ≤ (Fintype.card H : ℝ) * (S.card : ℝ) := by exact_mod_cast h₂
    calc
      _ ≤ ((Fintype.card H : ℝ) * S.card) * (1 / ((Fintype.card H : ℝ) * Fintype.card Y)) :=
        mul_le_mul_of_nonneg_right h₂' (by positivity)
      _ = (S.card : ℝ) / (Fintype.card Y : ℝ) := by field_simp
      _ ≤ _ := hr ▸ div_le_div_of_nonneg_right hbound hD.le

end
end SmoothEntropyRelease
