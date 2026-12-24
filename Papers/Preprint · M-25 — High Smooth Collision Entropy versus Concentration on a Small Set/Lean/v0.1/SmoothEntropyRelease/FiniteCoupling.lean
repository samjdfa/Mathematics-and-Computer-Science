import SmoothEntropyRelease.RobustProduct
import SmoothEntropyRelease.LeakageCriterion

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

def IsCoupling (p : X → ℝ) (q : Y → ℝ) (J : X → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ J x y) ∧ (∀ x, ∑ y, J x y = p x) ∧ (∀ y, ∑ x, J x y = q y)

theorem coupling_mass {p : X → ℝ} {q : Y → ℝ} {J : X → Y → ℝ}
    (hp : probability p) (hJ : IsCoupling p q J) : (∑ x, ∑ y, J x y) = 1 := by
  simpa only [hJ.2.1] using hp.2

def couplingMismatch [DecidableEq X] (J : X → X → ℝ) : ℝ :=
  ∑ x, ∑ y, if x = y then 0 else J x y

theorem couplingMismatch_eq [DecidableEq X] {p q : X → ℝ} {J : X → X → ℝ}
    (hp : probability p) (hJ : IsCoupling p q J) :
    couplingMismatch J = 1 - ∑ x, J x x := by
  classical
  have split (x : X) : (∑ y, if x = y then 0 else J x y) + J x x = ∑ y, J x y := by
    have he : (∑ y, if x = y then J x y else 0) = J x x := by simp [eq_comm]
    rw [← he, ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    by_cases h : x = y <;> simp [h]
  have h := sum_congr (s := (univ : Finset X)) rfl (fun x _ => split x)
  rw [sum_add_distrib, coupling_mass hp hJ] at h
  unfold couplingMismatch
  linarith

theorem variation_eq_overlap {p q : X → ℝ} (hp : probability p) (hq : probability q) :
    totalVariationMass p q = 1 - ∑ x, min (p x) (q x) := by
  have hm := mass_difference p q
  rw [hp.2, hq.2, sub_self] at hm
  have he (x : X) : min (p x) (q x) = p x - pos (p x - q x) := by
    rcases le_total (p x) (q x) with h | h
    · rw [min_eq_left h, pos, max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [min_eq_right h, pos, max_eq_left (sub_nonneg.mpr h)]
      ring
  simp_rw [he, sum_sub_distrib, hp.2]
  rw [variation_eq_average]
  change _ = 1 - (1 - lowerMass p q)
  linarith

def overlapCoupling [DecidableEq X] (p q : X → ℝ) (x y : X) : ℝ :=
  (if x = y then min (p x) (q x) else 0) +
    (p x - min (p x) (q x)) * (q y - min (p y) (q y)) /
      (1 - ∑ z, min (p z) (q z))

/-- A maximal finite coupling, including the identical-law endpoint.
The residual product has no mass on the diagonal. -/
theorem overlapCoupling_spec [DecidableEq X] {p q : X → ℝ}
    (hp : probability p) (hq : probability q) :
    IsCoupling p q (overlapCoupling p q) ∧
      couplingMismatch (overlapCoupling p q) = totalVariationMass p q := by
  let c := fun x => min (p x) (q x)
  let a := fun x => p x - c x
  let b := fun x => q x - c x
  let δ := 1 - ∑ x, c x
  have ha (x : X) : 0 ≤ a x := sub_nonneg.mpr (min_le_left _ _)
  have hb (x : X) : 0 ≤ b x := sub_nonneg.mpr (min_le_right _ _)
  have hc (x : X) : 0 ≤ c x := le_min (hp.1 x) (hq.1 x)
  have suma : ∑ x, a x = δ := by simp [a, δ, sum_sub_distrib, hp.2]
  have sumb : ∑ x, b x = δ := by simp [b, δ, sum_sub_distrib, hq.2]
  have hδ : 0 ≤ δ := suma ▸ sum_nonneg (fun x _ => ha x)
  have hJ (x y : X) : overlapCoupling p q x y =
      (if x = y then c x else 0) + a x * b y / δ := rfl
  have row (x : X) :
      (∑ y, overlapCoupling p q x y) = p x := by
    simp_rw [hJ, sum_add_distrib, ← sum_div, ← mul_sum, sumb]
    rw [show (∑ y, if x = y then c x else 0) = c x by simp [eq_comm]]
    by_cases hd : δ = 0
    · have hax := single_le_sum (fun z _ => ha z) (mem_univ x)
      rw [suma, hd] at hax
      have he : a x = 0 := le_antisymm hax (ha x)
      simp only [he, zero_mul, zero_div, add_zero]
      dsimp [a] at he
      linarith
    · rw [mul_div_cancel_right₀ _ hd]
      simp [a]
  have col (y : X) :
      (∑ x, overlapCoupling p q x y) = q y := by
    simp_rw [hJ, sum_add_distrib, ← sum_div, ← sum_mul, suma]
    rw [show (∑ x, if x = y then c x else 0) = c y by simp]
    by_cases hd : δ = 0
    · have hby := single_le_sum (fun z _ => hb z) (mem_univ y)
      rw [sumb, hd] at hby
      have he : b y = 0 := le_antisymm hby (hb y)
      simp only [he, mul_zero, zero_div, add_zero]
      dsimp [b] at he
      linarith
    · rw [mul_comm δ, mul_div_cancel_right₀ _ hd]
      simp [b]
  have hcouple : IsCoupling p q (overlapCoupling p q) :=
    ⟨fun x y => by rw [hJ]; exact add_nonneg (by split <;> simp [hc])
      (div_nonneg (mul_nonneg (ha x) (hb y)) hδ), row, col⟩
  refine ⟨hcouple, ?_⟩
  have diag (x : X) : overlapCoupling p q x x = c x := by
    rw [hJ, if_pos rfl]
    rcases le_total (p x) (q x) with h | h
    · simp [a, c, min_eq_left h]
    · simp [b, c, min_eq_right h]
  rw [couplingMismatch_eq hp hcouple, variation_eq_overlap hp hq]
  simp only [diag, c]

theorem variation_le_coupling_mismatch [DecidableEq X] {p q : X → ℝ} {J : X → X → ℝ}
    (hp : probability p) (hq : probability q) (hJ : IsCoupling p q J) :
    totalVariationMass p q ≤ couplingMismatch J := by
  rw [variation_eq_overlap hp hq, couplingMismatch_eq hp hJ]
  apply sub_le_sub_left
  apply sum_le_sum
  intro x _
  apply le_min
  · rw [← hJ.2.1 x]
    exact single_le_sum (fun y _ => hJ.1 x y) (mem_univ x)
  · rw [← hJ.2.2 x]
    exact single_le_sum (fun y _ => hJ.1 y x) (mem_univ x)

theorem sum_product_coordinates {A : Type*} [Fintype A] {n : ℕ}
    (f : Fin n → A → ℝ) :
    (∑ x : Fin n → A, ∏ i, f i (x i)) = ∏ i, ∑ x, f i x := by
  induction n with
  | zero => simp
  | succ n ih =>
      let split : (Fin (n + 1) → A) ≃ A × (Fin n → A) :=
        { toFun := fun x => (x 0, fun i => x i.succ)
          invFun := fun x => Fin.cons x.1 x.2
          left_inv := by intro x; funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
          right_inv := by intro x; rcases x with ⟨a, x⟩; simp }
      have h :
          (∑ x : Fin (n + 1) → A, ∏ i, f i (x i)) =
            ∑ y : A × (Fin n → A), f 0 y.1 * ∏ i, f i.succ (y.2 i) := by
        apply Fintype.sum_equiv split
        intro x
        rw [Fin.prod_univ_succ]
        rfl
      rw [h, Fintype.sum_prod_type, Fin.prod_univ_succ]
      simp_rw [← mul_sum, ih, ← sum_mul]

def tensorLaw {n : ℕ} (p : X → ℝ) (x : Fin n → X) : ℝ := ∏ i, p (x i)

theorem tensor_probability {p : X → ℝ} (hp : probability p) (n : ℕ) :
    probability (tensorLaw (n := n) p) :=
  ⟨fun _ => prod_nonneg fun i _ => hp.1 _, by simp [tensorLaw, sum_product_coordinates, hp.2]⟩

theorem tensor_coupling {p : X → ℝ} {q : Y → ℝ} {J : X → Y → ℝ}
    (hJ : IsCoupling p q J) (n : ℕ) :
    IsCoupling (tensorLaw (n := n) p) (tensorLaw (n := n) q)
      (fun x y => ∏ i, J (x i) (y i)) := by
  refine ⟨fun x y => prod_nonneg fun i _ => hJ.1 (x i) (y i), ?_, ?_⟩
  · intro x
    simp [tensorLaw, sum_product_coordinates, hJ.2.1]
  · intro y
    simp [tensorLaw, sum_product_coordinates, hJ.2.2]

theorem tensor_variation_le [DecidableEq X] {p q : X → ℝ}
    (hp : probability p) (hq : probability q) (n : ℕ) :
    totalVariationMass (tensorLaw (n := n) p) (tensorLaw (n := n) q) ≤
      1 - (1 - totalVariationMass p q) ^ n := by
  obtain ⟨hJ, hdelta⟩ := overlapCoupling_spec hp hq
  have hprod := tensor_coupling hJ n
  have h := variation_le_coupling_mismatch (tensor_probability hp n) (tensor_probability hq n) hprod
  rw [couplingMismatch_eq (tensor_probability hp n) hprod] at h
  have diag : (∑ x, overlapCoupling p q x x) = 1 - totalVariationMass p q := by
    rw [couplingMismatch_eq hp hJ] at hdelta
    linarith
  simpa [sum_product_coordinates, diag] using h

end
end SmoothEntropyRelease
