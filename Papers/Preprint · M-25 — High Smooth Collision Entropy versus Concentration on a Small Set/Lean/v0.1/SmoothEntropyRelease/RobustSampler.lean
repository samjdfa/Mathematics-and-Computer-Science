import SmoothEntropyRelease.RobustProductParameters
import SmoothEntropyRelease.ToeplitzReduction

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

def uniformLaw (X : Type*) [Fintype X] : X → ℝ := fun _ => uniformHeight X

theorem uniformLaw_probability (X : Type*) [Fintype X] [Nonempty X] :
    probability (uniformLaw X) := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by positivity
  refine ⟨fun _ => by unfold uniformLaw uniformHeight; positivity, ?_⟩
  simp [uniformLaw, uniformHeight, h]

theorem uniform_tensor {X : Type*} [Fintype X] [Nonempty X] (r : ℕ) :
    uniformLaw (Fin r → X) = tensorLaw (uniformLaw X) := by
  funext x
  simp [uniformLaw, uniformHeight, tensorLaw, Fintype.card_pi, Nat.cast_pow, one_div_pow]

theorem finite_push_product {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (C : X → Y) (p : X → ℝ) (r : ℕ) :
    pushLaw (fun x : Fin r → X => fun i => C (x i)) (tensorLaw p) =
      tensorLaw (pushLaw C p) := by
  classical
  funext y
  unfold pushLaw tensorLaw
  have split (x : Fin r → X) :
      (if (fun i => C (x i)) = y then ∏ i, p (x i) else 0) =
        ∏ i, if C (x i) = y i then p (x i) else 0 := by
    by_cases h : (fun i => C (x i)) = y
    · have he (i : Fin r) := congrFun h i
      simp [h, he]
    · have conflict : ∃ i, C (x i) ≠ y i := by
        by_contra! he
        exact h (funext he)
      obtain ⟨i, hi⟩ := conflict
      rw [if_neg h, prod_eq_zero (mem_univ i) (if_neg hi)]
  simp_rw [split, sum_product_coordinates]

private def prefixBitEquiv (a b : ℕ) : BitStrings (a + b) ≃ BitStrings a × BitStrings b where
  toFun x := (fun j => x (j.castAdd b), fun j => x (j.natAdd a))
  invFun x := Fin.addCases x.1 x.2
  left_inv x := by
    funext j
    refine Fin.addCases ?_ ?_ j <;> intro i <;> simp
  right_inv x := by rcases x with ⟨a, b⟩; simp

def takeBits {n a : ℕ} (h : a ≤ n) (x : BitStrings n) : BitStrings a :=
  fun j => x (j.castLE h)

theorem uniform_takeBits {n a : ℕ} (h : a ≤ n) :
    pushLaw (takeBits h) (uniformLaw (BitStrings n)) = uniformLaw (BitStrings a) := by
  let b := n - a
  have hn : a + b = n := Nat.add_sub_of_le h
  let cast : BitStrings n ≃ BitStrings (a + b) :=
    { toFun := fun x j => x (j.cast hn)
      invFun := fun x j => x (j.cast hn.symm)
      left_inv := by intro x; funext j; rfl
      right_inv := by intro x; funext j; rfl }
  let e := cast.trans (prefixBitEquiv a b)
  have he (x : BitStrings n) : (e x).1 = takeBits h x := by
    funext i
    rfl
  have hcard : (Fintype.card (BitStrings n) : ℝ) =
      (Fintype.card (BitStrings a) : ℝ) * (Fintype.card (BitStrings b) : ℝ) := by
    exact_mod_cast (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  funext y
  unfold pushLaw uniformLaw uniformHeight
  have hsum :
      (∑ x : BitStrings n, if takeBits h x = y then 1 / (Fintype.card (BitStrings n) : ℝ) else 0) =
        ∑ z : BitStrings a × BitStrings b, if z.1 = y then 1 / (Fintype.card (BitStrings n) : ℝ) else 0 := by
    apply Fintype.sum_equiv e
    intro x
    rw [he]
  rw [hsum, Fintype.sum_prod_type, hcard]
  have each (x : BitStrings a) :
      (∑ _j : BitStrings b, if x = y then (1 : ℝ) /
        ((Fintype.card (BitStrings a) : ℝ) * Fintype.card (BitStrings b)) else 0) =
        if x = y then 1 / (Fintype.card (BitStrings a) : ℝ) else 0 := by
    by_cases hi : x = y
    · simp [hi]
      field_simp
    · simp [hi]
  simp [each]

theorem pushLaw_comp {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C] (f : A → B) (g : B → C) (p : A → ℝ) :
    pushLaw g (pushLaw f p) = pushLaw (g ∘ f) p := by
  funext y
  unfold pushLaw
  have h (z : B) :
      (if g z = y then ∑ x, if f x = z then p x else 0 else 0) =
        ∑ x, if f x = z ∧ g z = y then p x else 0 := by
    by_cases he : g z = y <;> simp [he]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (f x)]
  · simp
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

def robustDataOutput {q ℓ s r : ℕ} (C : BitStrings q → BitStrings ℓ)
    (hq : q ≤ s) (hℓ : ℓ ≤ s) (data : Fin r → BitStrings s) (branch : Bool) :
    BitStrings (r * ℓ) :=
  if branch then takeBits (Nat.mul_le_mul_left r hℓ) (concatenateBits r s data)
  else concatenateBits r ℓ (fun j => C (takeBits hq (data j)))

private theorem uniform_concat (r s : ℕ) :
    pushLaw (concatenateBits r s) (uniformLaw (Fin r → BitStrings s)) =
      uniformLaw (BitStrings (r * s)) := by
  funext y
  have hc := Fintype.card_congr (concatenateBits r s)
  unfold pushLaw uniformLaw uniformHeight
  rw [hc, sum_eq_single ((concatenateBits r s).symm y)]
  · simp
  · intro x _ hx
    have he : concatenateBits r s x ≠ y := fun he => hx ((concatenateBits r s).apply_eq_iff_eq_symm_apply.mp he)
    simp [he]
  · simp

/-- The two branches of the actual data sampler have exactly the
claimed laws, even though both branches share the same data wires. -/
theorem robust_data_branches {q ℓ s r : ℕ} (C : BitStrings q → BitStrings ℓ)
    (hq : q ≤ s) (hℓ : ℓ ≤ s) :
    pushLaw (fun data : Fin r → BitStrings s => robustDataOutput C hq hℓ data true)
        (uniformLaw (Fin r → BitStrings s)) = uniformLaw (BitStrings (r * ℓ)) ∧
    pushLaw (fun data : Fin r → BitStrings s => robustDataOutput C hq hℓ data false)
        (uniformLaw (Fin r → BitStrings s)) =
      pushLaw (concatenateBits r ℓ) (tensorLaw (n := r) (pushLaw C (uniformLaw (BitStrings q)))) := by
  constructor
  · simp only [robustDataOutput, if_true]
    change pushLaw (takeBits _ ∘ concatenateBits r s) _ = _
    rw [← pushLaw_comp, uniform_concat, uniform_takeBits]
  · simp only [robustDataOutput, if_false]
    change pushLaw (concatenateBits r ℓ ∘ (fun data i => (C ∘ takeBits hq) (data i))) _ = _
    rw [← pushLaw_comp, uniform_tensor, finite_push_product, ← pushLaw_comp (takeBits hq) C, uniform_takeBits]

def robustSampler {q ℓ s r sel : ℕ} (C : BitStrings q → BitStrings ℓ)
    (hq : q ≤ s) (hℓ : ℓ ≤ s) (hb : sel ≤ r * s)
    (seed : (Fin r → BitStrings s) × BitStrings (r * s)) : BitStrings (r * ℓ) :=
  robustDataOutput C hq hℓ seed.1 (decide (takeBits hb seed.2 = fun _ => 0))

/-- Count the independent selector and average the two already
computed data branches. Unread selector wires contribute uniform
multiplicity to both branches. -/
theorem robust_sampler_law {q ℓ s r sel : ℕ} (C : BitStrings q → BitStrings ℓ)
    (hq : q ≤ s) (hℓ : ℓ ≤ s) (hb : sel ≤ r * s) :
    pushLaw (robustSampler C hq hℓ hb)
        (uniformLaw ((Fin r → BitStrings s) × BitStrings (r * s))) =
      mixLaw (uniformHeight (BitStrings sel))
        (pushLaw (concatenateBits r ℓ) (tensorLaw (n := r) (pushLaw C (uniformLaw (BitStrings q)))))
        (uniformLaw (BitStrings (r * ℓ))) := by
  let S := BitStrings (r * s)
  let D := Fin r → BitStrings s
  let F (x : S) := takeBits hb x = fun _ => 0
  let θ := uniformHeight (BitStrings sel)
  have hflag : (∑ x : S, if F x then uniformLaw S x else 0) = θ := by
    change pushLaw (takeBits hb) (uniformLaw S) (fun _ => 0) = θ
    rw [uniform_takeBits]
    rfl
  have hoff : (∑ x : S, if F x then 0 else uniformLaw S x) = 1 - θ := by
    have he : (∑ x : S, if F x then 0 else uniformLaw S x) +
        (∑ x : S, if F x then uniformLaw S x else 0) = 1 := by
      rw [← sum_add_distrib, ← (uniformLaw_probability S).2]
      apply sum_congr rfl
      intro x _
      by_cases h : F x <;> simp [h]
    linarith
  have hproduct (d : D) (s : S) : uniformLaw (D × S) (d, s) = uniformLaw D d * uniformLaw S s := by
    simp only [uniformLaw, uniformHeight, Fintype.card_prod, Nat.cast_mul]
    ring
  funext y
  unfold pushLaw
  rw [Fintype.sum_prod_type]
  have point (d : D) (s : S) :
      (if robustSampler C hq hℓ hb (d, s) = y then uniformLaw (D × S) (d, s) else 0) =
        (if F s then uniformLaw S s else 0) *
          (if robustDataOutput C hq hℓ d true = y then uniformLaw D d else 0) +
        (if F s then 0 else uniformLaw S s) *
          (if robustDataOutput C hq hℓ d false = y then uniformLaw D d else 0) := by
    by_cases hf : F s
    · have h : takeBits hb s = fun _ => 0 := hf
      simp only [robustSampler, Prod.fst, Prod.snd, h, decide_true, if_pos hf, zero_mul, add_zero, hproduct]
      split <;> simp [mul_comm]
    · have h : ¬ takeBits hb s = (fun _ => 0) := hf
      simp only [robustSampler, Prod.fst, Prod.snd, decide_eq_false h, if_neg hf, zero_mul, zero_add, hproduct]
      split <;> simp [mul_comm]
  simp_rw [point, sum_add_distrib, ← sum_mul, hflag, hoff, ← mul_sum]
  obtain ⟨hy, hy'⟩ := robust_data_branches C hq hℓ
  change θ * pushLaw (fun d : D => robustDataOutput C hq hℓ d true) (uniformLaw D) y +
    (1 - θ) * pushLaw (fun d : D => robustDataOutput C hq hℓ d false) (uniformLaw D) y = _
  rw [hy, hy']
  unfold mixLaw
  ring

end
end SmoothEntropyRelease
