import SmoothEntropyRelease.EntropyContinuity

namespace SmoothEntropyRelease

open Finset Set
open scoped BigOperators Classical

noncomputable section

theorem binary_entropy_monotone_half {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    binaryEntropy a ≤ binaryEntropy b := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  let f := fun x : ℝ => entropyTerm x + entropyTerm (1 - x)
  have cont : Continuous f := Real.continuous_mul_log.neg.add
    (Real.continuous_mul_log.neg.comp (continuous_const.sub continuous_id))
  have derivatives (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt f (Real.log (1 - x) - Real.log x) x := by
    have h₀ : 0 < x := ha.trans_lt hx.1
    have h₁ : 0 < 1 - x := by linarith [hx.2]
    have ht (z : ℝ) (hz : 0 < z) : HasDerivAt entropyTerm (-(Real.log z + 1)) z := by
      have h := ((hasDerivAt_id z).mul (Real.hasDerivAt_log hz.ne')).neg
      convert h using 1
      field_simp [hz.ne'] <;> ring
    have sub := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have q := (ht (1 - x) h₁).comp x sub
    convert (ht x h₀).add q using 1 <;> ring
  obtain ⟨x, hx, hs⟩ := exists_deriv_eq_slope f hlt cont.continuousOn
    (fun x hx => (derivatives x hx).differentiableAt.differentiableWithinAt)
  rw [(derivatives x hx).deriv] at hs
  have hl : Real.log x ≤ Real.log (1 - x) := Real.log_le_log (ha.trans_lt hx.1) (by linarith [hx.2])
  have hs' := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hs
  have he : f a ≤ f b := by
    have h := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hab)
    linarith only [hs', h]
  exact div_le_div_of_nonneg_right he (Real.log_pos (by norm_num)).le

theorem binary_entropy_small {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    binaryEntropy a ≤ a * (Real.logb 2 (1 / a) + 1 / Real.log 2) := by
  have h₁ := Real.log_le_sub_one_of_pos (inv_pos.mpr (sub_pos.mpr ha'))
  rw [Real.log_inv] at h₁
  have hp := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ha'.le)
  have he : (1 - a) * ((1 - a)⁻¹ - 1) = a := by field_simp; ring
  rw [he] at hp
  have hterm : entropyTerm (1 - a) ≤ a := by unfold entropyTerm; linarith
  unfold binaryEntropy Real.logb
  rw [one_div, Real.log_inv]
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (div_le_iff₀ htwo).2
  have hmain : a * (-(Real.log a) / Real.log 2 + 1 / Real.log 2) * Real.log 2 =
      entropyTerm a + a := by unfold entropyTerm; field_simp; ring
  rw [hmain]
  linarith

theorem shannon_smoothing_radius_bound {X : Type*} [Fintype X] [DecidableEq X]
    {p q : X → ℝ} (hp : probability p) (hq : probability q)
    {ρ : ℝ} (hr : ρ ≤ 1 / 2) (htv : totalVariationMass p q ≤ ρ)
    (nontrivial : 2 ≤ Fintype.card X) :
    shannonEntropy q - shannonEntropy p ≤
      binaryEntropy ρ + ρ * Real.logb 2 (Fintype.card X - 1 : ℕ) := by
  let δ := totalVariationMass p q
  have hδ : 0 ≤ δ := by
    unfold δ totalVariationMass
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  have hb := binary_entropy_monotone_half hδ htv hr
  have hD : 0 ≤ Real.logb 2 (Fintype.card X - 1 : ℕ) := by
    unfold Real.logb
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card X - 1 by omega)))
      (Real.log_pos (by norm_num)).le
  have h := (abs_le.mp (shannon_variation_continuity hp hq)).1
  have hm := mul_le_mul_of_nonneg_right htv hD
  linarith

theorem pushLaw_variation_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (map : X → Y) (p q : X → ℝ) :
    totalVariationMass (pushLaw map p) (pushLaw map q) ≤ totalVariationMass p q := by
  unfold totalVariationMass
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ = ∑ y, |∑ x, if map x = y then q x - p x else 0| := by
      apply sum_congr rfl
      intro y _
      simp only [pushLaw, ← sum_sub_distrib]
      congr 1
      apply sum_congr rfl
      intro x _
      by_cases h : map x = y <;> simp [h]
    _ ≤ ∑ y, ∑ x, (if map x = y then |q x - p x| else 0) := by
      apply sum_le_sum
      intro y _
      simpa [apply_ite abs] using abs_sum_le_sum_abs
        (fun x : X => if map x = y then q x - p x else 0) univ
    _ = _ := by rw [sum_comm]; simp

theorem publicLaw_shannon {X Y H : Type*} [Fintype X] [Fintype Y] [Fintype H]
    [DecidableEq Y] [Nonempty H] (hash : H → X → Y)
    {p : X → ℝ} (hp : probability p) :
    shannonEntropy (publicLaw hash p) =
      Real.logb 2 (Fintype.card H : ℝ) +
        (∑ h, shannonEntropy (pushLaw (hash h) p)) / (Fintype.card H : ℝ) := by
  let C : ℝ := Fintype.card H
  have hC : 0 < C := by dsimp [C]; positivity
  have h₂ : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have pt (v : ℝ) (h : 0 ≤ v) :
      -(v / C * Real.log (v / C)) / Real.log 2 =
        (-(v * Real.log v) / Real.log 2 + v * Real.logb 2 C) / C := by
    by_cases h0 : v = 0
    · simp [h0]
    · rw [Real.log_div h0 hC.ne']
      unfold Real.logb
      field_simp
      ring
  have hm (h : H) : (∑ y, pushLaw (hash h) p y) = 1 := (pushLaw_probability _ hp).2
  have he (h : H) :
      (∑ y, -(publicLaw hash p (h, y) * Real.log (publicLaw hash p (h, y))) / Real.log 2) =
        (shannonEntropy (pushLaw (hash h) p) + Real.logb 2 C) / C := by
    simp_rw [publicLaw, Prod.fst, Prod.snd]
    change (∑ y, -(pushLaw (hash h) p y / C * Real.log (pushLaw (hash h) p y / C)) / Real.log 2) = _
    simp_rw [pt _ ((pushLaw_probability (hash h) hp).1 _)]
    rw [← sum_div, sum_add_distrib, ← sum_mul, hm, one_mul, shannon_cost_identity,
      ← sum_div, ← sum_neg_distrib]
  rw [shannon_cost_identity, Fintype.sum_prod_type, ← sum_neg_distrib, sum_div]
  simp_rw [← sum_neg_distrib, sum_div, he]
  simp only [← sum_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  change _ = Real.logb 2 C + _ / C
  field_simp
  ring

/-- The entropy loss from hashing two nearby inputs charges only the
hash-output bits. Both laws use the same uniform public seed. -/
theorem publicLaw_shannon_transfer {X Y H : Type*} [Fintype X] [Fintype Y] [Fintype H]
    [DecidableEq Y] [Nonempty H] (hash : H → X → Y) {p q : X → ℝ}
    (hp : probability p) (hq : probability q)
    {δ : ℝ} (hδ : δ ≤ 1 / 2) (tv : totalVariationMass p q ≤ δ)
    (hY : 2 ≤ Fintype.card Y) :
    shannonEntropy (publicLaw hash q) - shannonEntropy (publicLaw hash p) ≤
      binaryEntropy δ + δ * Real.logb 2 (Fintype.card Y - 1 : ℕ) := by
  have hC : 0 < (Fintype.card H : ℝ) := by positivity
  rw [publicLaw_shannon hash hp, publicLaw_shannon hash hq]
  rw [add_sub_add_left_eq_sub, ← sub_div, ← sum_sub_distrib]
  apply (div_le_iff₀ hC).2
  have hsum := sum_le_sum (s := (univ : Finset H)) (fun h _ =>
    shannon_smoothing_radius_bound (pushLaw_probability (hash h) hp) (pushLaw_probability (hash h) hq)
      hδ ((pushLaw_variation_le (hash h) p q).trans tv) hY)
  simpa [mul_comm] using hsum

theorem high_hash_deficit_with_coupling {X Y H : Type*} [Fintype X] [Fintype Y] [Fintype H]
    [DecidableEq Y] [DecidableEq H] [Nonempty Y] [Nonempty H]
    (hash : H → X → Y) {p q : X → ℝ} (hp : probability p) (hq : probability q)
    {δ z : ℝ} (hδ : δ ≤ 1 / 2) (hz : 0 ≤ z)
    (tv : totalVariationMass p q ≤ δ)
    (hY : 2 ≤ Fintype.card Y)
    (collision : (Fintype.card (H × Y) : ℝ) * collisionMass (publicLaw hash q) ≤ 1 + z) :
    Real.logb 2 (Fintype.card (H × Y) : ℝ) - shannonEntropy (publicLaw hash p) ≤
      Real.logb 2 (1 + z) + binaryEntropy δ + δ * Real.logb 2 (Fintype.card Y - 1 : ℕ) := by
  have hi := high_hash_deficit_bound (publicLaw_probability hash hq) hz collision
  have h := publicLaw_shannon_transfer hash hp hq hδ tv hY
  linarith only [hi, h]

end
end SmoothEntropyRelease
