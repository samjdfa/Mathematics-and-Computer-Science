import SmoothEntropyRelease.MajorityPathClosure

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

variable {X : Type*} [Fintype X] [Nonempty X]

theorem collision_uniform_floor {p : X → ℝ} (hp : probability p) :
    1/(Fintype.card X : ℝ) ≤ collisionMass p := by
  let U := uniformLaw X
  have hU := uniformLaw_probability X
  rw [show 1/(Fintype.card X : ℝ) = collisionMass U from by
    have h : ∑ _ : X, uniformHeight X = 1 := hU.2
    change uniformHeight X = _
    unfold collisionMass
    simp_rw [show ∀ x, U x ^ 2 = uniformHeight X * U x by
      intro x; simp [U,uniformLaw,pow_two]]
    rw [← mul_sum,hU.2,mul_one]]
  exact uniform_collision_le p (hp.2.trans hU.2.symm)

theorem probability_variation_le_one {p q : X → ℝ} (p0 : probability p) (q0 : probability q) :
    totalVariationMass p q ≤ 1 := by
  unfold totalVariationMass
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc
    _ ≤ ∑ x, p x+q x := sum_le_sum fun x _ =>
      abs_le.mpr ⟨by linarith only [p0.1 x,q0.1 x],by linarith only [p0.1 x,q0.1 x]⟩
    _ = _ := by rw [sum_add_distrib,p0.2,q0.2]; norm_num

/-- At t=m the high promise is impossible at every radius. -/
theorem final_threshold_high_impossible {m : ℕ} (hD : Fintype.card X = 2^m)
    (q : X → ℝ) (hq : probability q) :
    ¬ collisionMass q ≤ (1 : ℝ) / 2^m / 2 := by
  have h := collision_uniform_floor hq
  rw [hD] at h
  push_cast at h
  have hpos : 0 < (1 : ℝ)/2^m := by positivity
  linarith only [h,hpos]

/-- For every t<m a radius-one ball contains the high uniform witness. -/
theorem radius_one_high {m t : ℕ} (ht : t < m) (hD : Fintype.card X = 2^m)
    (p : X → ℝ) (hp : probability p) :
    ∃ q, probability q ∧ totalVariationMass p q ≤ 1 ∧ collisionMass q ≤ (1 : ℝ)/2^t/2 := by
  let U := uniformLaw X
  have hU := uniformLaw_probability X
  have hv := probability_variation_le_one hp hU
  have hc : collisionMass U = 1 / (Fintype.card X : ℝ) := by
    unfold collisionMass
    simp_rw [show ∀ x, U x ^ 2 = uniformHeight X * U x by intro x; simp [U,uniformLaw,pow_two]]
    simp [← mul_sum,hU.2,uniformHeight]
  refine ⟨U,hU,hv,?_⟩
  rw [hc,hD,Nat.cast_pow,Nat.cast_ofNat,div_div_eq_mul_div,one_mul,← pow_succ]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ht)

abbrev CollisionPaths {Seed : Type*} (C : Seed → X) :=
  {z : Seed × Seed // C z.1 = C z.2}

theorem collisionPaths_count {Seed : Type*} [Fintype Seed] [DecidableEq X] (C : Seed → X) :
    Fintype.card (CollisionPaths C) = ∑ x, fiberCount C x ^ 2 := by
  let e : CollisionPaths C ≃ Σ x : X, FiberWitness C x × FiberWitness C x :=
    { toFun := fun z => ⟨C z.val.1,⟨z.val.1,rfl⟩,⟨z.val.2,z.property.symm⟩⟩
      invFun := fun p => ⟨(p.2.1,p.2.2),p.2.1.property.trans p.2.2.property.symm⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨x,⟨u,hu⟩,⟨v,hv⟩⟩
        cases hu
        rfl }
  rw [Fintype.card_congr e,Fintype.card_sigma]
  simp only [Fintype.card_prod,Fintype.card_subtype,FiberWitness,fiberCount,pow_two]

theorem radius_zero_pair_test {Seed : Type*} [Fintype Seed] [Nonempty Seed] [DecidableEq X]
    (C : Seed → X) (t : ℕ) (q : X → ℝ)
    (hq : IsSmoothMinimum (fun x => (fiberCount C x : ℝ)/Fintype.card Seed) 0 q) :
    (1 : ℝ)/2^t < collisionMass q ↔
      Fintype.card Seed ^ 2 < 2^t * Fintype.card (CollisionPaths C) := by
  have hS : 0 < (Fintype.card Seed : ℝ) := by exact_mod_cast Fintype.card_pos
  have he := eq_of_variation_le_zero hq.2.2.1
  rw [he,collisionPaths_count]
  have hc : collisionMass (fun x => (fiberCount C x : ℝ)/Fintype.card Seed) =
      ((∑ x, fiberCount C x ^ 2 : ℕ) : ℝ) / (Fintype.card Seed : ℝ)^2 := by
    unfold collisionMass
    simp_rw [div_pow,← sum_div,Nat.cast_sum,Nat.cast_pow]
  rw [hc]
  have hp : (0 : ℝ) < 2^t := by positivity
  have h := (div_lt_div_iff₀ hp (sq_pos_of_pos hS))
  exact h.trans (by push_cast; rw [one_mul,mul_comm]; exact_mod_cast Iff.rfl)

theorem log_twelve_lt_five_halves : Real.log 12 < 5/2 := by
  have h1 := log_le_symmetric_secant (show (1 : ℝ) ≤ 6/5 by norm_num)
  have h2 := log_le_symmetric_secant (show (1 : ℝ) ≤ 7/6 by norm_num)
  have h3 := log_le_symmetric_secant (show (1 : ℝ) ≤ 8/7 by norm_num)
  have h4 := log_le_symmetric_secant (show (1 : ℝ) ≤ 5/4 by norm_num)
  have hTwo : Real.log (6/5 : ℝ)+Real.log (7/6 : ℝ)+Real.log (8/7 : ℝ)+Real.log (5/4 : ℝ) =
      Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num),← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hThreeHalf : Real.log (6/5 : ℝ)+Real.log (5/4 : ℝ) = Real.log (3/2 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hTwelve : Real.log (12 : ℝ) = 3*Real.log 2+Real.log (3/2 : ℝ) := by
    rw [← Real.log_pow (2 : ℝ) 3,← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  norm_num at h1 h2 h3 h4
  linarith only [h1,h2,h3,h4,hTwo,hThreeHalf,hTwelve]

/-- The doubled-radius draw count meets the manuscript's exact tail
budget when the uniform CDF bound is applied at δ/4. -/
theorem doubled_radius_sample_budget {N : ℕ} (hN : 0 < N) :
    2*Real.exp (-((20*N^4 : ℕ) : ℝ)*(inverseSquare N)^2/8) < 1/6 := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : -((20*N^4 : ℕ) : ℝ)*(inverseSquare N)^2/8 = -5/2 := by
    unfold inverseSquare
    push_cast
    field_simp [hn] <;> ring
  rw [he]
  have hp := Real.exp_lt_exp.mpr log_twelve_lt_five_halves
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 12)] at hp
  rw [show (-5/2 : ℝ) = -(5/2) by ring,Real.exp_neg]
  have h := inv_lt_inv₀ (by norm_num : (0 : ℝ) < 12) hp
  linarith only [h]

end
end SmoothEntropyRelease
