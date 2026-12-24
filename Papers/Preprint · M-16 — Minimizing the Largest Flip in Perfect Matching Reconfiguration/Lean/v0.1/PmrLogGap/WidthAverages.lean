import PmrLogGap.WidthScores

open scoped BigOperators

namespace PmrLogGap.Width

variable {E : Type*} [Fintype E]

noncomputable def affineScore (q α β : E → ℚ) (c : ℚ) (x y z : E → ℚ) : ℚ :=
  c + ∑ e, q e*(z e*x e+(1-z e)*y e)+α e*x e+β e*y e

noncomputable def minScore (q α β : E → ℚ) (c : ℚ) (x y : E → ℚ) : ℚ :=
  c + ∑ e, q e*min (x e) (y e)+α e*x e+β e*y e

noncomputable def minimumPoint (x y : E → ℚ) : E → ℚ := fun e => if x e ≤ y e then 1 else 0

theorem minScore_exact (q α β : E → ℚ) (c : ℚ) (x y : E → ℚ) :
    affineScore q α β c x y (minimumPoint x y) = minScore q α β c x y := by
  unfold affineScore minScore
  congr 1
  refine Finset.sum_congr rfl (fun e _ => ?_)
  by_cases h : x e ≤ y e
  · simp [minimumPoint,h,min_eq_left h]
  · simp [minimumPoint,h,min_eq_right (le_of_lt (lt_of_not_ge h))]

theorem minScore_le (q α β : E → ℚ) (c : ℚ) (x y z : E → ℚ)
    (hq : ∀ e, 0 ≤ q e) (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 1) :
    minScore q α β c x y ≤ affineScore q α β c x y z := by
  unfold minScore affineScore
  apply add_le_add_left
  refine Finset.sum_le_sum (fun e _ => ?_)
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left (x e) (y e)) (hz e).1
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right (x e) (y e)) (sub_nonneg.mpr (hz e).2)
  have h := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (hq e)
  nlinarith

noncomputable def average (T : ℕ) (x : ℕ → E → ℚ) : E → ℚ :=
  fun e => (∑ t ∈ Finset.range T, x t e)/T

theorem affineScore_average (q α β : E → ℚ) (c : ℚ) (T : ℕ) (hT : 0 < T)
    (x y : ℕ → E → ℚ) (z : E → ℚ) :
    affineScore q α β c (average T x) (average T y) z =
      (∑ t ∈ Finset.range T, affineScore q α β c (x t) (y t) z)/T := by
  have hT' : (T:ℚ) ≠ 0 := by exact_mod_cast hT.ne'
  unfold affineScore average
  apply (eq_div_iff hT').mpr
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_comm,Finset.sum_comm]
  congr 1 <;> try ring
  all_goals
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    simp only [← Finset.mul_sum]
    field_simp
    ring

/-- Expand the two-list mean overlap. Different maximization rounds
may provide the two matchings of the crossing. -/
theorem pair_above_mean (T : ℕ) (hT : 0 < T) (x y : ℕ → E → ℚ) (s : ℚ)
    (h : s < ∑ e, average T x e * average T y e) :
    ∃ i < T, ∃ j < T, s < ∑ e, x i e*y j e := by
  classical
  by_contra! hn
  have hp : (0:ℚ) < T := by exact_mod_cast hT
  have hEq : (∑ e, average T x e * average T y e)*((T:ℚ)*T) =
      ∑ i ∈ Finset.range T, ∑ j ∈ Finset.range T, ∑ e, x i e*y j e := by
    unfold average
    calc
      _ = ∑ e, (∑ i ∈ Finset.range T, x i e)*(∑ j ∈ Finset.range T, y j e) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        field_simp
      _ = _ := by
        simp only [Finset.sum_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact Finset.sum_comm
  have hBound : (∑ i ∈ Finset.range T, ∑ j ∈ Finset.range T, ∑ e, x i e*y j e) ≤
      (T:ℚ)*T*s := by
    calc
      _ ≤ ∑ _i ∈ Finset.range T, ∑ _j ∈ Finset.range T, s :=
        Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj =>
          hn i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)))
      _ = _ := by simp; ring
  have h' := mul_lt_mul_of_pos_right h (mul_pos hp hp)
  rw [hEq] at h'
  exact (not_lt_of_ge hBound) (by simpa [mul_comm] using h')

/-- The coordinate regret combines with a minimum-score bound for
the averages and certified linear best responses to find a crossing. -/
theorem averaged_search (q α β : E → ℚ) (c s margin : ℚ)
    (N : ℕ) (hN : 0 < N) (x y z : ℕ → E → ℚ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (hStart : ∀ e, 0 ≤ z 0 e ∧ z 0 e ≤ 1)
    (hUpdate : ∀ i < N^2, ∀ e, z (i+1) e = clip (z i e-(x i e-y i e)/(N:ℚ)))
    (hDir : ∀ i < N^2, ∀ e, (x i e-y i e)^2 ≤ 1)
    (hMargin : (Fintype.card E:ℚ)/N < margin)
    (hResponse : ∀ i < N^2, s+margin ≤ affineScore q α β c (x i) (y i) (z i))
    (hScore : minScore q α β c (average (N^2) x) (average (N^2) y) ≤
      ∑ e, average (N^2) x e * average (N^2) y e) :
    ∃ i < N^2, ∃ j < N^2, s < ∑ e, x i e*y j e := by
  classical
  let T := N^2
  let z₀ := minimumPoint (average T x) (average T y)
  have hT : 0 < T := by dsimp [T]; positivity
  have hTp : (0:ℚ) < T := by exact_mod_cast hT
  have hz (e : E) : 0 ≤ z₀ e ∧ z₀ e ≤ 1 := by dsimp [z₀,minimumPoint]; split <;> norm_num
  have hRegret (e : E) : (∑ i ∈ Finset.range T, (z i e-z₀ e)*(x i e-y i e)) ≤ N :=
    clip_gradient_regret N hN (z₀ e) (hz e).1 (hz e).2 _ _ (hStart e)
      (fun i hi => hUpdate i hi e) (fun i hi => hDir i hi e)
  have hDiff (i : ℕ) :
      affineScore q α β c (x i) (y i) (z i) -
        affineScore q α β c (x i) (y i) z₀ =
        ∑ e, q e*((z i e-z₀ e)*(x i e-y i e)) := by
    unfold affineScore
    rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hSum : (∑ i ∈ Finset.range T, affineScore q α β c (x i) (y i) (z i)) -
        (∑ i ∈ Finset.range T, affineScore q α β c (x i) (y i) z₀) ≤
      (Fintype.card E:ℚ)*N := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hDiff]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _e : E, (N:ℚ) := Finset.sum_le_sum (fun e _ => by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (hRegret e) (hq e).1).trans
          (by simpa using mul_le_mul_of_nonneg_right (hq e).2 (by positivity : (0:ℚ) ≤ N)))
      _ = _ := by simp
  have hResp : (T:ℚ)*(s+margin) ≤ ∑ i ∈ Finset.range T, affineScore q α β c (x i) (y i) (z i) := by
    simpa using Finset.sum_le_sum (fun i (hi : i ∈ Finset.range T) => hResponse i (Finset.mem_range.mp hi))
  have hMin := affineScore_average q α β c T hT x y z₀
  rw [minScore_exact] at hMin
  have hM := (eq_div_iff hTp.ne').mp hMin
  have hh := (div_lt_iff₀ (show (0:ℚ)<N by exact_mod_cast hN)).mp hMargin
  have hStrict : s < minScore q α β c (average T x) (average T y) := by
    apply (lt_of_mul_lt_mul_right _ hTp.le)
    have hTn : (T:ℚ) = (N:ℚ)^2 := by simp [T]
    rw [hTn] at hM hResp ⊢
    nlinarith [mul_lt_mul_of_pos_right hh (show (0:ℚ)<N by exact_mod_cast hN)]
  exact pair_above_mean T hT x y s (hStrict.trans_le hScore)

end PmrLogGap.Width
