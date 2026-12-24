import SmoothEntropyRelease.Overlap

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

variable {X : Type*} [Fintype X]

def Trims (p : X → ℝ) (ρ : ℝ) (r : X → ℝ) : Prop :=
  (∀ x, 0 ≤ r x ∧ r x ≤ p x) ∧ (∑ x, r x) = 1 - ρ

def trimmedAt (p : X → ℝ) (u : ℝ) : X → ℝ := fun x => min (p x) u

def trimDual (p : X → ℝ) (ρ u : ℝ) : ℝ :=
  (∑ x, (p x) ^ 2 - (pos (p x - u)) ^ 2) - 2 * ρ * u

private theorem min_eq_sub_positive (p u : ℝ) :
    min p u = p - pos (p - u) := by
  rcases le_total p u with h | h
  · rw [min_eq_left h, pos, max_eq_right (sub_nonpos.mpr h), sub_zero]
  · rw [min_eq_right h, pos, max_eq_left (sub_nonneg.mpr h)]
    ring

theorem trimAt_feasible {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    {ρ u : ℝ} (hu : 0 ≤ u) (hE : excess p u = ρ) :
    Trims p ρ (trimmedAt p u) := by
  refine ⟨fun x => ⟨le_min (hp x) hu, min_le_left _ _⟩, ?_⟩
  simp_rw [trimmedAt, min_eq_sub_positive, sum_sub_distrib]
  change (∑ x, p x) - excess p u = _
  rw [hs, hE]

/-- Exact quadratic dual inequality for one trimmed coordinate. -/
theorem trim_coordinate (p u r : ℝ) (hr : r ≤ p) :
    p ^ 2 - pos (p - u) ^ 2 ≤ r ^ 2 + 2 * u * (p - r) := by
  rcases le_total p u with h | h
  · rw [pos, max_eq_right (sub_nonpos.mpr h)]
    nlinarith only [sq_nonneg (r - p), mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr)]
  · rw [pos, max_eq_left (sub_nonneg.mpr h)]
    nlinarith only [sq_nonneg (r - u)]

theorem trimDual_le {p r : X → ℝ} {ρ u : ℝ} (hp : ∑ x, p x = 1)
    (hr : Trims p ρ r) : trimDual p ρ u ≤ collisionMass r := by
  have h := sum_le_sum (s := (univ : Finset X)) (fun x _ => trim_coordinate (p x) u (r x) (hr.1 x).2)
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, hp, hr.2] at h
  unfold trimDual collisionMass
  rw [sum_sub_distrib]
  linarith only [h]

theorem trimDual_eq_at_height (p : X → ℝ) {ρ w : ℝ} (hE : excess p w = ρ) :
    trimDual p ρ w = collisionMass (trimmedAt p w) := by
  have point (x : X) :
      p x ^ 2 - pos (p x - w) ^ 2 =
        (min (p x) w) ^ 2 + 2 * w * pos (p x - w) := by
    rcases le_total (p x) w with h | h
    · rw [min_eq_left h, pos, max_eq_right (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, pos, max_eq_left (sub_nonneg.mpr h)]
      ring
  unfold trimDual collisionMass
  simp_rw [point, sum_add_distrib, ← mul_sum]
  change collisionMass (trimmedAt p w) + 2 * w * excess p w - 2 * ρ * w = _
  rw [hE]
  ring

/-- Existence, uniqueness, and exact minimum for the one-sided clip. -/
theorem trimmed_optimizer {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    (∃! w, 0 < w ∧ w < 1 ∧ excess p w = ρ) ∧
    ∀ w, 0 ≤ w → excess p w = ρ →
      Trims p ρ (trimmedAt p w) ∧
      ∀ r, Trims p ρ r → collisionMass (trimmedAt p w) ≤ collisionMass r := by
  have hE0 : excess p 0 = 1 := by
    unfold excess lowerMass
    simp_rw [sub_zero, pos, max_eq_left (hp _)]
    exact hs
  have hE1 : excess p 1 = 0 := by
    apply sum_eq_zero
    intro x _
    have hx : p x ≤ ∑ j, p j := single_le_sum (fun j _ => hp j) (mem_univ _)
    rw [hs] at hx
    exact max_eq_right (sub_nonpos.mpr hx)
  have continuousE : Continuous (fun z => -excess p z) := by
    unfold excess lowerMass pos
    fun_prop
  have hr : -ρ ∈ Set.Icc (-excess p 0) (-excess p 1) := by
    rw [hE0, hE1]
    constructor <;> linarith
  obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    continuousE.continuousOn hr
  have he : excess p w = ρ := by linarith
  have hw0 : 0 < w := lt_of_le_of_ne hw.1 (by rintro rfl; linarith)
  have hw1 : w < 1 := lt_of_le_of_ne hw.2 (by rintro rfl; linarith)
  constructor
  · refine ⟨w, ⟨hw0, hw1, he⟩, ?_⟩
    intro u hu
    rcases lt_trichotomy u w with h | h | h
    · have hu' : 0 < excess p u := hu.2.2.symm ▸ hρ
      have hlt := excess_strict h hu'
      rw [he, hu.2.2] at hlt
      exact (lt_irrefl _ hlt).elim
    · exact h
    · have hw' : 0 < excess p w := he.symm ▸ hρ
      have hlt := excess_strict h hw'
      rw [he, hu.2.2] at hlt
      exact (lt_irrefl _ hlt).elim
  · intro u hu he'
    refine ⟨trimAt_feasible hp hs hu he', ?_⟩
    intro r hr
    rw [← trimDual_eq_at_height p he']
    exact trimDual_le hs hr

/-- Algebraic remainder bound for the dual objective. This proves the
quadratic approximation bound without differentiating a kink. -/
theorem trimDual_gap (p : X → ℝ) {ρ w u γ : ℝ}
    (hE : excess p w = ρ) (hw : 0 ≤ w) (hwu : w ≤ u)
    (hγ : 1 ≤ γ) (hu : u ≤ γ * w) :
    collisionMass (trimmedAt p w) - trimDual p ρ u ≤
      (γ - 1) ^ 2 * collisionMass (trimmedAt p w) := by
  have coordinate (x : X) :
      pos (p x - u) ^ 2 - pos (p x - w) ^ 2 +
          2 * (u - w) * pos (p x - w) ≤ (γ - 1) ^ 2 * (min (p x) w) ^ 2 := by
    rcases le_total (p x) w with h | h
    · rw [min_eq_left h, pos, max_eq_right (sub_nonpos.mpr (h.trans hwu)),
        pos, max_eq_right (sub_nonpos.mpr h)]
      positivity
    · have hδ₁ : 0 ≤ u - w := sub_nonneg.mpr hwu
      have hδ₂ : u - w ≤ (γ - 1) * w := by nlinarith only [hu]
      have hsq : (u - w) ^ 2 ≤ ((γ - 1) * w) ^ 2 :=
        pow_le_pow_left₀ hδ₁ hδ₂ 2
      have hmid : pos (p x - u) ^ 2 - pos (p x - w) ^ 2 +
          2 * (u - w) * pos (p x - w) ≤ (u - w) ^ 2 := by
        simp only [pos, max_eq_left (sub_nonneg.mpr h)]
        rcases le_total (p x) u with hu | hu
        · rw [max_eq_right (sub_nonpos.mpr hu)]
          nlinarith only [sq_nonneg (p x - u)]
        · rw [max_eq_left (sub_nonneg.mpr hu)]
          nlinarith
      rw [min_eq_right h]
      exact hmid.trans (by rw [mul_pow] at hsq; exact hsq)
  have hsum := sum_le_sum (s := (univ : Finset X)) (fun x _ => coordinate x)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hsum
  change _ - _ + 2 * (u - w) * excess p w ≤ (γ - 1) ^ 2 * collisionMass (trimmedAt p w) at hsum
  rw [hE] at hsum
  rw [← trimDual_eq_at_height p hE]
  unfold trimDual
  simp only [sum_sub_distrib]
  linarith only [hsum]

/-- Restoring the trimmed mass uniformly is feasible for smoothing.
The increase in collision probability is exactly ((2ρ-ρ^2)/D). -/
theorem restore_trim_uniformly [Nonempty X] {p r : X → ℝ} {ρ : ℝ}
    (hp : ∑ x, p x = 1) (hρ : 0 ≤ ρ) (hr : Trims p ρ r) :
    let y := fun x => r x + ρ / (Fintype.card X : ℝ)
    (∀ x, 0 ≤ y x) ∧ (∑ x, y x) = 1 ∧ totalVariationMass p y ≤ ρ ∧
      collisionMass y = collisionMass r + (2 * ρ - ρ ^ 2) / (Fintype.card X : ℝ) := by
  let D : ℝ := Fintype.card X
  have hD : 0 < D := by dsimp [D]; positivity
  let c : ℝ := ρ / D
  have hc : 0 ≤ c := div_nonneg hρ hD.le
  have hcD : D * c = ρ := by dsimp [c]; field_simp
  have hcSum : (∑ _x : X, c) = ρ := by simpa [D] using hcD
  refine ⟨fun x => add_nonneg (hr.1 x).1 hc, ?_, ?_, ?_⟩
  · change (∑ x, r x + c) = 1
    rw [sum_add_distrib, hr.2, hcSum]
    ring
  · change (∑ x, |r x + c - p x|) / 2 ≤ ρ
    have hsum : (∑ x, |r x + c - p x|) ≤ ∑ x, (p x - r x) + c := by
      apply sum_le_sum
      intro x _
      rw [show r x + c - p x = (r x - p x) + c by ring]
      exact (abs_add_le _ _).trans (by
        rw [abs_of_nonpos (sub_nonpos.mpr (hr.1 x).2), neg_sub, abs_of_nonneg hc])
    rw [sum_add_distrib, sum_sub_distrib, hp, hr.2, hcSum] at hsum
    linarith
  · change (∑ x, (r x + c) ^ 2) = collisionMass r + (2 * ρ - ρ ^ 2) / D
    have identity (x : X) : (r x + c) ^ 2 = r x ^ 2 + (2 * c) * r x + c ^ 2 := by ring
    simp_rw [identity, sum_add_distrib, ← mul_sum, hr.2]
    rw [show (∑ _x : X, c ^ 2) = D * c ^ 2 by simp [D]]
    unfold collisionMass
    dsimp [c]
    field_simp [hD.ne'] <;> ring

/-- The amount of common mass of two normalized laws is exactly one
minus their variation distance. -/
theorem overlap_mass {p q : X → ℝ} (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) :
    (∑ x, min (p x) (q x)) = 1 - totalVariationMass p q := by
  have he := mass_difference p q
  rw [hp, hq, sub_self] at he
  have hv := variation_eq_average p q
  simp_rw [min_eq_sub_positive, sum_sub_distrib, hp]
  change 1 - lowerMass p q = _
  linarith

/-- Any feasible smoothed law contains a subdistribution with the
required retained mass, and its squares bound the trimmed objective. -/
theorem trim_below_smoothed {p q : X → ℝ} {ρ : ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) (hr : ρ ≤ 1)
    (hTV : totalVariationMass p q ≤ ρ) :
    ∃ r, Trims p ρ r ∧ collisionMass r ≤ collisionMass q := by
  let a (x : X) := min (p x) (q x)
  let M := ∑ x, a x
  have hM : 1 - ρ ≤ M := by
    change 1 - ρ ≤ ∑ x, min (p x) (q x)
    rw [overlap_mass hp hq]
    linarith
  have ha (x : X) : 0 ≤ a x := le_min (hp0 x) (hq0 x)
  have hM0 : 0 ≤ M := sum_nonneg fun x _ => ha x
  by_cases hz : M = 0
  · have he : ρ = 1 := by linarith
    refine ⟨fun _ => 0, ⟨fun x => ⟨le_rfl, hp0 x⟩, by simp [he]⟩, ?_⟩
    simpa [collisionMass] using (sum_nonneg (fun x _ => sq_nonneg (q x)))
  · have hM' : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hz)
    let ratio := (1 - ρ) / M
    have hλ : 0 ≤ ratio := div_nonneg (sub_nonneg.mpr hr) hM0
    have hλ' : ratio ≤ 1 := (div_le_iff₀ hM').2 (by simpa using hM)
    have rle (x : X) : ratio * a x ≤ a x := by
      simpa using mul_le_mul_of_nonneg_right hλ' (ha x)
    refine ⟨fun x => ratio * a x, ⟨fun x => ⟨mul_nonneg hλ (ha x), (rle x).trans (min_le_left _ _)⟩,
      ?_⟩, ?_⟩
    · rw [← mul_sum]
      exact div_mul_cancel₀ _ hz
    · apply sum_le_sum
      intro x _
      exact pow_le_pow_left₀ (mul_nonneg hλ (ha x)) ((rle x).trans (min_le_right _ _)) 2

theorem trim_and_smooth_gap {p r q : X → ℝ} [Nonempty X] {ρ : ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hr : Trims p ρ r) (rmin : ∀ y, Trims p ρ y → collisionMass r ≤ collisionMass y)
    (hq : IsSmoothMinimum p ρ q) :
    collisionMass r ≤ collisionMass q ∧
      collisionMass q ≤ collisionMass r + (2 * ρ - ρ ^ 2) / (Fintype.card X : ℝ) := by
  obtain ⟨r', hr', hq'⟩ := trim_below_smoothed hp0 hq.1 hp hq.2.1 hρ' hq.2.2.1
  obtain ⟨hy0, hy1, hyTV, hyF⟩ := restore_trim_uniformly hp hρ hr
  refine ⟨(rmin r' hr').trans hq', ?_⟩
  rw [← hyF]
  exact hq.2.2.2 _ hy0 hy1 hyTV

end
end SmoothEntropyRelease
