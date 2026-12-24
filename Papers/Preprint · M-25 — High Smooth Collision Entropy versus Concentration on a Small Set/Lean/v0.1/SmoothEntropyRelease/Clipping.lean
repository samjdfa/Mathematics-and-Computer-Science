import Mathlib

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

def pos (a : ℝ) : ℝ := max a 0

def clip (l u h : ℝ) : ℝ := min u (max l h)

def raiseMass {X : Type*} [Fintype X] (h y : X → ℝ) : ℝ :=
  ∑ x, pos (y x - h x)

def lowerMass {X : Type*} [Fintype X] (h y : X → ℝ) : ℝ :=
  ∑ x, pos (h x - y x)

def collisionMass {X : Type*} [Fintype X] (y : X → ℝ) : ℝ :=
  ∑ x, y x ^ 2

def totalVariationMass {X : Type*} [Fintype X] (h y : X → ℝ) : ℝ :=
  (∑ x, |y x - h x|) / 2

private theorem abs_eq_parts (a : ℝ) : |a| = pos a + pos (-a) := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, pos, pos, max_eq_left ha, max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonpos ha, pos, pos, max_eq_right ha, max_eq_left (by linarith)]
    ring

private theorem sub_eq_parts (a : ℝ) : a = pos a - pos (-a) := by
  rcases le_total 0 a with ha | ha
  · rw [pos, pos, max_eq_left ha, max_eq_right (by linarith)]
    ring
  · rw [pos, pos, max_eq_right ha, max_eq_left (by linarith)]
    ring

theorem mass_difference {X : Type*} [Fintype X] (h y : X → ℝ) :
    (∑ x, y x) - (∑ x, h x) = raiseMass h y - lowerMass h y := by
  unfold raiseMass lowerMass
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  simpa only [neg_sub] using sub_eq_parts (y x - h x)

theorem variation_eq_average {X : Type*} [Fintype X] (h y : X → ℝ) :
    totalVariationMass h y = (raiseMass h y + lowerMass h y) / 2 := by
  unfold totalVariationMass raiseMass lowerMass
  rw [← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  simpa only [neg_sub] using abs_eq_parts (y x - h x)

theorem clip_changes {l u h : ℝ} (hlu : l ≤ u) :
    pos (clip l u h - h) = pos (l - h) ∧
    pos (h - clip l u h) = pos (h - u) := by
  rcases le_total h l with hl | hl
  · rw [clip, max_eq_left hl, min_eq_right hlu]
    exact ⟨rfl, by simp [pos, max_eq_right (sub_nonpos.mpr hl),
      max_eq_right (sub_nonpos.mpr (hl.trans hlu))]⟩
  rcases le_total h u with hu | hu
  · rw [clip, max_eq_right hl, min_eq_right hu]
    simp [pos, max_eq_right (sub_nonpos.mpr hl), max_eq_right (sub_nonpos.mpr hu)]
  · rw [clip, max_eq_right hl, min_eq_left hu]
    exact ⟨by simp [pos, max_eq_right (sub_nonpos.mpr hu),
      max_eq_right (sub_nonpos.mpr (hlu.trans hu))], rfl⟩

/-- The coordinate penalty of Lemma clip bounds the squared distance to
the clipped count as well as being minimized there. -/
theorem coordinate_penalty {l u h y : ℝ} (hlu : l ≤ u) :
    let c := clip l u h
    c ^ 2 + 2 * u * pos (h - c) - 2 * l * pos (c - h) + (y - c) ^ 2 ≤
      y ^ 2 + 2 * u * pos (h - y) - 2 * l * pos (y - h) := by
  dsimp only
  rcases le_total h l with hl | hl
  · rw [clip, max_eq_left hl, min_eq_right hlu]
    rw [pos, max_eq_right (sub_nonpos.mpr hl), pos, max_eq_left (sub_nonneg.mpr hl)]
    rcases le_total h y with hy | hy
    · simp only [pos, max_eq_right (sub_nonpos.mpr hy), max_eq_left (sub_nonneg.mpr hy)]
      nlinarith
    · simp only [pos, max_eq_left (sub_nonneg.mpr hy), max_eq_right (sub_nonpos.mpr hy)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hlu) (sub_nonneg.mpr hy)]
  rcases le_total h u with hu | hu
  · rw [clip, max_eq_right hl, min_eq_right hu]
    simp only [sub_self, pos, max_self]
    rcases le_total h y with hy | hy
    · rw [max_eq_right (sub_nonpos.mpr hy), max_eq_left (sub_nonneg.mpr hy)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hy)]
    · rw [max_eq_left (sub_nonneg.mpr hy), max_eq_right (sub_nonpos.mpr hy)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hy)]
  · rw [clip, max_eq_right hl, min_eq_left hu]
    rw [pos, max_eq_left (sub_nonneg.mpr hu), pos, max_eq_right (sub_nonpos.mpr hu)]
    rcases le_total h y with hy | hy
    · simp only [pos, max_eq_right (sub_nonpos.mpr hy), max_eq_left (sub_nonneg.mpr hy)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hlu) (sub_nonneg.mpr hy)]
    · simp only [pos, max_eq_left (sub_nonneg.mpr hy), max_eq_right (sub_nonpos.mpr hy)]
      nlinarith

section Finite

variable {X : Type*} [Fintype X]

def deficit (h : X → ℝ) (z : ℝ) : ℝ := raiseMass h (fun _ => z)

def excess (h : X → ℝ) (z : ℝ) : ℝ := lowerMass h (fun _ => z)

theorem clipped_feasible (h : X → ℝ) {l u R : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u)
    (hJ : deficit h l = R) (hE : excess h u = R) :
    let c := fun x => clip l u (h x)
    (∀ x, 0 ≤ c x) ∧ (∑ x, c x) = (∑ x, h x) ∧ totalVariationMass h c = R := by
  dsimp only
  let c := fun x => clip l u (h x)
  have hj : raiseMass h c = R := by
    rw [← hJ]
    apply sum_congr rfl
    intro x _
    exact (clip_changes (h := h x) hlu).1
  have he : lowerMass h c = R := by
    rw [← hE]
    apply sum_congr rfl
    intro x _
    exact (clip_changes (h := h x) hlu).2
  have hm := mass_difference h c
  rw [hj, he] at hm
  refine ⟨fun x => le_min (hl.trans hlu) (hl.trans (le_max_left _ _)), by linarith, ?_⟩
  rw [variation_eq_average, hj, he]
  ring

/-- Quantitative version of the clipped count's optimality, in seed units. -/
theorem clipped_collision_le (h y : X → ℝ) {l u R : ℝ}
    (hlu : l ≤ u) (hJ : deficit h l = R) (hE : excess h u = R)
    (hy : (∑ x, y x) = (∑ x, h x)) (hTV : totalVariationMass h y ≤ R) :
    (∑ x, (clip l u (h x) - y x) ^ 2) +
      collisionMass (fun x => clip l u (h x)) ≤ collisionMass y := by
  let c := fun x => clip l u (h x)
  have hj : raiseMass h c = R := by
    rw [← hJ]
    apply sum_congr rfl
    intro x _
    exact (clip_changes (h := h x) hlu).1
  have he : lowerMass h c = R := by
    rw [← hE]
    apply sum_congr rfl
    intro x _
    exact (clip_changes (h := h x) hlu).2
  have hm := mass_difference h y
  rw [hy, sub_self] at hm
  have heq : lowerMass h y = raiseMass h y := by linarith
  rw [variation_eq_average, heq] at hTV
  have hs : 0 ≤ (u - l) * (R - raiseMass h y) :=
    mul_nonneg (sub_nonneg.mpr hlu) (sub_nonneg.mpr (by linarith))
  have hsum : (∑ x, (c x ^ 2 + 2 * u * pos (h x - c x) -
      2 * l * pos (c x - h x) + (y x - c x) ^ 2)) ≤
      ∑ x, (y x ^ 2 + 2 * u * pos (h x - y x) - 2 * l * pos (y x - h x)) :=
    sum_le_sum fun x _ => coordinate_penalty (h := h x) (y := y x) hlu
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hsum
  change collisionMass c + 2 * u * lowerMass h c - 2 * l * raiseMass h c +
    (∑ x, (y x - c x) ^ 2) ≤
    collisionMass y + 2 * u * lowerMass h y - 2 * l * raiseMass h y at hsum
  rw [he, hj, heq] at hsum
  have hd : (∑ x, (c x - y x) ^ 2) = ∑ x, (y x - c x) ^ 2 := by
    apply sum_congr rfl
    intro x _
    ring
  change (∑ x, (c x - y x) ^ 2) + collisionMass c ≤ collisionMass y
  rw [hd]
  nlinarith only [hs, hsum]

theorem deficit_strict {h : X → ℝ} {a b : ℝ} (hab : a < b)
    (hp : 0 < deficit h b) : deficit h a < deficit h b := by
  classical
  have witness : ∃ x, h x < b := by
    by_contra! no
    have hz : deficit h b = 0 := by
      apply sum_eq_zero
      intro x _
      exact max_eq_right (sub_nonpos.mpr (no x))
    linarith
  obtain ⟨x, hx⟩ := witness
  apply sum_lt_sum
  · intro j _
    exact max_le_max_right 0 (sub_le_sub_right hab.le _)
  · refine ⟨x, mem_univ _, ?_⟩
    change max (a - h x) 0 < max (b - h x) 0
    rw [max_eq_left (sub_nonneg.mpr hx.le)]
    exact max_lt (sub_lt_sub_right hab _) (sub_pos.mpr hx)

theorem excess_strict {h : X → ℝ} {a b : ℝ} (hab : a < b)
    (hp : 0 < excess h a) : excess h b < excess h a := by
  have he (z : ℝ) : excess h z = deficit (fun x => -h x) (-z) := by
    simp only [excess, deficit, lowerMass, raiseMass, neg_sub_neg]
  rw [he] at hp
  rw [he, he]
  exact deficit_strict (neg_lt_neg hab) hp

/-- Existence and uniqueness of the interior clipping heights, with (S)
the total seed mass and (w) the uniform height. -/
theorem interior_heights (h : X → ℝ) {S w R : ℝ}
    (hn : ∀ x, 0 ≤ h x) (hS : ∑ x, h x = S)
    (hw : (∑ _x : X, w) = S) (hw0 : 0 ≤ w) (hwS : w ≤ S)
    (hR : 0 < R) (hInt : R < excess h w) :
    (∃! l, 0 < l ∧ l < w ∧ deficit h l = R) ∧
    (∃! u, w < u ∧ u ≤ S ∧ excess h u = R) := by
  have heq : deficit h w = excess h w := by
    have hm := mass_difference h (fun _ => w)
    rw [hS, hw, sub_self] at hm
    exact sub_eq_zero.mp hm.symm
  have hJ0 : deficit h 0 = 0 := by
    apply sum_eq_zero
    intro x _
    exact max_eq_right (by linarith [hn x])
  have hES : excess h S = 0 := by
    apply sum_eq_zero
    intro x _
    have hx : h x ≤ S := hS ▸ single_le_sum (fun j _ => hn j) (mem_univ x)
    exact max_eq_right (sub_nonpos.mpr hx)
  have hJ : Continuous (deficit h) := by
    unfold deficit raiseMass pos
    fun_prop
  have hE : Continuous (excess h) := by
    unfold excess lowerMass pos
    fun_prop
  have hlo : R ∈ Set.Icc (deficit h 0) (deficit h w) := by
    rw [hJ0, heq]
    exact ⟨hR.le, hInt.le⟩
  obtain ⟨l, hl, hle⟩ := intermediate_value_Icc hw0 hJ.continuousOn hlo
  have hhi : -R ∈ Set.Icc (-excess h w) (-excess h S) := by
    rw [hES]
    constructor <;> linarith
  obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hwS hE.neg.continuousOn hhi
  change -excess h u = -R at hue
  have hue' : excess h u = R := by linarith
  have hl0 : 0 < l := lt_of_le_of_ne hl.1 (by
    rintro rfl
    rw [hJ0] at hle
    linarith)
  have hlw : l < w := lt_of_le_of_ne hl.2 (by
    rintro rfl
    rw [heq] at hle
    linarith)
  have huw : w < u := lt_of_le_of_ne hu.1 (by
    rintro rfl
    linarith)
  constructor
  · refine ⟨l, ⟨hl0, hlw, hle⟩, ?_⟩
    intro l' h'
    rcases lt_trichotomy l' l with hlt | he | hgt
    · have hp := deficit_strict (h := h) hlt (hle.symm ▸ hR)
      rw [h'.2.2, hle] at hp
      exact (lt_irrefl _ hp).elim
    · exact he
    · have hp := deficit_strict (h := h) hgt (h'.2.2.symm ▸ hR)
      rw [h'.2.2, hle] at hp
      exact (lt_irrefl _ hp).elim
  · refine ⟨u, ⟨huw, hu.2, hue'⟩, ?_⟩
    intro u' h'
    rcases lt_trichotomy u' u with hlt | he | hgt
    · have hp := excess_strict (h := h) hlt (h'.2.2.symm ▸ hR)
      rw [h'.2.2, hue'] at hp
      exact (lt_irrefl _ hp).elim
    · exact he
    · have hp := excess_strict (h := h) hgt (hue'.symm ▸ hR)
      rw [h'.2.2, hue'] at hp
      exact (lt_irrefl _ hp).elim

/-- All feasible competitors are tested on the same label type. -/
def IsSmoothMinimum (p : X → ℝ) (R : ℝ) (q : X → ℝ) : Prop :=
  (∀ x, 0 ≤ q x) ∧ (∑ x, q x) = 1 ∧ totalVariationMass p q ≤ R ∧
    ∀ y : X → ℝ, (∀ x, 0 ≤ y x) → (∑ x, y x) = 1 →
      totalVariationMass p y ≤ R → collisionMass q ≤ collisionMass y

theorem eq_of_variation_le_zero {p y : X → ℝ} (h : totalVariationMass p y ≤ 0) :
    y = p := by
  funext x
  have hs : (∑ j, |y j - p j|) ≤ 0 := by
    unfold totalVariationMass at h
    linarith
  have hx : |y x - p x| ≤ ∑ j, |y j - p j| :=
    single_le_sum (fun j _ => abs_nonneg (y j - p j)) (mem_univ x)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hx.trans hs) (abs_nonneg _)))

theorem smooth_minimum_zero (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hP : ∑ x, p x = 1) :
    IsSmoothMinimum p 0 p := by
  refine ⟨hp, hP, by simp [totalVariationMass], ?_⟩
  intro y _ _ hy
  exact le_of_eq (congrArg collisionMass (eq_of_variation_le_zero hy).symm)

theorem uniform_collision_le (y : X → ℝ) {w : ℝ} (hm : ∑ x, y x = ∑ _x : X, w) :
    collisionMass (fun _ : X => w) ≤ collisionMass y := by
  have hexpand :
      (∑ x, (y x - w) ^ 2) =
        collisionMass y - (2 * w) * (∑ x, y x) + collisionMass (fun _ : X => w) := by
    unfold collisionMass
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  have hu : collisionMass (fun _ : X => w) = w * ∑ _x : X, w := by
    simp only [collisionMass, mul_sum, pow_two]
  have hnonneg : 0 ≤ ∑ x, (y x - w) ^ 2 := sum_nonneg fun x _ => sq_nonneg (y x - w)
  rw [hexpand, hm, hu] at hnonneg
  rw [hu]
  nlinarith only [hnonneg]

theorem smooth_minimum_uniform (p : X → ℝ) {w R : ℝ} (hw : 0 ≤ w)
    (hP : ∑ x, p x = 1) (hW : (∑ _x : X, w) = 1) (hR : excess p w ≤ R) :
    IsSmoothMinimum p R (fun _ => w) ∧ collisionMass (fun _ : X => w) = w := by
  have hj : deficit p w = excess p w := by
    have hm := mass_difference p (fun _ => w)
    rw [hW, hP, sub_self] at hm
    exact sub_eq_zero.mp hm.symm
  have hv : totalVariationMass p (fun _ => w) = excess p w := by
    rw [variation_eq_average]
    change (deficit p w + excess p w) / 2 = excess p w
    rw [hj]
    ring
  constructor
  · refine ⟨fun _ => hw, hW, hv.le.trans hR, ?_⟩
    intro y _ hY _
    exact uniform_collision_le y (hY.trans hW.symm)
  · calc
      _ = w * ∑ _x : X, w := by simp only [collisionMass, mul_sum, pow_two]
      _ = w := by rw [hW, mul_one]

/-- Lemma clip in probability units. The height `w` is the reciprocal
of the number of labels. All three branches preserve normalization. -/
theorem smoothing_clipping (p : X → ℝ) {w R : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hP : ∑ x, p x = 1)
    (hW : (∑ _x : X, w) = 1) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    (R = 0 → IsSmoothMinimum p R p) ∧
    (excess p w ≤ R → IsSmoothMinimum p R (fun _ => w) ∧
      collisionMass (fun _ : X => w) = w) ∧
    (0 < R → R < excess p w →
      (∃! l, 0 < l ∧ l < w ∧ deficit p l = R) ∧
      (∃! u, w < u ∧ u ≤ 1 ∧ excess p u = R) ∧
      ∀ l u, 0 < l → l < w → w < u → deficit p l = R → excess p u = R →
        IsSmoothMinimum p R (fun x => clip l u (p x))) := by
  refine ⟨?_, smooth_minimum_uniform p hw₀ hP hW, ?_⟩
  · intro h
    subst R
    exact smooth_minimum_zero p hp hP
  intro hpos hinterior
  obtain ⟨hl, hu⟩ := interior_heights p hp hP hW hw₀ hw₁ hpos hinterior
  refine ⟨hl, hu, ?_⟩
  intro l u hl0 hlw huw hJ hE
  have hlu := (hlw.trans huw).le
  obtain ⟨hc, hm, hv⟩ := clipped_feasible p hl0.le hlu hJ hE
  refine ⟨hc, hm.trans hP, hv.le, ?_⟩
  intro y _ hY hTV
  have hcost := clipped_collision_le p y hlu hJ hE (hY.trans hP.symm) hTV
  have hdist : 0 ≤ ∑ x, (clip l u (p x) - y x) ^ 2 :=
    sum_nonneg fun x _ => sq_nonneg (clip l u (p x) - y x)
  linarith

end Finite
end
end SmoothEntropyRelease
