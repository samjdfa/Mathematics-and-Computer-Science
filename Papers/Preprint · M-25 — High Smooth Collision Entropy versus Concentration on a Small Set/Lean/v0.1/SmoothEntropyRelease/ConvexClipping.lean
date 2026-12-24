import SmoothEntropyRelease.Clipping

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

/-- Slopes furnishing supporting lines at positive arguments and ordered
as the argument grows. The cost may be nondifferentiable at zero. -/
structure SupportingSlopes (f slope : ℝ → ℝ) : Prop where
  support : ∀ x y, 0 < x → 0 ≤ y → f x + slope x * (y - x) ≤ f y
  mono : MonotoneOn slope (Set.Ioi 0)

/-- The supporting-line form of the coordinate clipping inequality.
Only positive clipping heights and a nonnegative competitor are needed. -/
theorem convex_coordinate_penalty {f slope : ℝ → ℝ} (h : SupportingSlopes f slope)
    {l u z y : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hy : 0 ≤ y) :
    let c := clip l u z
    f c + slope u * pos (z - c) - slope l * pos (c - z) ≤
      f y + slope u * pos (z - y) - slope l * pos (y - z) := by
  dsimp only
  have hu : 0 < u := hl.trans_le hlu
  have hsu : slope l ≤ slope u := h.mono hl hu hlu
  rcases le_total z l with hz | hz
  · rw [clip, max_eq_left hz, min_eq_right hlu]
    have hs := h.support l y hl hy
    rcases le_total z y with hyz | hyz
    · simp only [pos, max_eq_right (sub_nonpos.mpr hz), max_eq_left (sub_nonneg.mpr hz),
        max_eq_right (sub_nonpos.mpr hyz), max_eq_left (sub_nonneg.mpr hyz)]
      linarith
    · simp only [pos, max_eq_right (sub_nonpos.mpr hz), max_eq_left (sub_nonneg.mpr hz),
        max_eq_left (sub_nonneg.mpr hyz), max_eq_right (sub_nonpos.mpr hyz)]
      nlinarith only [hs, mul_nonneg (sub_nonneg.mpr hsu) (sub_nonneg.mpr hyz)]
  rcases le_total z u with hzu | hzu
  · rw [clip, max_eq_right hz, min_eq_right hzu]
    have hz0 : 0 < z := hl.trans_le hz
    have hs := h.support z y hz0 hy
    have hsz := h.mono hl hz0 hz
    have hzu' := h.mono hz0 hu hzu
    rcases le_total z y with hyz | hyz
    · simp only [sub_self, pos, max_self, max_eq_right (sub_nonpos.mpr hyz),
        max_eq_left (sub_nonneg.mpr hyz), mul_zero, add_zero, sub_zero]
      nlinarith only [hs, mul_nonneg (sub_nonneg.mpr hsz) (sub_nonneg.mpr hyz)]
    · simp only [sub_self, pos, max_self, max_eq_left (sub_nonneg.mpr hyz),
        max_eq_right (sub_nonpos.mpr hyz), mul_zero, add_zero, sub_zero]
      nlinarith only [hs, mul_nonneg (sub_nonneg.mpr hzu') (sub_nonneg.mpr hyz)]
  · rw [clip, max_eq_right hz, min_eq_left hzu]
    have hs := h.support u y hu hy
    rcases le_total z y with hyz | hyz
    · simp only [pos, max_eq_left (sub_nonneg.mpr hzu), max_eq_right (sub_nonpos.mpr hzu),
        max_eq_right (sub_nonpos.mpr hyz), max_eq_left (sub_nonneg.mpr hyz)]
      nlinarith only [hs, mul_nonneg (sub_nonneg.mpr hsu) (sub_nonneg.mpr hyz)]
    · simp only [pos, max_eq_left (sub_nonneg.mpr hzu), max_eq_right (sub_nonpos.mpr hzu),
        max_eq_left (sub_nonneg.mpr hyz), max_eq_right (sub_nonpos.mpr hyz)]
      linarith

/-- Summing the supporting-line inequalities proves a common optimizer
for all costs with the stated supporting slopes. -/
theorem clipped_cost_le {X : Type*} [Fintype X] {f slope : ℝ → ℝ}
    (hf : SupportingSlopes f slope) (h y : X → ℝ) {l u R : ℝ}
    (hl : 0 < l) (hlu : l ≤ u) (hJ : deficit h l = R) (hE : excess h u = R)
    (hy0 : ∀ x, 0 ≤ y x) (hy : (∑ x, y x) = (∑ x, h x))
    (hTV : totalVariationMass h y ≤ R) :
    (∑ x, f (clip l u (h x))) ≤ ∑ x, f (y x) := by
  let c := fun x => clip l u (h x)
  have hRc : raiseMass h c = R := by
    rw [← hJ]
    apply sum_congr rfl
    intro x _
    exact (clip_changes (h := h x) hlu).1
  have hLc : lowerMass h c = R := by
    rw [← hE]
    apply sum_congr rfl
    intro x _
    exact (clip_changes (h := h x) hlu).2
  have hm := mass_difference h y
  rw [hy, sub_self] at hm
  have hEq : lowerMass h y = raiseMass h y := by linarith
  rw [variation_eq_average, hEq] at hTV
  have hfactor := mul_nonneg
    (sub_nonneg.mpr (hf.mono hl (hl.trans_le hlu) hlu : slope l ≤ slope u))
    (sub_nonneg.mpr (show raiseMass h y ≤ R by linarith))
  have sumPenalty :
      (∑ x, f (c x) + slope u * pos (h x - c x) - slope l * pos (c x - h x)) ≤
      ∑ x, f (y x) + slope u * pos (h x - y x) - slope l * pos (y x - h x) :=
    sum_le_sum (fun x _ => convex_coordinate_penalty hf hl hlu (hy0 x))
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at sumPenalty
  change (∑ x, f (c x)) + slope u * lowerMass h c - slope l * raiseMass h c ≤
    (∑ x, f (y x)) + slope u * lowerMass h y - slope l * raiseMass h y at sumPenalty
  rw [hLc, hRc, hEq] at sumPenalty
  nlinarith only [sumPenalty, hfactor]

/-- Positive interior radius gives the entrywise lower bound R/D in
seed units, including at labels of zero original probability. -/
theorem clip_entry_lower {X : Type*} [Fintype X] [Nonempty X]
    (h : X → ℝ) {l u R : ℝ} (hn : ∀ x, 0 ≤ h x)
    (hl : 0 ≤ l) (hlu : l ≤ u) (hJ : deficit h l = R) (x : X) :
    R / (Fintype.card X : ℝ) ≤ clip l u (h x) := by
  have hmass : R ≤ (Fintype.card X : ℝ) * l := by
    rw [← hJ]
    calc
      _ ≤ ∑ _x : X, l := by
        apply sum_le_sum
        intro j _
        exact max_le (sub_le_self _ (hn j)) hl
      _ = _ := by simp
  have hcard : 0 < (Fintype.card X : ℝ) := by positivity
  have low : R / (Fintype.card X : ℝ) ≤ l :=
    (div_le_iff₀ hcard).2 (by simpa only [mul_comm] using hmass)
  exact low.trans (le_min hlu (le_max_left _ _))

end
end SmoothEntropyRelease
