import SmoothEntropyRelease.Clipping

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

/-- The sums A_i(k) over fibers above an integer threshold. In particular
A_0 counts labels even when a threshold of -1 includes zero fibers. -/
def upperFiberSum {X : Type*} [Fintype X] (h : X → ℕ) (k : ℤ) (i : ℕ) : ℝ :=
  ∑ x, if k < (h x : ℤ) then (h x : ℝ) ^ i else 0

/-- Equation generalF for the unnormalized clipped counts. The half-open
intervals accommodate integral heights as well as zero fibers. -/
theorem clipped_fiber_square_sum {X : Type*} [Fintype X] (h : X → ℕ)
    {a b : ℤ} {l u : ℝ}
    (hbl : (b : ℝ) ≤ l) (hlb : l < (b : ℝ) + 1)
    (hau : (a : ℝ) < u) (hua : u ≤ (a : ℝ) + 1) (hlu : l < u) :
    collisionMass (fun x => clip l u (h x : ℝ)) =
      upperFiberSum h a 0 * u ^ 2 +
        ((Fintype.card X : ℝ) - upperFiberSum h b 0) * l ^ 2 +
          upperFiberSum h b 2 - upperFiberSum h a 2 := by
  have int_step {k j : ℤ} (hkj : k < j) : (k : ℝ) + 1 ≤ (j : ℝ) := by
    have h' : k + 1 ≤ j := by omega
    exact_mod_cast h'
  have hba : b ≤ a := by
    by_contra! hab
    have hab' := int_step hab
    linarith
  have pointwise (x : X) :
      clip l u (h x : ℝ) ^ 2 =
        (if a < (h x : ℤ) then (1 : ℝ) else 0) * u ^ 2 +
        (1 - if b < (h x : ℤ) then (1 : ℝ) else 0) * l ^ 2 +
        (if b < (h x : ℤ) then (h x : ℝ) ^ 2 else 0) -
        (if a < (h x : ℤ) then (h x : ℝ) ^ 2 else 0) := by
    by_cases htop : a < (h x : ℤ)
    · have hxb := hba.trans_lt htop
      have hxu : u ≤ (h x : ℝ) := hua.trans (by exact_mod_cast int_step htop)
      have hxl := hlu.le.trans hxu
      simp only [clip, max_eq_right hxl, min_eq_left hxu, if_pos htop, if_pos hxb]
      ring
    by_cases hmid : b < (h x : ℤ)
    · have hxl : l ≤ (h x : ℝ) := hlb.le.trans (by exact_mod_cast int_step hmid)
      have hxa : (h x : ℝ) ≤ (a : ℝ) := by exact_mod_cast le_of_not_gt htop
      have hxu := hxa.trans hau.le
      simp only [clip, max_eq_right hxl, min_eq_right hxu, if_neg htop, if_pos hmid]
      ring
    · have hxb : (h x : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_of_not_gt hmid
      have hxl := hxb.trans hbl
      simp only [clip, max_eq_left hxl, min_eq_right hlu.le, if_neg htop, if_neg hmid]
      ring
  unfold collisionMass
  simp_rw [pointwise]
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, upperFiberSum, pow_zero,
    sum_const, card_univ, nsmul_eq_mul, mul_one]

private theorem cast_step {a b : ℤ} (h : a < b) : (a : ℝ) + 1 ≤ (b : ℝ) := by
  have hh : a + 1 ≤ b := by omega
  exact_mod_cast hh

/-- On each closed unit interval, the two moved masses are affine
functions of the height. Either interval may be used at a shared endpoint. -/
theorem threshold_masses {X : Type*} [Fintype X] (h : X → ℕ)
    {k : ℤ} {z : ℝ} (hk : (k : ℝ) ≤ z) (hz : z ≤ (k : ℝ) + 1) :
    excess (fun x => (h x : ℝ)) z = upperFiberSum h k 1 - z * upperFiberSum h k 0 ∧
    deficit (fun x => (h x : ℝ)) z =
      z * ((Fintype.card X : ℝ) - upperFiberSum h k 0) -
        ((∑ x, (h x : ℝ)) - upperFiberSum h k 1) := by
  have high (x : X) (hx : k < (h x : ℤ)) : z ≤ (h x : ℝ) :=
    hz.trans (by exact_mod_cast cast_step hx)
  have low (x : X) (hx : ¬ k < (h x : ℤ)) : (h x : ℝ) ≤ z :=
    (show (h x : ℝ) ≤ (k : ℝ) by exact_mod_cast le_of_not_gt hx).trans hk
  constructor
  · simp only [excess, lowerMass, upperFiberSum, pow_zero, pow_one, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases htop : k < (h x : ℤ)
    · simp [htop, pos, max_eq_left (sub_nonneg.mpr (high x htop))]
    · simp [htop, pos, max_eq_right (sub_nonpos.mpr (low x htop))]
  · have cardSum : (Fintype.card X : ℝ) = ∑ _x : X, (1 : ℝ) := by simp
    rw [cardSum]
    simp only [deficit, raiseMass, upperFiberSum, pow_zero, pow_one,
      ← sum_sub_distrib, mul_sum]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases htop : k < (h x : ℤ)
    · simp [htop, pos, max_eq_right (sub_nonpos.mpr (high x htop))]
    · simp [htop, pos, max_eq_left (sub_nonneg.mpr (low x htop))]

/-- Recover both interior heights from the two integer thresholds. The
positive moved mass forces positive denominators on both sides. -/
theorem interpolate_heights {X : Type*} [Fintype X] (h : X → ℕ)
    {a b : ℤ} {l u R S : ℝ}
    (hbl : (b : ℝ) ≤ l) (hlb : l < (b : ℝ) + 1)
    (hau : (a : ℝ) < u) (hua : u ≤ (a : ℝ) + 1)
    (hS : ∑ x, (h x : ℝ) = S) (hR : 0 < R)
    (he : excess (fun x => (h x : ℝ)) u = R)
    (hj : deficit (fun x => (h x : ℝ)) l = R) :
    0 < upperFiberSum h a 0 ∧
    0 < (Fintype.card X : ℝ) - upperFiberSum h b 0 ∧
    u = (upperFiberSum h a 1 - R) / upperFiberSum h a 0 ∧
    l = (R + S - upperFiberSum h b 1) /
      ((Fintype.card X : ℝ) - upperFiberSum h b 0) := by
  classical
  have hE := (threshold_masses h hau.le hua).1
  have hJ := (threshold_masses h hbl hlb.le).2
  rw [he] at hE
  rw [hj, hS] at hJ
  have high : ∃ x, a < (h x : ℤ) := by
    by_contra! hnone
    have hex : excess (fun x => (h x : ℝ)) u = 0 := by
      apply sum_eq_zero
      intro x _
      have hx : (h x : ℝ) ≤ (a : ℝ) := by exact_mod_cast hnone x
      exact max_eq_right (sub_nonpos.mpr (hx.trans hau.le))
    linarith
  have low : ∃ x, (h x : ℤ) ≤ b := by
    by_contra! hnone
    have hdf : deficit (fun x => (h x : ℝ)) l = 0 := by
      apply sum_eq_zero
      intro x _
      have hx : l ≤ (h x : ℝ) := hlb.le.trans (by exact_mod_cast cast_step (hnone x))
      exact max_eq_right (sub_nonpos.mpr hx)
    linarith
  have high_pos : 0 < upperFiberSum h a 0 := by
    obtain ⟨x, hx⟩ := high
    unfold upperFiberSum
    apply sum_pos'
    · intro j _
      split <;> positivity
    · exact ⟨x, mem_univ _, by simp [hx]⟩
  have low_pos : 0 < (Fintype.card X : ℝ) - upperFiberSum h b 0 := by
    obtain ⟨x, hx⟩ := low
    have cardSum : (Fintype.card X : ℝ) = ∑ _j : X, (1 : ℝ) := by simp
    rw [cardSum]
    unfold upperFiberSum
    rw [← sum_sub_distrib]
    apply sum_pos'
    · intro j _
      split <;> simp
    · exact ⟨x, mem_univ _, by simp [not_lt.mpr hx]⟩
  refine ⟨high_pos, low_pos, (eq_div_iff high_pos.ne').2 ?_, (eq_div_iff low_pos.ne').2 ?_⟩
  · linarith
  · linarith

theorem excess_antitone {X : Type*} [Fintype X] (h : X → ℝ) :
    Antitone (excess h) := by
  intro a b hab
  exact sum_le_sum (fun x _ => max_le_max_right 0 (sub_le_sub_left hab _))

theorem deficit_monotone {X : Type*} [Fintype X] (h : X → ℝ) :
    Monotone (deficit h) := by
  intro a b hab
  exact sum_le_sum (fun x _ => max_le_max_right 0 (sub_le_sub_right hab _))

/-- The ceiling and floor of the two analytic heights give precisely the
two cuts found by the integer comparisons in the counting algorithm. -/
theorem integer_search_boundaries {X : Type*} [Fintype X] (h : X → ℝ)
    {l u R : ℝ} (hR : 0 < R) (he : excess h u = R) (hj : deficit h l = R) :
    ∃ a b : ℤ, (a : ℝ) < u ∧ u ≤ (a : ℝ) + 1 ∧
      (b : ℝ) ≤ l ∧ l < (b : ℝ) + 1 ∧
      (∀ k : ℤ, excess h (k : ℝ) ≤ R ↔ a + 1 ≤ k) ∧
      (∀ k : ℤ, deficit h (k : ℝ) ≤ R ↔ k ≤ b) := by
  let a : ℤ := ⌈u⌉ - 1
  let b : ℤ := ⌊l⌋
  have hau : (a : ℝ) < u := by
    dsimp [a]
    push_cast
    linarith [Int.ceil_lt_add_one u]
  have hua : u ≤ (a : ℝ) + 1 := by
    dsimp [a]
    push_cast
    linarith [Int.le_ceil u]
  have hbl : (b : ℝ) ≤ l := Int.floor_le l
  have hlb : l < (b : ℝ) + 1 := Int.lt_floor_add_one l
  refine ⟨a, b, hau, hua, hbl, hlb, ?_, ?_⟩
  · intro k
    constructor
    · intro hk
      by_contra! hka
      have hka' : k ≤ a := by omega
      have hk_u := (show (k : ℝ) ≤ (a : ℝ) by exact_mod_cast hka').trans_lt hau
      have hpos : 0 < excess h (k : ℝ) := by
        have hle := excess_antitone h hk_u.le
        linarith
      have hs := excess_strict hk_u hpos
      linarith
    · intro hk
      have hu_k := hua.trans (show (a : ℝ) + 1 ≤ (k : ℝ) by exact_mod_cast hk)
      simpa only [he] using excess_antitone h hu_k
  · intro k
    constructor
    · intro hk
      by_contra! hbk
      have hl_k := hlb.trans_le (cast_step hbk)
      have hpos : 0 < deficit h (k : ℝ) := by
        have hle := deficit_monotone h hl_k.le
        linarith
      have hs := deficit_strict hl_k hpos
      linarith
    · intro hk
      have hk_l := (show (k : ℝ) ≤ (b : ℝ) by exact_mod_cast hk).trans hbl
      simpa only [hj] using deficit_monotone h hk_l

end
end SmoothEntropyRelease
