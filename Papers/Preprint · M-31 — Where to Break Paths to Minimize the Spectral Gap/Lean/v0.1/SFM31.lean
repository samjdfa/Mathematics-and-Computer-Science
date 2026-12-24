import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SFM31
open Finset

def update {V : Type*} (vertices : Finset V) (x : V → ℝ)
    (transfer : V → V → ℝ) (v : V) : ℝ :=
  x v - ∑ w ∈ vertices, transfer v w

/-- Opposite transfers on the two ends of each edge preserve the total.
An inactive pair is represented by a zero transfer. -/
theorem update_total {V : Type*} (vertices : Finset V) (x : V → ℝ)
    (transfer : V → V → ℝ)
    (odd : ∀ v w, transfer v w = -transfer w v) :
    (∑ v ∈ vertices, update vertices x transfer v) = ∑ v ∈ vertices, x v := by
  have zero : (∑ v ∈ vertices, ∑ w ∈ vertices, transfer v w) = 0 := by
    have swap : (∑ v ∈ vertices, ∑ w ∈ vertices, transfer v w) =
        -(∑ v ∈ vertices, ∑ w ∈ vertices, transfer v w) := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro v _
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun w _ => odd w v
    linarith
  simp only [update, sum_sub_distrib, zero, sub_zero]

/-- The iteration in the rounding-error proof, in fixed-point form.
The paper substitutes C = (n-1)u²/(4nγ²β). -/
theorem iterate_error (err : ℕ → ℝ) (r C : ℝ) (nonneg : 0 ≤ r)
    (step : ∀ n, err (n + 1) ≤ r * err n + (1 - r) * C) :
    ∀ n, err n ≤ r ^ n * err 0 + (1 - r ^ n) * C := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      err (n + 1) ≤ r * err n + (1 - r) * C := step n
      _ ≤ r * (r ^ n * err 0 + (1 - r ^ n) * C) + (1 - r) * C :=
        add_le_add_right (mul_le_mul_of_nonneg_left ih nonneg) _
      _ = r ^ (n + 1) * err 0 + (1 - r ^ (n + 1)) * C := by rw [pow_succ]; ring

/-- The discrete part of finite termination, once squared grid energy
is monotone and strictly decreases at every nonzero transfer. -/
theorem eventually_no_transfer (energy : ℕ → ℕ) (active : ℕ → Prop)
    (monotoneStep : ∀ n, energy (n + 1) ≤ energy n)
    (strictStep : ∀ n, active n → energy (n + 1) < energy n) :
    ∃ cutoff, ∀ n, cutoff ≤ n → ¬ active n := by
  classical
  let possible (e : ℕ) := ∃ n, energy n = e
  have existsValue : ∃ e, possible e := ⟨energy 0, 0, rfl⟩
  obtain ⟨cutoff, minimal⟩ := Nat.find_spec existsValue
  have after : ∀ n ≥ cutoff, energy n ≤ energy cutoff := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih => exact (monotoneStep n).trans ih
  refine ⟨cutoff, ?_⟩
  intro n hn moving
  have lower : Nat.find existsValue ≤ energy (n + 1) :=
    Nat.find_min' existsValue ⟨n + 1, rfl⟩
  have strict := (strictStep n moving).trans_le (after n hn)
  omega

/-- The strict ratio bound from nearest-grid rounding yields strict
dissipation whenever a signed transfer is nonzero. -/
theorem strict_edge_dissipation (γ diff transfer : ℝ) (nonzero : transfer ≠ 0)
    (sameSign : 0 < diff * transfer)
    (bound : |transfer| < 2 * γ * |diff|) :
    0 < 2 * γ * diff * transfer - transfer ^ 2 := by
  by_cases pos : 0 < transfer
  · have diffPos : 0 < diff := by
      by_contra! h
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h pos.le)) sameSign
    rw [abs_of_pos pos, abs_of_pos diffPos] at bound
    nlinarith only [mul_lt_mul_of_pos_right bound pos]
  · have neg : transfer < 0 := lt_of_le_of_ne (le_of_not_gt pos) nonzero
    have diffNeg : diff < 0 := by
      by_contra! h
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h neg.le)) sameSign
    rw [abs_of_neg neg, abs_of_neg diffNeg] at bound
    nlinarith only [mul_lt_mul_of_pos_right bound (neg_pos.mpr neg)]

theorem strict_step_descent {E : Type*} (edges : Finset E) (γ : ℝ) (positive : 0 < γ)
    (diff transfer : E → ℝ) (before after : ℝ)
    (active : ∃ e ∈ edges, transfer e ≠ 0)
    (rounding : ∀ e ∈ edges, transfer e ≠ 0 →
      0 < diff e * transfer e ∧ |transfer e| < 2 * γ * |diff e|)
    (descent : after ≤ before -
      (∑ e ∈ edges, (2 * γ * diff e * transfer e - transfer e ^ 2)) / γ) :
    after < before := by
  have point : ∀ e ∈ edges, transfer e ≠ 0 →
      0 < 2 * γ * diff e * transfer e - transfer e ^ 2 := by
    intro e he nonzero
    exact strict_edge_dissipation γ (diff e) (transfer e) nonzero
      (rounding e he nonzero).1 (rounding e he nonzero).2
  have total : 0 < ∑ e ∈ edges, (2 * γ * diff e * transfer e - transfer e ^ 2) := by
    apply sum_pos'
    · intro e he
      by_cases h : transfer e = 0
      · simp [h]
      · exact (point e he h).le
    · obtain ⟨e, he, h⟩ := active
      exact ⟨e, he, point e he h⟩
  exact descent.trans_lt (sub_lt_self _ (div_pos total positive))

end SFM31

namespace SFM31

theorem rounded_transfer_ratio (grid gain diff sent : ℝ)
    (gainNonnegative : 0 ≤ gain) (errorBound : |sent - gain * diff| ≤ grid / 2)
    (threshold : grid / 2 < gain * |diff|) :
    |sent| < 2 * gain * |diff| := by
  have scaledMagnitude : |gain * diff| = gain * |diff| := by
    rw [abs_mul, abs_of_nonneg gainNonnegative]
  have triangle := abs_add_le (sent - gain * diff) (gain * diff)
  rw [sub_add_cancel, scaledMagnitude] at triangle
  linarith only [triangle, errorBound, threshold]

end SFM31

namespace SFM31

/-- Rounding the magnitude with a ceiling shifted by one half implements
nearest-grid rounding with ties towards zero. -/
noncomputable def roundedMagnitude (grid x : ℝ) : ℝ :=
  grid * ((Int.ceil (|x| / grid - 1 / 2) : ℤ) : ℝ)

noncomputable def roundTowardZero (grid x : ℝ) : ℝ :=
  if x < 0 then -roundedMagnitude grid x else roundedMagnitude grid x

theorem roundedMagnitude_nonneg (grid x : ℝ) (positive : 0 < grid) :
    0 ≤ roundedMagnitude grid x := by
  have ratio : 0 ≤ |x| / grid := div_nonneg (abs_nonneg _) positive.le
  have integer : (-1 : ℤ) < Int.ceil (|x| / grid - 1 / 2) := Int.lt_ceil.mpr (by
    norm_num
    linarith)
  have nonnegative : (0 : ℤ) ≤ Int.ceil (|x| / grid - 1 / 2) := by omega
  exact mul_nonneg positive.le (by exact_mod_cast nonnegative)

theorem roundedMagnitude_pos_iff (grid x : ℝ) (positive : 0 < grid) :
    0 < roundedMagnitude grid x ↔ grid / 2 < |x| := by
  unfold roundedMagnitude
  rw [mul_pos_iff_of_pos_left positive]
  have equivalence : (0 : ℤ) < Int.ceil (|x| / grid - 1 / 2) ↔ grid / 2 < |x| := by
    rw [Int.lt_ceil]
    norm_num
    rw [lt_div_iff₀ positive]
    ring_nf
  exact (by exact_mod_cast equivalence)

theorem roundedMagnitude_error (grid x : ℝ) (positive : 0 < grid) :
    abs (roundedMagnitude grid x - |x|) ≤ grid / 2 := by
  have scaled : grid * (|x| / grid) = |x| := by
    rw [mul_comm, div_mul_cancel₀ _ positive.ne']
  have lower := mul_le_mul_of_nonneg_left (Int.le_ceil (|x| / grid - 1 / 2)) positive.le
  have upper := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (|x| / grid - 1 / 2)) positive
  unfold roundedMagnitude
  rw [abs_le]
  constructor <;> nlinarith only [scaled, lower, upper]

theorem roundTowardZero_error (grid x : ℝ) (positive : 0 < grid) :
    |roundTowardZero grid x - x| ≤ grid / 2 := by
  have magnitude := roundedMagnitude_error grid x positive
  by_cases negative : x < 0
  · rw [roundTowardZero, if_pos negative]
    rw [abs_of_neg negative] at magnitude
    rw [show -roundedMagnitude grid x - x = -(roundedMagnitude grid x - -x) by ring, abs_neg]
    exact magnitude
  · rw [roundTowardZero, if_neg negative]
    rwa [abs_of_nonneg (le_of_not_gt negative)] at magnitude


theorem roundTowardZero_nonzero_iff (grid x : ℝ) (positive : 0 < grid) :
    roundTowardZero grid x ≠ 0 ↔ grid / 2 < |x| := by
  have magnitude : roundedMagnitude grid x ≠ 0 ↔ 0 < roundedMagnitude grid x :=
    ⟨fun h => lt_of_le_of_ne (roundedMagnitude_nonneg grid x positive) h.symm, fun h => h.ne'⟩
  have test := magnitude.trans (roundedMagnitude_pos_iff grid x positive)
  unfold roundTowardZero
  split_ifs <;> simpa using test

theorem roundTowardZero_odd (grid x : ℝ) (positive : 0 < grid) :
    roundTowardZero grid (-x) = -roundTowardZero grid x := by
  have even : roundedMagnitude grid (-x) = roundedMagnitude grid x := by
    simp [roundedMagnitude]
  rcases lt_trichotomy x 0 with negative | zero | pos
  · rw [roundTowardZero, if_neg (by linarith), roundTowardZero, if_pos negative, even, neg_neg]
  · subst x
    have qzero : roundTowardZero grid 0 = 0 := by
      by_contra h
      have impossible := (roundTowardZero_nonzero_iff grid 0 positive).mp h
      simp only [abs_zero] at impossible
      linarith
    simp [qzero]
  · rw [roundTowardZero, if_pos (by linarith), roundTowardZero, if_neg (not_lt_of_ge pos.le), even]


theorem roundTowardZero_same_sign (grid x : ℝ) (positive : 0 < grid)
    (active : roundTowardZero grid x ≠ 0) : 0 < x * roundTowardZero grid x := by
  have above := (roundTowardZero_nonzero_iff grid x positive).mp active
  have mag := (roundedMagnitude_pos_iff grid x positive).mpr above
  by_cases negative : x < 0
  · rw [roundTowardZero, if_pos negative]
    exact mul_pos_of_neg_of_neg negative (neg_neg_of_pos mag)
  · have xpositive : 0 < x := by
      rw [abs_of_nonneg (le_of_not_gt negative)] at above
      linarith
    rw [roundTowardZero, if_neg negative]
    exact mul_pos xpositive mag

theorem roundTowardZero_strict_ratio (grid gain diff : ℝ) (gridPositive : 0 < grid)
    (gainPositive : 0 < gain) (active : roundTowardZero grid (gain * diff) ≠ 0) :
    0 < diff * roundTowardZero grid (gain * diff) ∧
      |roundTowardZero grid (gain * diff)| < 2 * gain * |diff| := by
  have sign := roundTowardZero_same_sign grid (gain * diff) gridPositive active
  rw [mul_assoc, mul_pos_iff_of_pos_left gainPositive] at sign
  have threshold := (roundTowardZero_nonzero_iff grid (gain * diff) gridPositive).mp active
  rw [abs_mul, abs_of_nonneg gainPositive.le] at threshold
  exact ⟨sign, rounded_transfer_ratio grid gain diff _ gainPositive.le
    (roundTowardZero_error grid (gain * diff) gridPositive) threshold⟩

/-- Strict loss for the actual grid rounding, once the incidence-matrix
estimate for the step has been supplied. -/
theorem descent_for_rounded_transfers {E : Type*} (edges : Finset E)
    (grid gain : ℝ) (gridPositive : 0 < grid) (gainPositive : 0 < gain)
    (diff : E → ℝ) (before after : ℝ)
    (active : ∃ e ∈ edges, roundTowardZero grid (gain * diff e) ≠ 0)
    (descent : after ≤ before -
      (∑ e ∈ edges, (2 * gain * diff e * roundTowardZero grid (gain * diff e) -
        (roundTowardZero grid (gain * diff e)) ^ 2)) / gain) :
    after < before :=
  strict_step_descent edges gain gainPositive diff
    (fun e => roundTowardZero grid (gain * diff e)) before after active
    (fun e _ h => roundTowardZero_strict_ratio grid gain (diff e) gridPositive gainPositive h)
    descent

end SFM31
