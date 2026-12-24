import SmoothEntropyRelease.PublicHash
import SmoothEntropyRelease.CountingQueries

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section
open scoped Classical

theorem toeplitz_sub {d ℓ : ℕ} (seed : Fin (d + ℓ - 1) → F₂) (x y : Fin d → F₂) :
    toeplitz seed (x - y) = toeplitz seed x - toeplitz seed y := by
  funext i
  simp [toeplitz, mul_sub, sum_sub_distrib]

/-- The fraction of public Toeplitz seeds that collide on distinct
inputs is exactly the reciprocal of the output-space size. -/
theorem toeplitz_collision_fraction {d ℓ : ℕ} {x y : Fin d → F₂} (hne : x ≠ y) :
    (∑ h : Fin (d + ℓ - 1) → F₂,
      if toeplitz h x = toeplitz h y then (1 : ℝ) else 0) =
        (Fintype.card (Fin (d + ℓ - 1) → F₂) : ℝ) / (Fintype.card (Fin ℓ → F₂) : ℝ) := by
  let map (seed : Fin (d + ℓ - 1) → F₂) := toeplitz seed (x - y)
  let M : ℝ := Fintype.card (Fin (d + ℓ - 1) → F₂)
  let D : ℝ := Fintype.card (Fin ℓ → F₂)
  have hdiff : x - y ≠ fun _ => 0 := by
    intro h
    apply hne
    exact sub_eq_zero.mp h
  have hconstant (z : Fin ℓ → F₂) : fiberCount map z = fiberCount map 0 := by
    simpa [Fintype.card_subtype, fiberCount, map] using toeplitz_uniform_fibers (x - y) hdiff z 0
  have hn := total_fiber_counts map
  simp_rw [hconstant] at hn
  have hreal : D * (fiberCount map 0 : ℝ) = M := by
    dsimp [D, M]
    exact_mod_cast (by simpa using hn)
  have hD : 0 < D := by dsimp [D]; positivity
  have htest (seed : Fin (d + ℓ - 1) → F₂) :
      toeplitz seed x = toeplitz seed y ↔ map seed = 0 := by
    unfold map
    rw [toeplitz_sub, sub_eq_zero]
  simp only [htest]
  rw [← sum_filter]
  change (∑ _z ∈ univ.filter (fun z => map z = 0), (1 : ℝ)) = M / D
  simp only [sum_const, nsmul_eq_mul, mul_one]
  apply (eq_div_iff hD.ne').2
  simpa [fiberCount, mul_comm] using hreal

section Relative

variable {X : Type*} [Fintype X] [DecidableEq X]

def relativeEntropyNat (p q : X → ℝ) : ℝ :=
  ∑ x, p x * Real.log (p x / q x)

def binaryRelativeNat (a b : ℝ) : ℝ :=
  a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))

/-- The finite log-sum inequality, with zero p entries allowed and
positive reference entries. -/
theorem log_sum_group (A : Finset X) (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ x, 0 < q x) (hQ : 0 < groupMass A q) :
    groupMass A p * Real.log (groupMass A p / groupMass A q) ≤
      ∑ x ∈ A, p x * Real.log (p x / q x) := by
  let a := groupMass A p
  let b := groupMass A q
  have ha0 : 0 ≤ a := sum_nonneg fun x _ => hp x
  have hb : 0 < b := hQ
  by_cases haZ : a = 0
  · have hp0 (x : X) (hx : x ∈ A) : p x = 0 := by
      have h := single_le_sum (fun i _ => hp i) hx
      change p x ≤ a at h
      linarith [hp x]
    change a * Real.log (a / b) ≤ _
    rw [haZ, zero_mul]
    have hs : (∑ x ∈ A, p x * Real.log (p x / q x)) = 0 := by
      apply sum_eq_zero
      intro x hx
      rw [hp0 x hx, zero_mul]
    rw [hs]
  · have ha : 0 < a := lt_of_le_of_ne ha0 (Ne.symm haZ)
    let c := a / b
    have hc : 0 < c := div_pos ha hb
    have each (x : X) :
        p x * Real.log c + (p x - c * q x) ≤ p x * Real.log (p x / q x) := by
      by_cases h0 : p x = 0
      · simp only [h0, zero_mul, zero_div, zero_sub, zero_add]
        exact neg_nonpos.mpr (mul_nonneg hc.le (hq x).le)
      · have hx : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm h0)
        have logBound := Real.log_le_sub_one_of_pos (div_pos (mul_pos hc (hq x)) hx)
        have mulBound := mul_le_mul_of_nonneg_left logBound hx.le
        have hcLine : p x * (c * q x / p x - 1) = c * q x - p x := by
          field_simp [h0] <;> ring
        rw [hcLine, Real.log_div (mul_pos hc (hq x)).ne' h0,
          Real.log_mul hc.ne' (hq x).ne'] at mulBound
        rw [Real.log_div h0 (hq x).ne']
        linarith only [mulBound]
    have hs := sum_le_sum (s := A) (fun x _ => each x)
    simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum] at hs
    change a * Real.log c + (a - c * b) ≤ _ at hs
    have hcEq : c * b = a := div_mul_cancel₀ _ hb.ne'
    rwa [hcEq, sub_self, add_zero] at hs

theorem relative_entropy_binary_group {p q : X → ℝ} (hp : probability p)
    (hq : probability q) (positive : ∀ x, 0 < q x) (A : Finset X)
    (ha : A.Nonempty) (hc : Aᶜ.Nonempty) :
    binaryRelativeNat (groupMass A p) (groupMass A q) ≤ relativeEntropyNat p q := by
  have hA : 0 < groupMass A q := by
    obtain ⟨x, hx⟩ := ha
    exact sum_pos' (fun i _ => (positive i).le) ⟨x, hx, positive x⟩
  have hC : 0 < groupMass Aᶜ q := by
    obtain ⟨x, hx⟩ := hc
    exact sum_pos' (fun i _ => (positive i).le) ⟨x, hx, positive x⟩
  have hpC : groupMass Aᶜ p = 1 - groupMass A p := by
    have h := sum_compl_add_sum A p
    change groupMass Aᶜ p + groupMass A p = _ at h
    rw [hp.2] at h
    linarith
  have hqC : groupMass Aᶜ q = 1 - groupMass A q := by
    have h := sum_compl_add_sum A q
    change groupMass Aᶜ q + groupMass A q = _ at h
    rw [hq.2] at h
    linarith
  have h := add_le_add (log_sum_group A p q hp.1 positive hA)
    (log_sum_group Aᶜ p q hp.1 positive hC)
  rw [hpC, hqC, add_comm (∑ x ∈ A, p x * Real.log (p x / q x)), sum_compl_add_sum] at h
  exact h

/-- The final elementary lower bound on the grouped Shannon deficit.
This form also handles a=1 without taking the logarithm of a ratio
with a zero complement mass. -/
theorem binary_deficit_lower {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 < b) (hb1 : b < 1) :
    a * (Real.log (a / b) - 1) ≤ binaryRelativeNat a b := by
  have htail : -a ≤ (1 - a) * Real.log ((1 - a) / (1 - b)) := by
    by_cases h : a = 1
    · subst a
      simp
    · have ha' : 0 < 1 - a := sub_pos.mpr (lt_of_le_of_ne ha1 h)
      have hb' : 0 < 1 - b := sub_pos.mpr hb1
      have hfirst : (1 - a) ≤ (1 - a) / (1 - b) := (le_div_iff₀ hb').2
        (by nlinarith only [mul_nonneg hb.le ha'.le])
      have hlog := Real.log_le_log ha' hfirst
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr ha')
      rw [Real.log_inv] at hinv
      have hscaled := mul_le_mul_of_nonneg_left hinv ha'.le
      have he : (1 - a) * ((1 - a)⁻¹ - 1) = a := by field_simp [ha'.ne'] <;> ring
      rw [he] at hscaled
      have hbetter := mul_le_mul_of_nonneg_left hlog ha'.le
      linarith
  unfold binaryRelativeNat
  linarith only [htail]

end Relative
end
end SmoothEntropyRelease
