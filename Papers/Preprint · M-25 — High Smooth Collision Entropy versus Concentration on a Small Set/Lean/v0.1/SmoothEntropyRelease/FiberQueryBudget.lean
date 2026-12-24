import SmoothEntropyRelease.FiberAlgorithm
import SmoothEntropyRelease.DriftingMajority

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

def tracedThresholdSearch (test : ℕ → Bool) :
    ℕ → ℕ → ℕ → (ℕ × ℕ) × List ℕ
  | 0, lo, hi => ((lo,hi),[])
  | k+1, lo, hi =>
      if hi ≤ lo+1 then ((lo,hi),[]) else
      let mid := (lo+hi)/2
      let r := if test mid then tracedThresholdSearch test k lo mid else
        tracedThresholdSearch test k mid hi
      (r.1,mid :: r.2)

theorem tracedThresholdSearch_endpoints (P : ℕ → Bool) (k lo hi : ℕ) :
    (tracedThresholdSearch P k lo hi).1 = firstTrueSearch P k lo hi := by
  induction k generalizing lo hi with
  | zero => rfl
  | succ k ih =>
      by_cases hh : hi ≤ lo+1
      · simp [tracedThresholdSearch,firstTrueSearch,hh]
      · by_cases ht : P ((lo+hi)/2) = true <;>
          simp [tracedThresholdSearch,firstTrueSearch,hh,ht,ih]

theorem tracedThresholdSearch_cost (P : ℕ → Bool) (k lo hi : ℕ) (h : lo < hi) :
    (tracedThresholdSearch P k lo hi).2.length ≤ k ∧
      ∀ j ∈ (tracedThresholdSearch P k lo hi).2, lo < j ∧ j < hi := by
  induction k generalizing lo hi with
  | zero => simp [tracedThresholdSearch]
  | succ k ih =>
      by_cases hh : hi ≤ lo+1
      · simp [tracedThresholdSearch,hh]
      · let mid := (lo+hi)/2
        have h₁ : lo < mid := by dsimp [mid]; omega
        have h₂ : mid < hi := by dsimp [mid]; omega
        by_cases ht : P mid = true
        · obtain ⟨hL,hP⟩ := ih lo mid h₁
          simpa [tracedThresholdSearch,hh,mid,ht,h₁,h₂] using
            (show (tracedThresholdSearch P k lo mid).2.length+1 ≤ k+1 ∧
              ∀ j ∈ (tracedThresholdSearch P k lo mid).2, lo < j ∧ j < hi from
              ⟨by omega,fun j hj => ⟨(hP j hj).1,(hP j hj).2.trans h₂⟩⟩)
        · obtain ⟨hL,hP⟩ := ih mid hi h₂
          simpa [tracedThresholdSearch,hh,mid,ht,h₁,h₂] using
            (show (tracedThresholdSearch P k mid hi).2.length+1 ≤ k+1 ∧
              ∀ j ∈ (tracedThresholdSearch P k mid hi).2, lo < j ∧ j < hi from
              ⟨by omega,fun j hj => ⟨h₁.trans (hP j hj).1,(hP j hj).2⟩⟩)

/-- Each performed comparison has between one and cap witnesses.
The upper sentinel is never queried. -/
theorem capped_count_trace {N cap budget : ℕ} (A : Finset (BitStrings N))
    (hbudget : cap+1 ≤ 2^budget) :
    let trace := tracedThresholdSearch (cappedThreshold A cap) budget 0 (cap+1)
    trace.1.1 = min cap A.card ∧ trace.2.length ≤ budget ∧
      ∀ j ∈ trace.2, 0 < j ∧ j ≤ cap := by
  intro trace
  have h := tracedThresholdSearch_cost (cappedThreshold A cap) budget 0 (cap+1) (by omega)
  refine ⟨?_,h.1,fun j hj => ⟨(h.2 j hj).1,Nat.le_of_lt_succ (h.2 j hj).2⟩⟩
  rw [show trace.1 = firstTrueSearch (cappedThreshold A cap) budget 0 (cap+1) from
    tracedThresholdSearch_endpoints _ _ _ _]
  exact capped_count_search A hbudget

def fiberSamplingB (λ : ℝ) : ℕ := ⌈128/λ^2⌉₊

def fiberRepetitions (N : ℕ) (β : ℝ) : ℕ :=
  2*⌈4*Real.log (((N : ℝ)+1)/β)⌉₊+1

def fiberThresholdBits (λ : ℝ) : ℕ := binaryCeiling (8*fiberSamplingB λ+1)

theorem fiber_samplingB_spec {λ : ℝ} (hλ : 0 < λ) (hλ' : λ ≤ 1) :
    0 < fiberSamplingB λ ∧ 128 ≤ λ^2*(fiberSamplingB λ : ℝ) ∧
      (fiberSamplingB λ : ℝ) ≤ 129/λ^2 := by
  have hpos : 0 < (128 : ℝ)/λ^2 := by positivity
  have h := Nat.le_ceil (128/λ^2)
  have hc := Nat.ceil_lt_add_one hpos.le
  have hsq : λ^2 ≤ 1 := by nlinarith only [sq_nonneg λ,mul_nonneg hλ.le (sub_nonneg.mpr hλ')]
  refine ⟨by exact_mod_cast hpos.trans_le h,?_,?_⟩
  · have hh := (div_le_iff₀ (sq_pos_of_pos hλ)).mp h
    nlinarith only [hh]
  · have hh := mul_lt_mul_of_pos_right hc (sq_pos_of_pos hλ)
    have he : (128/λ^2+1)*λ^2 = 128+λ^2 := by field_simp; ring
    rw [he] at hh
    apply (le_div_iff₀ (sq_pos_of_pos hλ)).mpr
    linarith only [hh,hsq]

theorem fiber_threshold_bits_bound {λ : ℝ} (hλ : 0 < λ) (hλ' : λ ≤ 1) :
    (fiberThresholdBits λ : ℝ) < 12+2*Real.logb 2 (1/λ) := by
  have hpow : (2 : ℝ)^fiberThresholdBits λ < 4096/λ^2 := by
    have h := (binaryCeiling_bounds (n := 8*fiberSamplingB λ+1) (by omega)).2
    have hh : (2 : ℝ)^fiberThresholdBits λ < 2*(8*(fiberSamplingB λ : ℝ)+1) := by
      exact_mod_cast h
    have hB := (fiber_samplingB_spec hλ hλ').2.2
    have h1 := mul_lt_mul_of_pos_right hh (sq_pos_of_pos hλ)
    have h2 := (le_div_iff₀ (sq_pos_of_pos hλ)).mp hB
    have h3 : λ^2 ≤ 1 := by nlinarith only [mul_nonneg hλ.le (sub_nonneg.mpr hλ')]
    apply (lt_div_iff₀ (sq_pos_of_pos hλ)).mpr
    nlinarith only [h1,h2,h3]
  have hl := Real.log_lt_log (by positivity : 0 < (2 : ℝ)^fiberThresholdBits λ) hpow
  rw [Real.log_pow,Real.log_div (by norm_num) (by positivity),Real.log_pow,
    show (4096 : ℝ) = 2^12 by norm_num,Real.log_pow] at hl
  unfold Real.logb
  rw [Real.log_div (by norm_num) hλ.ne',Real.log_one,zero_sub]
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := (div_lt_div_iff_of_pos_right hln).mpr hl
  exact h.trans_eq (by field_simp [hln.ne']; ring)

theorem fiber_repetition_failure {N : ℕ} {β : ℝ} (hβ : 0 < β) (hβ' : β < 1/2) :
    (N : ℝ)*Real.exp (-(fiberRepetitions N β : ℝ)/8) ≤ β := by
  let a := ((N : ℝ)+1)/β
  have ha : 0 < a := by dsimp [a]; positivity
  have h := Nat.le_ceil (4*Real.log a)
  have hn : 8*Real.log a ≤ (fiberRepetitions N β : ℝ) := by
    unfold fiberRepetitions
    change 8*Real.log a ≤ ((2*⌈4*Real.log a⌉₊+1 : ℕ) : ℝ)
    push_cast
    linarith
  have he := Real.exp_le_exp.mpr (show -(fiberRepetitions N β : ℝ)/8 ≤ -Real.log a by linarith)
  rw [Real.exp_neg,Real.exp_log ha] at he
  calc
    _ ≤ (N : ℝ)*a⁻¹ := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ β := by
      dsimp [a]
      rw [inv_div]
      apply (le_div_iff₀ (by positivity : 0 < (N : ℝ)+1)).mpr
      linarith only [hβ]

theorem approximate_fiber_tail {N B n : ℕ} (A : Finset (BitStrings N)) {λ : ℝ}
    (hn : 0<n) (hodd : n%2=1) (hB : 0<B) (hλ : 0<λ) (hλ' : λ≤1)
    (hnum : 128≤λ^2*(B:ℝ)) :
    finiteEventMass fiberTapeLaw (fun tape : FiberTapes N n =>
      ¬ ((A.card : ℝ)/(1+λ) ≤ (truncatedFiberEstimate (B := B) A hn tape : ℝ) ∧
        (truncatedFiberEstimate (B := B) A hn tape : ℝ) ≤ (1+λ)*A.card)) ≤
          (N:ℝ)*Real.exp (-(n:ℝ)/8) := by
  have hconf := all_level_medians (n := n) A hodd hB hλ hnum
  have hnon (t : FiberTapes N n) := (fiberTape_probability N n).1 t
  have hsub (t : FiberTapes N n) :
      ¬ ((A.card : ℝ)/(1+λ) ≤ (truncatedFiberEstimate (B := B) A hn t : ℝ) ∧
        (truncatedFiberEstimate (B := B) A hn t : ℝ) ≤ (1+λ)*A.card) →
        ∃ i, ¬ levelAccurate A B λ hn t i := by
    intro h
    by_contra! hg
    exact h (truncatedFiberEstimate_good A hB hn hλ hλ' t hg)
  have hmass : _ ≤ finiteEventMass fiberTapeLaw (fun t : FiberTapes N n =>
      ∃ i, ¬ levelAccurate A B λ hn t i) := by
    unfold finiteEventMass
    apply sum_le_sum
    intro t _
    split
    · rename_i ht
      rw [if_pos (hsub t ht)]
    · split <;> simp [hnon t]
  exact hmass.trans hconf

/-- The manuscript's explicit approximate counter has the required
multiplicative confidence and a query trace bounded by one initial
search plus one search per sampled level and repetition. -/
theorem approximate_fiber_confidence {N : ℕ} (A : Finset (BitStrings N)) {λ β : ℝ}
    (hλ : 0 < λ) (hλ' : λ ≤ 1) (hβ : 0 < β) (hβ' : β < 1/2) :
    let B := fiberSamplingB λ
    let n := fiberRepetitions N β
    let hn : 0 < n := by unfold n fiberRepetitions; omega
    finiteEventMass fiberTapeLaw (fun tape : FiberTapes N n =>
      ¬ ((A.card : ℝ)/(1+λ) ≤ (truncatedFiberEstimate (B := B) A hn tape : ℝ) ∧
        (truncatedFiberEstimate (B := B) A hn tape : ℝ) ≤ (1+λ)*A.card)) ≤ β := by
  intro B n hn
  obtain ⟨hB,hnum,_⟩ := fiber_samplingB_spec hλ hλ'
  have hodd : n%2 = 1 := by unfold n fiberRepetitions; omega
  exact (approximate_fiber_tail A hn hodd hB hλ hλ' hnum).trans (fiber_repetition_failure hβ hβ')

end
end SmoothEntropyRelease
