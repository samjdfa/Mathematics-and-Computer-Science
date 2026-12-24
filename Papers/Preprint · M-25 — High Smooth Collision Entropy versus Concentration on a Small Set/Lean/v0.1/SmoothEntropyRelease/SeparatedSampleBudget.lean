import SmoothEntropyRelease.SeparatedDecision

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

def separatedOuterDraws (δ ζ : ℝ) : ℕ :=
  ⌈8 * δ⁻¹^2 * Real.log (4/ζ)⌉₊

theorem separated_outer_tail_budget {δ ζ : ℝ} (hδ : 0 < δ) (hζ : 0 < ζ) (hζ' : ζ < 1/2) :
    let k := separatedOuterDraws δ ζ
    0 < k ∧ 2*Real.exp (-(k : ℝ)*δ^2/8) ≤ ζ/2 := by
  intro k
  have h4 : 1 < 4/ζ := (one_lt_div₀ hζ).mpr (by linarith)
  have hLog : 0 < Real.log (4/ζ) := Real.log_pos h4
  have harg : 0 < 8*δ⁻¹^2*Real.log (4/ζ) := by positivity
  have hceil : 8*δ⁻¹^2*Real.log (4/ζ) ≤ (k : ℝ) := Nat.le_ceil _
  refine ⟨by exact_mod_cast harg.trans_le hceil,?_⟩
  have hm := mul_le_mul_of_nonneg_right hceil (sq_nonneg δ)
  have he : (8*δ⁻¹^2*Real.log (4/ζ))*δ^2 = 8*Real.log (4/ζ) := by
    field_simp [hδ.ne'] <;> ring
  rw [he] at hm
  have h := Real.exp_le_exp.mpr (show -(k : ℝ)*δ^2/8 ≤ -Real.log (4/ζ) by linarith only [hm])
  rw [Real.exp_neg,Real.exp_log (by positivity : 0 < 4/ζ),inv_div] at h
  linarith only [h]

theorem sample_confidence_split {k : ℕ} {ζ : ℝ} (hk : 0 < k)
    (hζ : 0 < ζ) (hζ' : ζ < 1/2) :
    let β := ζ/(2*(k : ℝ))
    0 < β ∧ β < 1/2 ∧ (k : ℝ)*β = ζ/2 := by
  intro β
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨div_pos hζ (by positivity),?_ ,?_⟩
  · apply (div_lt_iff₀ (by positivity : 0 < 2*(k : ℝ))).mpr
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [hk1,hζ']
  · dsimp [β]
    field_simp [hk0.ne'] <;> ring

/-- The manuscript's exact outer sample count and an instantiated
affine estimator achieve the requested error once the sharp
empirical CDF tail has been supplied for the sampled mass law. -/
theorem separated_sample_size_reduction {N m c d t : ℕ}
    (C : BitStrings N → BitStrings m) (hc : 0 < c) (hcd : c < d) (ht : t < m)
    {ρY ζ : ℝ} (hY : 0 ≤ ρY) (hY' : ρY < (c : ℝ)/d)
    (hζ : 0 < ζ) (hζ' : ζ < 1/2)
    (hDKW :
      let δ := (c : ℝ)/d-ρY
      let k := separatedOuterDraws δ ζ
      finiteEventMass (tensorLaw (uniformLaw (BitStrings N))) (massCDFBad (k := k) C δ) ≤
        2*Real.exp (-(k : ℝ)*δ^2/8)) :
    let ρN := (c : ℝ)/d
    let δ := ρN-ρY
    let k := separatedOuterDraws δ ζ
    let τ := 1/(2 : ℝ)^t
    ∃ z (decision : SampledDecisionTape N z k → Prop),
      (collisionPromiseHigh (circuitLaw C) ρY τ →
        finiteEventMass sampledDecisionLaw decision ≤ ζ) ∧
      (collisionPromiseLow (circuitLaw C) ρN τ →
        finiteEventMass sampledDecisionLaw (fun A => ¬ decision A) ≤ ζ) := by
  intro ρN δ k τ
  have hδ : 0 < δ := sub_pos.mpr hY'
  have hd : 0 < (d : ℝ) := by exact_mod_cast hc.trans hcd
  have hρ : ρN < 1 := (div_lt_one hd).mpr (by exact_mod_cast hcd)
  have hδ' : δ ≤ 1 := by dsimp [δ]; linarith only [hρ,hY]
  obtain ⟨hk,hkBudget⟩ := separated_outer_tail_budget hδ hζ hζ'
  let β := ζ/(2*(k : ℝ))
  obtain ⟨hβ,hβ',hβbudget⟩ := sample_confidence_split hk hζ hζ'
  let λ := δ/4
  have hλ : 0 < λ := by dsimp [λ]; positivity
  have hλ' : λ ≤ 1 := by dsimp [λ]; linarith
  let B := fiberSamplingB λ
  let n := fiberRepetitions N β
  let z := fiberTapeBits N n
  let hn : 0 < n := by unfold n fiberRepetitions; omega
  let estimate := probabilityEstimate (B := B) C hn
  have hCount (x : BitStrings m) :
      badCoins (uniformLaw (BitStrings z)) (circuitLaw C x) (1+δ/4) (estimate x) ≤ β := by
    have h := probabilityEstimate_badCoins C hλ hλ' hβ hβ' x
    rw [fiberCount_law C] at h
    exact h
  have hCDF : finiteEventMass (tensorLaw (uniformLaw (BitStrings N)))
      (massCDFBad (k := k) C δ) ≤ ζ/2 := hDKW.trans hkBudget
  obtain ⟨L,hstop,hL,hhigh,hlow⟩ := separated_sampled_decision C hk hc hcd ht estimate
    hY hY' hCDF hCount
  let decision (A : SampledDecisionTape N z k) := ∃ j < L,
    τ < empiricalDual (fun i => estimate (C (A.1 i)) (A.2 i)) ((ρY+ρN)/2) ((2/3 : ℝ)^j)
  refine ⟨z,decision,?_ ,?_⟩
  · intro h
    have hh := hhigh h
    linarith only [hh,hβbudget]
  · intro h
    have hh := hlow h
    linarith only [hh,hβbudget]

end
end SmoothEntropyRelease
