import SmoothEntropyRelease.SampledPrimalWitness

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

private theorem charge_sample_errors {N m z k : ℕ} (C : BitStrings N → BitStrings m)
    (est : BitStrings m → BitStrings z → ℝ) (γ : ℝ) {β α : ℝ}
    (hf : ∀ x, badCoins (uniformLaw (BitStrings z)) (circuitLaw C x) γ (est x) ≤ β)
    (bad : (Fin k → BitStrings N) → Prop) (wrong : SampledDecisionTape N z k → Prop)
    (hb : finiteEventMass (tensorLaw (uniformLaw _)) bad ≤ α)
    (hs : ∀ A, ¬ bad A.1 → ¬ sampleMassBad C est γ A → ¬ wrong A) :
    finiteEventMass sampledDecisionLaw wrong ≤ α+(k:ℝ)*β := by
  let E := fun A : SampledDecisionTape N z k => bad A.1
  let F := sampleMassBad C est γ
  have he : finiteEventMass sampledDecisionLaw E ≤ α := by
    change finiteEventMass sampledDecisionLaw (fun A : SampledDecisionTape N z k => bad A.1) ≤ α
    rw [sampleLaw_bad_seed_marginal]
    exact hb
  have hi : ∀ A, wrong A → E A ∨ F A := by
    intro A h
    by_contra! hn
    exact hs A hn.1 hn.2 h
  exact (sampleEvent_subset _ sampledDecisionLaw_nonneg hi).trans
    ((sampleEvent_union _ sampledDecisionLaw_nonneg E F).trans
      (add_le_add he (sampled_mass_failure C est hf)))

private theorem score_mean_estimate {N m z k : ℕ} (C : BitStrings N → BitStrings m)
    (est : BitStrings m → BitStrings z → ℝ) (hk : 0 < k) {δ u : ℝ} (hδ : 0 < δ)
    (hu : 0 < u) (A : SampledDecisionTape N z k) (h : ¬ sampleMassBad C est (1+δ/4) A) :
    |(∑ i, sampledScore (est (C (A.1 i)) (A.2 i)/u))/(k:ℝ) -
      drawMean A.1 (fun s => sampledScore (circuitLaw C (C s)/u))| ≤ δ/4 := by
  have hg : 0 < 1+δ/4 := by positivity
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [drawMean,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hk']
  apply (div_le_iff₀ hk').mpr
  calc
    _ ≤ ∑ i, |sampledScore (est (C (A.1 i)) (A.2 i)/u) -
        sampledScore (circuitLaw C (C (A.1 i))/u)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin k, δ/4 := by
      apply sum_le_sum
      intro i _
      have hi := not_not.mp (fun hn => h ⟨i,hn⟩)
      have hp := sampled_mass_positive C (A.1 i)
      exact sampled_multiplicative_error hp ((div_pos hp hg).trans_le hi.1) hu (by positivity)
        (by simpa [mul_comm] using (div_le_iff₀ hg).mp hi.1) hi.2
    _ = _ := by simp [mul_comm]

/-- Run the same finite-grid decision on both promises. The high
case controls every height by a common primal witness. The low case
uses the fixed grid witness of the population law. -/
theorem separated_finite_grid_errors {N m z k c d t : ℕ} (C : BitStrings N → BitStrings m)
    (hk : 0 < k) (hc : 0 < c) (hcd : c < d) (ht : t < m)
    (est : BitStrings m → BitStrings z → ℝ) {ρY β : ℝ} (hy : ρY < (c:ℝ)/d)
    (hf : ∀ x, badCoins (uniformLaw (BitStrings z)) (circuitLaw C x)
      (1+((c:ℝ)/d-ρY)/4) (est x) ≤ β) :
    let ρ := (c:ℝ)/d
    let δ := ρ-ρY
    let τ := 1/(2:ℝ)^t
    let ξ := Real.exp (-(k:ℝ)*δ^2/8)
    ∃ hstop : ∃ j : ℕ, (2/3:ℝ)^j ≤ 1/((d:ℝ)*2^m),
      let L := gridLength (2/3) _ hstop
      let low (A : SampledDecisionTape N z k) := ∃ j < L, τ <
        empiricalDual (fun i => est (C (A.1 i)) (A.2 i)) ((ρY+ρ)/2) ((2/3:ℝ)^j)
      (collisionPromiseHigh (circuitLaw C) ρY τ →
        finiteEventMass sampledDecisionLaw low ≤ 2*ξ+(k:ℝ)*β) ∧
      (collisionPromiseLow (circuitLaw C) ρ τ →
        finiteEventMass sampledDecisionLaw (fun A => ¬ low A) ≤ ξ+(k:ℝ)*β) := by
  intro ρ δ τ ξ
  let p := circuitLaw C
  let μ := uniformLaw (BitStrings N)
  have hp : probability p := pushLaw_probability C (uniformLaw_probability _)
  have hμ : probability μ := uniformLaw_probability _
  have hδ : 0 < δ := sub_pos.mpr hy
  have hτ : 0 < τ := by unfold τ; positivity
  have hd : 0 < (d:ℝ) := by exact_mod_cast hc.trans hcd
  have hρ : 0 < ρ := div_pos (by exact_mod_cast hc) hd
  have hρ' : ρ < 1 := (div_lt_one hd).mpr (by exact_mod_cast hcd)
  have hD : Fintype.card (BitStrings m) = 2^m := by simp [BitStrings,Fintype.card_pi]
  let w := binaryCeiling d
  have hw : d ≤ 2^w := Nat.find_spec _
  obtain ⟨j₀,_,hj₀⟩ := grid_power_stop (m := m) (c := 2) (by norm_num : (0:ℝ) ≤ 2/3)
    (by norm_num) (hc.trans hcd) hw
  let hstop : ∃ j : ℕ, (2/3:ℝ)^j ≤ 1/((d:ℝ)*2^m) := ⟨j₀,hj₀⟩
  refine ⟨hstop,?_⟩
  intro L low
  constructor
  · rintro ⟨q,hq,htv,hcol⟩
    let H := τ/δ
    have hH : 0 < H := div_pos hτ hδ
    have hHd : H*δ = τ := div_mul_cancel₀ _ hδ.ne'
    obtain ⟨E,D,hE,hD',he,hd',hpoint⟩ :=
      bounded_primal_witness p q hp hq htv hcol hτ hδ
    let f := E ∘ C
    let g := D ∘ C
    let B (s : Fin k → BitStrings N) := (∑ i, μ i*f i)+H*δ/4 < drawMean s f
    let B' (s : Fin k → BitStrings N) := (∑ i, μ i*g i)+δ/4 < drawMean s g
    have hB : finiteEventMass (tensorLaw μ) B ≤ ξ :=
      (drawMean_tails μ f hμ hk hH hδ (fun i => hE (C i))).1
    have hB' : finiteEventMass (tensorLaw μ) B' ≤ ξ := by
      simpa only [one_mul] using
        (drawMean_tails μ g hμ hk zero_lt_one hδ (fun i => hD' (C i))).1
    apply charge_sample_errors C est _ hf (fun s => B s ∨ B' s) low
    · exact (sampleEvent_union _ (tensor_probability hμ k).1 _ _).trans
        ((add_le_add hB hB').trans_eq (two_mul ξ).symm)
    · intro A hb hgood
      obtain ⟨hb₁,hb₂⟩ := not_or.mp hb
      have h₁ : drawMean A.1 f ≤ τ := by
        have h := le_of_not_gt hb₁
        change _ ≤ (∑ s, μ s*E (C s))+H*δ/4 at h
        rw [circuit_observable_mean C E] at h
        linarith
      have h₂ : drawMean A.1 g ≤ ρY+3*δ/8 := by
        have h := le_of_not_gt hb₂
        change _ ≤ (∑ s, μ s*D (C s))+δ/4 at h
        rw [circuit_observable_mean C D] at h
        linarith
      rintro ⟨j,_,hj⟩
      let u := (2/3:ℝ)^j
      have hu : 0 < u := by unfold u; positivity
      let v (s : BitStrings N) := sampledScore (p (C s)/u)
      have hlin := drawMean_le_of_pointwise A.1 (fun s => u*v s+0*g s+0)
        (fun s => 1*f s+(2*u)*g s+0) (fun i => by
          simpa [v,f,g] using hpoint (C (A.1 i)) (sampled_mass_positive C _) u hu)
      rw [drawMean_affine hk,drawMean_affine hk] at hlin
      have herr := (abs_le.mp (score_mean_estimate C est hk hδ hu A hgood)).2
      change _ - drawMean A.1 v ≤ δ/4 at herr
      change τ < u*(_-2*((ρY+ρ)/2)) at hj
      have hident : ρ=ρY+δ := by dsimp [δ]; ring
      nlinarith only [h₁,hlin,hj,mul_le_mul_of_nonneg_left herr hu.le,
        mul_le_mul_of_nonneg_left h₂ hu.le,congrArg (fun r : ℝ => u*r) hident]
  · intro hlo
    obtain ⟨q,hq⟩ := collision_optimizer_exists p hp hρ
    have hcq := hlo q ⟨hq.1,hq.2.1⟩ hq.2.2.1
    have hcap : 1/(Fintype.card (BitStrings m):ℝ) ≤ τ/2 := by
      rw [hD]
      push_cast
      unfold τ
      rw [div_div_eq_mul_div,one_mul,← pow_succ]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ht)
    obtain ⟨L',_,⟨hstop',hL⟩,_,hgrid⟩ := separated_grid_decision p q q hp.1 hp.2 hD
      hc hcd hw hτ hcap hq hq hρ'.le (trimDual p ρ) (fun _ _ => ⟨le_rfl,le_rfl⟩)
    obtain ⟨j,hj,htest⟩ := hgrid hcq
    have hjL : j < L := hL ▸ hj
    let u := (2/3:ℝ)^j
    have hu : 0 < u := by unfold u; positivity
    let v (s : BitStrings N) := sampledScore (p (C s)/u)
    let mean := ∑ s, μ s*v s
    let B (s : Fin k → BitStrings N) := drawMean s v < mean-δ/2
    have hB : finiteEventMass (tensorLaw μ) B ≤ ξ := by
      have h := (drawMean_tails μ v hμ hk (by norm_num : (0:ℝ)<2) hδ
        (fun s => sampledScore_bounds (div_nonneg (hp.1 _) hu.le))).2
      simpa only [show 2*δ/4=δ/2 by ring] using h
    apply charge_sample_errors C est _ hf B (fun A => ¬low A) hB
    intro A hb hgood hno
    apply hno
    refine ⟨j,hjL,?_⟩
    have hm : mean = ∑ x, p x*sampledScore (p x/u) :=
      circuit_observable_mean C (fun x => sampledScore (p x/u))
    have ht' : τ < u*(mean-2*ρ) := by
      rw [hm]
      exact (trimDual_sampled p hp.1 ρ hu) ▸ htest
    have h₁ : mean-δ/2 ≤ drawMean A.1 v := le_of_not_gt hb
    have h₂ := (abs_le.mp (score_mean_estimate C est hk hδ hu A hgood)).1
    change -(δ/4) ≤ _-drawMean A.1 v at h₂
    change τ < u*(_-2*((ρY+ρ)/2))
    apply ht'.trans_le
    apply mul_le_mul_of_nonneg_left _ hu.le
    dsimp [δ] at h₁ h₂
    linarith

/-- The specified finite sampling algorithm achieves the manuscript's
error and exact rounded outer sample count with no CDF hypothesis. -/
theorem separated_sample_size_unconditional {N m c d t : ℕ}
    (C : BitStrings N → BitStrings m) (hc : 0 < c) (hcd : c < d) (ht : t < m)
    {ρY ζ : ℝ} (hY : 0 ≤ ρY) (hY' : ρY < (c:ℝ)/d) (hζ : 0 < ζ) (hζ' : ζ < 1/2) :
    let ρ := (c:ℝ)/d
    let δ := ρ-ρY
    let k := separatedOuterDraws δ ζ
    let τ := 1/(2:ℝ)^t
    ∃ z (decision : SampledDecisionTape N z k → Prop),
      (collisionPromiseHigh (circuitLaw C) ρY τ → finiteEventMass sampledDecisionLaw decision ≤ ζ) ∧
      (collisionPromiseLow (circuitLaw C) ρ τ →
        finiteEventMass sampledDecisionLaw (fun A => ¬decision A) ≤ ζ) := by
  intro ρ δ k τ
  have hδ : 0 < δ := sub_pos.mpr hY'
  obtain ⟨hk,htail⟩ := separated_outer_tail_budget hδ hζ hζ'
  let β := ζ/(2*(k:ℝ))
  obtain ⟨hβ,hβ',hbudget⟩ := sample_confidence_split hk hζ hζ'
  let λ := δ/4
  have hλ : 0 < λ := by dsimp [λ]; positivity
  have hλ' : λ ≤ 1 := by
    have hρ : (c:ℝ)/d < 1 := (div_lt_one (by exact_mod_cast hc.trans hcd)).mpr (by exact_mod_cast hcd)
    dsimp [λ,δ,ρ]
    linarith
  let n := fiberRepetitions N β
  have hn : 0 < n := by unfold n fiberRepetitions; omega
  let est := probabilityEstimate (B := fiberSamplingB λ) C hn
  have hf (x) : badCoins (uniformLaw (BitStrings (fiberTapeBits N n))) (circuitLaw C x)
      (1+δ/4) (est x) ≤ β := by
    have h := probabilityEstimate_badCoins C hλ hλ' hβ hβ' x
    rw [← fiberCount_law C]
    exact h
  obtain ⟨stop,high,low⟩ := separated_finite_grid_errors C hk hc hcd ht est hY' hf
  let decision (A : SampledDecisionTape N (fiberTapeBits N n) k) :=
    ∃ j < gridLength (2/3) _ stop, τ < empiricalDual (fun i => est (C (A.1 i)) (A.2 i))
      ((ρY+ρ)/2) ((2/3:ℝ)^j)
  refine ⟨_,decision,fun hp => ?_,fun hp => ?_⟩
  · have h := high hp
    change finiteEventMass sampledDecisionLaw decision ≤ 2*Real.exp (-(k:ℝ)*δ^2/8)+(k:ℝ)*β at h
    linarith only [h,hbudget,htail]
  · have h := low hp
    change finiteEventMass sampledDecisionLaw (fun A => ¬decision A) ≤
      Real.exp (-(k:ℝ)*δ^2/8)+(k:ℝ)*β at h
    linarith only [h,hbudget,htail,(Real.exp_pos (-(k:ℝ)*δ^2/8))]

end
end SmoothEntropyRelease
