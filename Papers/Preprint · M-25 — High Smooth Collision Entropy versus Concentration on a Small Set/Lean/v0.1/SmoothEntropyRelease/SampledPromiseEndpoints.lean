import SmoothEntropyRelease.SharpRankTail
import SmoothEntropyRelease.SeparatedFiniteDecision

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

/-- Includes the last output threshold and radius one. At these
endpoints the indicated error event is empty on the relevant promise. -/
theorem sampled_decision_all_radii {N m c d t : ℕ}
    (C : BitStrings N → BitStrings m) (hd : 0<d) (hcd : c≤d) (ht : t≤m)
    {ρY ζ : ℝ} (hy : 0≤ρY) (hsep : ρY<(c:ℝ)/d) (hζ : 0<ζ) (hζ' : ζ<1/2) :
    let ρ := (c:ℝ)/d
    let k := separatedOuterDraws (ρ-ρY) ζ
    let τ := 1/(2:ℝ)^t
    ∃ z (low : SampledDecisionTape N z k → Prop),
      (collisionPromiseHigh (circuitLaw C) ρY τ → finiteEventMass sampledDecisionLaw low ≤ ζ) ∧
      (collisionPromiseLow (circuitLaw C) ρ τ →
        finiteEventMass sampledDecisionLaw (fun A => ¬low A) ≤ ζ) := by
  intro ρ k τ
  have hD : Fintype.card (BitStrings m)=2^m := by simp [BitStrings,Fintype.card_pi,F₂]
  rcases ht.eq_or_lt with rfl | htm
  · refine ⟨0,fun _ => True,?_,?_⟩
    · rintro ⟨q,hq,_,hcq⟩
      exact (final_threshold_high_impossible hD q hq hcq).elim
    · intro _; simp [finiteEventMass,hζ.le]
  rcases hcd.eq_or_lt with rfl | hcd'
  · have he : ρ=1 := div_self (by exact_mod_cast hd.ne')
    refine ⟨0,fun _ => False,fun _ => by simp [finiteEventMass,hζ.le],?_⟩
    intro hlow
    obtain ⟨q,hq,hv,hc⟩ := radius_one_high htm hD (circuitLaw C)
      (pushLaw_probability _ (uniformLaw_probability _))
    have h := hlow q hq (he ▸ hv)
    have hτ : 0<τ := by unfold τ; positivity
    change collisionMass q≤τ/2 at hc
    exfalso
    linarith
  · have hc : 0<c := by
      by_contra! h
      have h₀ : c=0 := by omega
      simp [h₀] at hsep
      linarith
    apply separated_sample_size_reduction C hc hcd' htm hy hsep hζ hζ'
    have hδ : 0<ρ-ρY := sub_pos.mpr hsep
    exact sampled_mass_DKW C (separated_outer_tail_budget hδ hζ hζ').1 hδ

theorem doubled_radius_sampled_decision {N m t : ℕ} (C : BitStrings N → BitStrings m)
    (hN : 2≤N) (ht : t<m) :
    let k := 20*N^4
    let δ := inverseSquare N
    let τ := 1/(2:ℝ)^t
    ∃ z (low : SampledDecisionTape N z k → Prop),
      (collisionPromiseHigh (circuitLaw C) δ τ → finiteEventMass sampledDecisionLaw low ≤ 1/3) ∧
      (collisionPromiseLow (circuitLaw C) (2*δ) τ →
        finiteEventMass sampledDecisionLaw (fun A => ¬low A) ≤ 1/3) := by
  intro k δ τ
  have hN₀ : 0<N := by omega
  have hδ : 0<δ := by unfold δ inverseSquare; positivity
  have hsq : 2<N^2 := by nlinarith
  have hr : (2:ℝ)/(N^2:ℕ)=2*δ := by
    dsimp [δ,inverseSquare]; push_cast; ring
  have hk : 0<k := by dsimp [k]; positivity
  let β := (1/3:ℝ)/(2*(k:ℝ))
  obtain ⟨hb,hb',hbudget⟩ := sample_confidence_split hk (by norm_num : 0<(1/3:ℝ)) (by norm_num)
  let λ := δ/4
  have hλ : 0<λ := by unfold λ; positivity
  have hλ' : λ≤1 := by
    have hh : (1:ℝ)≤(N:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (show 1≤N by omega))
    unfold λ δ inverseSquare
    have h := one_div_le_one_div_of_le zero_lt_one hh
    linarith
  let n := fiberRepetitions N β
  have hn : 0<n := by unfold n fiberRepetitions; omega
  let est := probabilityEstimate (B := fiberSamplingB λ) C hn
  have hh := doubled_radius_sample_budget hN₀
  have hs : δ < (2:ℝ)/(N^2:ℕ) := by rw [hr]; linarith
  have hg : (2:ℝ)/(N^2:ℕ)-δ=δ := by rw [hr]; ring
  have hf (x) : badCoins (uniformLaw (BitStrings (fiberTapeBits N n))) (circuitLaw C x)
      (1+((2:ℝ)/(N^2:ℕ)-δ)/4) (est x) ≤ β := by
    rw [hg,←fiberCount_law C]
    exact probabilityEstimate_badCoins C hλ hλ' hb hb' x
  have h := separated_finite_grid_errors (c := 2) (d := N^2) C hk (by decide) hsq ht est hs hf
  dsimp only at h
  rw [hg,hr] at h
  obtain ⟨stop,ha,hl⟩ := h
  let low (A : SampledDecisionTape N (fiberTapeBits N n) k) :=
    ∃ j<gridLength (2/3) _ stop, τ<empiricalDual (fun i => est (C (A.1 i)) (A.2 i))
      ((δ+2*δ)/2) ((2/3:ℝ)^j)
  change 2*Real.exp (-(k:ℝ)*δ^2/8)<1/6 at hh
  refine ⟨_,low,fun h => ?_,fun h => ?_⟩
  · have he := ha h
    change finiteEventMass sampledDecisionLaw low≤2*Real.exp (-(k:ℝ)*δ^2/8)+(k:ℝ)*β at he
    linarith only [he,hh,hbudget]
  · have he := hl h
    change finiteEventMass sampledDecisionLaw (fun A => ¬low A)≤Real.exp (-(k:ℝ)*δ^2/8)+(k:ℝ)*β at he
    linarith only [he,hh,hbudget,Real.exp_pos (-(k:ℝ)*δ^2/8)]

end
end SmoothEntropyRelease
