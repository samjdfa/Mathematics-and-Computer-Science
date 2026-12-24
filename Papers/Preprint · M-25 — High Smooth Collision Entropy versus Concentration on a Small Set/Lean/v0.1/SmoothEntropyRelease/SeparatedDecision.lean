import SmoothEntropyRelease.OracleDecision

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

abbrev SampledDecisionTape (N z k : ℕ) :=
  (Fin k → BitStrings N) × (Fin k → BitStrings z)

def sampledDecisionLaw {N z k : ℕ} (A : SampledDecisionTape N z k) : ℝ :=
  tensorLaw (uniformLaw (BitStrings N)) A.1 * tensorLaw (uniformLaw (BitStrings z)) A.2

theorem sampledDecisionLaw_nonneg {N z k : ℕ} (A : SampledDecisionTape N z k) :
    0 ≤ sampledDecisionLaw A := by
  exact mul_nonneg ((tensor_probability (uniformLaw_probability (BitStrings N)) k).1 _)
    ((tensor_probability (uniformLaw_probability (BitStrings z)) k).1 _)

theorem sampleLaw_bad_seed_marginal {N z k : ℕ} (E : (Fin k → BitStrings N) → Prop) :
    finiteEventMass (sampledDecisionLaw (N := N) (z := z) (k := k)) (fun a => E a.1) =
      finiteEventMass (tensorLaw (uniformLaw (BitStrings N))) E := by
  unfold finiteEventMass sampledDecisionLaw
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  by_cases hx : E x
  · simp only [hx,if_true,← mul_sum,(tensor_probability (uniformLaw_probability (BitStrings z)) k).2,
      mul_one]
  · simp [hx]

theorem sampleEvent_subset {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) {E F : Ω → Prop} (h : ∀ x, E x → F x) :
    finiteEventMass μ E ≤ finiteEventMass μ F := by
  unfold finiteEventMass
  apply sum_le_sum
  intro x _
  by_cases he : E x
  · simp [he,h x he]
  · by_cases hf : F x <;> simp [he,hf,hμ x]

theorem sampleEvent_union {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (E F : Ω → Prop) :
    finiteEventMass μ (fun x => E x ∨ F x) ≤ finiteEventMass μ E + finiteEventMass μ F := by
  unfold finiteEventMass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases he : E x <;> by_cases hf : F x <;> simp [he,hf,hμ x]

def sampleMassBad {N m z k : ℕ} (C : BitStrings N → BitStrings m)
    (estimate : BitStrings m → BitStrings z → ℝ) (γ : ℝ)
    (A : SampledDecisionTape N z k) : Prop :=
  ∃ i, ¬ (circuitLaw C (C (A.1 i))/γ ≤ estimate (C (A.1 i)) (A.2 i) ∧
    estimate (C (A.1 i)) (A.2 i) ≤ γ*circuitLaw C (C (A.1 i)))

/-- Condition on the entire sampled seed word. The estimates are
made only for the observed labels; a union bound costs k times the
per-fiber failure, independent of the number of labels. -/
theorem sampled_mass_failure {N m z k : ℕ} (C : BitStrings N → BitStrings m)
    (estimate : BitStrings m → BitStrings z → ℝ) {γ β : ℝ}
    (h : ∀ x, badCoins (uniformLaw (BitStrings z)) (circuitLaw C x) γ (estimate x) ≤ β) :
    finiteEventMass (sampledDecisionLaw (N := N) (z := z) (k := k))
      (sampleMassBad C estimate γ) ≤ (k : ℝ)*β := by
  unfold finiteEventMass sampledDecisionLaw
  rw [Fintype.sum_prod_type]
  let w := tensorLaw (n := k) (uniformLaw (BitStrings z))
  let u := tensorLaw (n := k) (uniformLaw (BitStrings N))
  have hw := tensor_probability (uniformLaw_probability (BitStrings z)) k
  have hu := tensor_probability (uniformLaw_probability (BitStrings N)) k
  have hrow (x : Fin k → BitStrings N) :
      (∑ a : Fin k → BitStrings z, if sampleMassBad C estimate γ (x,a) then u x*w a else 0) ≤
        u x * ((k : ℝ)*β) := by
    simp_rw [← mul_ite,← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hu.1 x)
    let E (i : Fin k) (a : BitStrings z) :=
      ¬ (circuitLaw C (C (x i))/γ ≤ estimate (C (x i)) a ∧
        estimate (C (x i)) a ≤ γ*circuitLaw C (C (x i)))
    have hb (a : Fin k → BitStrings z) :
        (if ∃ i, E i (a i) then w a else 0) ≤ ∑ i, if E i (a i) then w a else 0 := by
      by_cases ha : ∃ i, E i (a i)
      · obtain ⟨i,hi⟩ := ha
        rw [if_pos ⟨i,hi⟩]
        calc
          _ = (if E i (a i) then w a else 0) := by simp [hi]
          _ ≤ _ := single_le_sum (fun j _ => by split <;> simp [hw.1 a]) (mem_univ i)
      · rw [if_neg ha]
        exact sum_nonneg fun i _ => by split <;> simp [hw.1 a]
    calc
      _ ≤ ∑ a : Fin k → BitStrings z, ∑ i, if E i (a i) then w a else 0 :=
        sum_le_sum fun a _ => hb a
      _ = ∑ i, finiteEventMass (uniformLaw (BitStrings z)) (E i) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        exact level_marginal (fun _ : Fin k => uniformLaw (BitStrings z))
          (fun _ => (uniformLaw_probability _).2) i (E i)
      _ ≤ _ := by
        have hh (i : Fin k) : finiteEventMass (uniformLaw (BitStrings z)) (E i) ≤ β := by
          unfold finiteEventMass
          simp_rw [ite_not]
          exact h (C (x i))
        simpa [nsmul_eq_mul] using sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => hh i)
  exact (sum_le_sum fun x _ => hrow x).trans_eq (by rw [← sum_mul,hu.2,one_mul])

def massCDFBad {N m k : ℕ} (C : BitStrings N → BitStrings m) (δ : ℝ)
    (x : Fin k → BitStrings N) : Prop :=
  ∃ v, δ/4 < |(∑ i, if circuitLaw C (C (x i)) ≤ v then (1 : ℝ) else 0)/k -
    ∑ y, circuitLaw C y * (if circuitLaw C y ≤ v then 1 else 0)|

theorem sampled_mass_positive {N m : ℕ} (C : BitStrings N → BitStrings m) (x : BitStrings N) :
    0 < circuitLaw C (C x) := by
  rw [← fiberCount_law C]
  have h : 0 < fiberCount C (C x) := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  exact div_pos (by exact_mod_cast h) (by positivity)

/-- Complete finite-tape separated decision, with the missing sharp
CDF tail isolated as one hypothesis about the outer seed word.
The exact stopping grid is shared by all samples and both promises. -/
theorem separated_sampled_decision {N m z k c d t : ℕ} (C : BitStrings N → BitStrings m)
    (hK : 0 < k) (hc : 0 < c) (hcd : c < d) (ht : t < m)
    (estimate : BitStrings m → BitStrings z → ℝ) {ρY β α : ℝ}
    (hY : 0 ≤ ρY) (hY' : ρY < (c : ℝ)/d)
    (hCDF : finiteEventMass (tensorLaw (uniformLaw (BitStrings N)))
      (massCDFBad (k := k) C ((c : ℝ)/d-ρY)) ≤ α)
    (hcount : ∀ x, badCoins (uniformLaw (BitStrings z)) (circuitLaw C x)
      (1+((c : ℝ)/d-ρY)/4) (estimate x) ≤ β) :
    let ρN := (c : ℝ)/d
    let τ := 1/(2 : ℝ)^t
    let floor := 1/((d : ℝ)*2^m)
    ∃ L (hstop : ∃ j : ℕ, (2/3 : ℝ)^j ≤ floor),
      L = gridLength (2/3) floor hstop ∧
      let acceptsLow (A : SampledDecisionTape N z k) :=
        ∃ j < L, τ < empiricalDual (fun i => estimate (C (A.1 i)) (A.2 i))
          ((ρY+ρN)/2) ((2/3 : ℝ)^j)
      (collisionPromiseHigh (circuitLaw C) ρY τ →
        finiteEventMass sampledDecisionLaw acceptsLow ≤ α+(k : ℝ)*β) ∧
      (collisionPromiseLow (circuitLaw C) ρN τ →
        finiteEventMass sampledDecisionLaw (fun A => ¬ acceptsLow A) ≤ α+(k : ℝ)*β) := by
  intro ρN τ floor
  let p := circuitLaw C
  let δ := ρN-ρY
  let w := binaryCeiling d
  have hd : 0 < d := hc.trans hcd
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hρ : 0 < ρN := div_pos (by exact_mod_cast hc) hd'
  have hρ1 : ρN < 1 := (div_lt_one hd').mpr (by exact_mod_cast hcd)
  have hD : Fintype.card (BitStrings m) = 2^m := by simp [BitStrings,Fintype.card_pi]
  have hp : probability p := pushLaw_probability C (uniformLaw_probability (BitStrings N))
  have hc₁ : 1 / (Fintype.card (BitStrings m) : ℝ) ≤ τ/2 := by
    rw [hD]
    push_cast
    unfold τ
    rw [div_div_eq_mul_div,one_mul,← pow_succ]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ht)
  have hpow : d ≤ 2^w := Nat.find_spec _
  have hex : ∃ j : ℕ, (2/3 : ℝ)^j ≤ floor := by
    obtain ⟨j,_,hj⟩ := grid_power_stop (m := m) (c := 2) (by norm_num : (0 : ℝ) ≤ 2/3)
      (by norm_num) hd hpow
    exact ⟨j,hj⟩
  let L := gridLength (2/3) floor hex
  obtain ⟨qN,hqN⟩ := collision_optimizer_exists p hp hρ
  have hYmin : ∃ qY, IsSmoothMinimum p ρY qY := by
    rcases hY.eq_or_lt with hy | hy
    · exact ⟨p,hy ▸ smooth_minimum_zero p hp.1 hp.2⟩
    · exact collision_optimizer_exists p hp hy
  obtain ⟨qY,hqY⟩ := hYmin
  let bad (A : SampledDecisionTape N z k) :=
    massCDFBad C δ A.1 ∨ sampleMassBad C estimate (1+δ/4) A
  have hBad : finiteEventMass sampledDecisionLaw bad ≤ α+(k : ℝ)*β := by
    refine (sampleEvent_union _ sampledDecisionLaw_nonneg _ _).trans (add_le_add ?_ ?_)
    · rw [sampleLaw_bad_seed_marginal]
      exact hCDF
    · exact sampled_mass_failure C estimate hcount
  have good (A : SampledDecisionTape N z k) (hA : ¬ bad A) :
      (collisionMass qY ≤ τ/2 → ∀ j < L, empiricalDual (fun i => estimate (C (A.1 i)) (A.2 i))
        ((ρY+ρN)/2) ((2/3 : ℝ)^j) ≤ τ/2) ∧
      (2*τ ≤ collisionMass qN → ∃ j < L, τ < empiricalDual (fun i => estimate (C (A.1 i)) (A.2 i))
        ((ρY+ρN)/2) ((2/3 : ℝ)^j)) := by
    have hδ : 0 < δ := sub_pos.mpr hY'
    have hγ : 0 < 1+δ/4 := by positivity
    have hmiss (i : Fin k) : p (C (A.1 i))/(1+δ/4) ≤ estimate (C (A.1 i)) (A.2 i) ∧
        estimate (C (A.1 i)) (A.2 i) ≤ (1+δ/4)*p (C (A.1 i)) := by
      by_contra hi
      exact hA (Or.inr ⟨i,hi⟩)
    have hs (u : ℝ) (hu : 0 < u) :=
      (empirical_radius_sandwich hK p hp.1 hp.2 _ _ (fun i => sampled_mass_positive C (A.1 i))
        (fun i => (div_pos (sampled_mass_positive C _) hγ).trans_le (hmiss i).1) hY'.le
        (fun v => by
          by_contra! hh
          exact hA (Or.inl ⟨v,hh⟩))
        (fun i => (hmiss i).2)
        (fun i => by have hi := (div_le_iff₀ hγ).mp (hmiss i).1; simpa [mul_comm] using hi)
        hu).2
    obtain ⟨L',_,⟨hex',he⟩,hhi,hlo⟩ :=
      separated_grid_decision p qY qN hp.1 hp.2 hD hc hcd hpow
        (show 0 < τ by unfold τ; positivity) hc₁ hqY hqN (hY'.le.trans hρ1.le) _ hs
    have hL : L' = L := he
    exact hL ▸ And.intro hhi hlo
  refine ⟨L,hex,rfl,?_ ,?_⟩
  · rintro ⟨q,hq,hTV,hHigh⟩
    have hqY' := (hqY.2.2.2 q hq.1 hq.2 hTV).trans hHigh
    refine (sampleEvent_subset _ sampledDecisionLaw_nonneg (fun A hA => ?_)).trans hBad
    by_contra hn
    obtain ⟨j,hj,hj'⟩ := hA
    have hh := (good A hn).1 hqY' j hj
    have hτ : 0 < τ := by unfold τ; positivity
    linarith
  · intro hLow
    have hqN' := hLow qN ⟨hqN.1,hqN.2.1⟩ hqN.2.2.1
    exact (sampleEvent_subset _ sampledDecisionLaw_nonneg (fun A hA => by
      by_contra hn
      exact hA ((good A hn).2 hqN'))).trans hBad

end
end SmoothEntropyRelease
