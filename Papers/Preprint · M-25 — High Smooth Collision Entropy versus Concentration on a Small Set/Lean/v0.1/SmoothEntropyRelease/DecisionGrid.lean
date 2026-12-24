import SmoothEntropyRelease.SampledDual
import SmoothEntropyRelease.OracleGap

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

/-- The actual stopping index is the first height at most the lower
bound on the optimizer. An explicit power bound supplies existence. -/
def gridLength (a floor : ℝ) (h : ∃ j : ℕ, a ^ j ≤ floor) : ℕ := Nat.find h + 1

theorem grid_power_stop {a : ℝ} {c m r d : ℕ}
    (ha : 0 ≤ a) (hc : a ^ c ≤ (1/2 : ℝ)) (hd : 0 < d) (hr : d ≤ 2 ^ r) :
    ∃ j ≤ c * (m + r), a ^ j ≤ (1 : ℝ) / ((d : ℝ) * 2 ^ m) := by
  refine ⟨c * (m + r), le_rfl, ?_⟩
  rw [pow_mul]
  calc
    _ ≤ (1 / 2 : ℝ) ^ (m + r) := pow_le_pow_left₀ (pow_nonneg ha _) hc _
    _ = 1 / ((2 : ℝ) ^ (m + r)) := by rw [div_pow, one_pow]
    _ ≤ 1 / ((d : ℝ) * 2 ^ m) := by
      apply one_div_le_one_div_of_le (by positivity)
      rw [pow_add, mul_comm ((2 : ℝ) ^ m)]
      gcongr
      exact_mod_cast hr

theorem first_grid_bound {a : ℝ} {c m r d : ℕ}
    (ha : 0 ≤ a) (hc : a ^ c ≤ (1/2 : ℝ)) (hd : 0 < d) (hr : d ≤ 2 ^ r)
    (h : ∃ j : ℕ, a ^ j ≤ (1 : ℝ) / ((d : ℝ) * 2 ^ m)) :
    gridLength a (1 / ((d : ℝ) * 2 ^ m)) h ≤ c * (m + r) + 1 := by
  obtain ⟨j,hj,hstop⟩ := grid_power_stop (m := m) ha hc hd hr
  exact Nat.succ_le_succ ((Nat.find_min' h hstop).trans hj)

theorem grid_near_height {a floor w : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hw : w ≤ 1)
    (hf : floor ≤ w) (h : ∃ j : ℕ, a ^ j ≤ floor) :
    ∃ j < gridLength a floor h, w ≤ a ^ j ∧ a ^ j ≤ a⁻¹ * w := by
  have hex : ∃ j : ℕ, a ^ j ≤ w := ⟨Nat.find h, (Nat.find_spec h).trans hf⟩
  let k := Nat.find hex
  have hk : a ^ k ≤ w := Nat.find_spec hex
  have hlim : k ≤ Nat.find h := Nat.find_min' hex ((Nat.find_spec h).trans hf)
  by_cases h0 : k = 0
  · have he : w = 1 := le_antisymm hw (by simpa [h0] using hk)
    refine ⟨0, Nat.succ_pos _, by simp [he], ?_⟩
    rw [he, pow_zero, mul_one]
    exact (one_le_inv₀ ha).2 ha1
  · let j := k - 1
    have hj : j + 1 = k := by dsimp [j]; omega
    have hmin : w < a ^ j := by
      by_contra! hn
      have hle : k ≤ j := Nat.find_min' hex hn
      omega
    have hnear : a ^ j ≤ a⁻¹ * w := by
      rw [← hj, pow_succ] at hk
      rw [inv_mul_eq_div, le_div_iff₀ ha]
      exact hk
    exact ⟨j, by unfold gridLength; omega, hmin.le,hnear⟩

variable {X : Type*} [Fintype X] [Nonempty X]

theorem clipping_height_floor (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    {w : ℝ} {c d : ℕ} (hcd : c < d) (hw : 0 ≤ w)
    (he : excess p w = (c : ℝ) / d) :
    1 / ((d : ℝ) * Fintype.card X) ≤ w := by
  have ht := (trimAt_feasible hp hs hw he).2
  have hsum : 1 - (c : ℝ) / d ≤ (Fintype.card X : ℝ) * w := by
    rw [← ht]
    simpa [trimmedAt, nsmul_eq_mul] using
      (sum_le_sum fun x (_ : x ∈ (univ : Finset X)) => min_le_right (p x) w)
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hcd
  have hD : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : (c : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hcd
  have hsmall : 1 / (d : ℝ) ≤ 1 - (c : ℝ) / d := by
    rw [← div_self hd.ne', ← sub_div]
    exact (div_le_div_iff_of_pos_right hd).2 (by linarith)
  apply (div_le_iff₀ (mul_pos hd hD)).mpr
  have h := (div_le_iff₀ hd).mp (hsmall.trans hsum)
  nlinarith only [h]

private theorem trim_gap_inv_card {ρ : ℝ} :
    (2 * ρ - ρ ^ 2) / (Fintype.card X : ℝ) ≤ 1 / (Fintype.card X : ℝ) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [sq_nonneg (1 - ρ)]

/-- The separated-radius decision on the exact finite list, on its
simultaneous good event. The high side also covers radius zero. -/
theorem separated_grid_decision (p qY qN : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) {ρY τ : ℝ} {c d m r : ℕ}
    (hD : Fintype.card X = 2 ^ m) (hc : 0 < c) (hcd : c < d) (hr : d ≤ 2 ^ r)
    (hτ : 0 < τ) (hcap : 1 / (Fintype.card X : ℝ) ≤ τ / 2)
    (hY : IsSmoothMinimum p ρY qY) (hN : IsSmoothMinimum p ((c : ℝ) / d) qN)
    (hy : ρY ≤ 1) (score : ℝ → ℝ)
    (sandwich : ∀ u, 0 < u →
      trimDual p ((c : ℝ) / d) u ≤ score u ∧ score u ≤ trimDual p ρY u) :
    ∃ L ≤ 2 * (m + r) + 1,
      (∃ h : ∃ j : ℕ, (2/3 : ℝ)^j ≤ 1 / ((d : ℝ) * 2^m),
        L = gridLength (2/3) (1 / ((d : ℝ) * 2^m)) h) ∧
      (collisionMass qY ≤ τ / 2 → ∀ j < L, score ((2/3 : ℝ) ^ j) ≤ τ / 2) ∧
      (2 * τ ≤ collisionMass qN → ∃ j < L, τ < score ((2/3 : ℝ) ^ j)) := by
  let floor := (1 : ℝ) / ((d : ℝ) * 2 ^ m)
  have hex : ∃ j : ℕ, (2/3 : ℝ) ^ j ≤ floor := by
    obtain ⟨j,_,hj⟩ := grid_power_stop (m := m) (c := 2)
      (by norm_num : (0 : ℝ) ≤ 2/3) (by norm_num) (hc.trans hcd) hr
    exact ⟨j,hj⟩
  refine ⟨gridLength (2/3) floor hex, first_grid_bound (by norm_num) (by norm_num)
    (hc.trans hcd) hr hex, ⟨hex,rfl⟩, ?_, ?_⟩
  · intro hhigh j hj
    obtain ⟨v,hv,hv'⟩ := trim_below_smoothed hp hY.1 hs hY.2.1 hy hY.2.2.1
    exact ((sandwich _ (by positivity)).2.trans ((trimDual_le hs hv).trans hv')).trans hhigh
  · intro hlow
    have hd0 : 0 < (d : ℝ) := by exact_mod_cast hc.trans hcd
    have hρ : 0 < (c : ℝ) / d := div_pos (by exact_mod_cast hc) hd0
    have hρ' : (c : ℝ) / d < 1 := (div_lt_one hd0).2 (by exact_mod_cast hcd)
    obtain ⟨⟨w,⟨hw,hw',he⟩,_⟩, hopt⟩ := trimmed_optimizer hp hs hρ hρ'
    obtain ⟨hv,hmin⟩ := hopt w hw.le he
    have hf : floor ≤ w := by
      have h := clipping_height_floor p hp hs hcd hw.le he
      simpa [floor,hD] using h
    obtain ⟨j,hj,hnear,hnear'⟩ := grid_near_height
      (by norm_num : (0 : ℝ) < 2/3) (by norm_num : (2/3 : ℝ) ≤ 1) hw'.le hf hex
    have hg := (trim_and_smooth_gap hp hs hρ.le hρ'.le hv hmin hN).2
    have hG : (3 / 2 : ℝ) * τ ≤ collisionMass (trimmedAt p w) := by
      linarith only [hlow, hcap, hg, trim_gap_inv_card (X := X) (ρ := (c : ℝ) / d)]
    refine ⟨j,hj, empirical_low_accepts p hτ he hw.le hnear ?_ hG
      (sandwich _ (by positivity)).1⟩
    convert hnear' using 1 <;> norm_num

/-- Fixed-radius marked comparisons separate the two promised collision
masses on the exact stopping grid. The bound applies to the expectation
over the finite counting tape, so each score is the signed-count target. -/
theorem marked_grid_decision_exact {Z : Type*} [Fintype Z]
    (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (R : Z → ℝ) (estimate : X → Z → ℝ) (hR : ∀ z, 0 ≤ R z) (hRs : ∑ z, R z = 1)
    {τ : ℝ} {c d m r : ℕ} (hD : Fintype.card X = 2 ^ m)
    (hc : 0 < c) (hcd : c < d) (hr : d ≤ 2 ^ r)
    (hτ : 0 < τ) (hcap : 1 / (Fintype.card X : ℝ) ≤ τ / 2)
    (hq : IsSmoothMinimum p ((c : ℝ) / d) q)
    (hbad : ∀ x, badCoins R (p x) (9/8) (estimate x) ≤
      1 / (64 * (Fintype.card X : ℝ)^2)) :
    ∃ L ≤ 6 * (m + r) + 1,
      (∃ h : ∃ j : ℕ, (8/9 : ℝ)^j ≤ 1/((d:ℝ)*2^m), L=gridLength (8/9) _ h) ∧
      (collisionMass q ≤ τ / 2 → ∀ j < L,
        oracleDual p ((c : ℝ) / d) ((8/9 : ℝ)^j) (9/8) R estimate ≤ τ) ∧
      (2 * τ ≤ collisionMass q → ∃ j < L,
        τ < oracleDual p ((c : ℝ) / d) ((8/9 : ℝ)^j) (9/8) R estimate) := by
  let floor := (1 : ℝ) / ((d : ℝ) * 2 ^ m)
  let β := (1 : ℝ) / (64 * (Fintype.card X : ℝ)^2)
  let ρ := (c : ℝ) / d
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hc.trans hcd
  have hD0 : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hρ : 0 < ρ := div_pos (by exact_mod_cast hc) hd0
  have hρ' : ρ < 1 := (div_lt_one hd0).2 (by exact_mod_cast hcd)
  have hex : ∃ j : ℕ, (8/9 : ℝ) ^ j ≤ floor := by
    obtain ⟨j,_,hj⟩ := grid_power_stop (m := m) (c := 6)
      (by norm_num : (0 : ℝ) ≤ 8/9) (by norm_num) (hc.trans hcd) hr
    exact ⟨j,hj⟩
  have hh (x : X) : p x ≤ 1 := by
    rw [← hs]
    exact single_le_sum (fun y _ => hp y) (mem_univ x)
  have hβ : (Fintype.card X : ℝ) * β ≤ τ / 64 := by
    have h :
        (Fintype.card X : ℝ) * β = (1 / (Fintype.card X : ℝ)) / 64 := by
      dsimp [β]
      field_simp
      <;> ring
    rw [h]
    linarith only [hcap, hτ]
  obtain ⟨⟨w,⟨hw,hw',he⟩,_⟩, hopt⟩ := trimmed_optimizer hp hs hρ hρ'
  obtain ⟨hv,hmin⟩ := hopt w hw.le he
  obtain ⟨hupper,hlower⟩ := trim_and_smooth_gap hp hs hρ.le hρ'.le hv hmin hq
  have hm (j : ℕ) :=
    oracleDual_bounds p R estimate (ρ := ρ) (u := (8/9 : ℝ)^j) hR hRs hp hh
      (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      (by norm_num : (1 : ℝ) ≤ 9/8) (β := β) hbad
  refine ⟨gridLength (8/9) floor hex, first_grid_bound (by norm_num) (by norm_num)
    (hc.trans hcd) hr hex, ⟨hex,rfl⟩, ?_, ?_⟩
  · intro hhigh j hj
    have htrim := trimDual_le (u := (8/9 : ℝ)^j) hs hv
    have hb := (hm j).1
    linarith only [hupper,hhigh,htrim,hb,hβ,hτ]
  · intro hlow
    have hf : floor ≤ w := by
      have h := clipping_height_floor p hp hs hcd hw.le he
      simpa [floor,hD] using h
    obtain ⟨j,hj,hnear,hnear'⟩ := grid_near_height
      (by norm_num : (0 : ℝ) < 8/9) (by norm_num : (8/9 : ℝ) ≤ 1) hw'.le hf hex
    have hj' : (8/9 : ℝ)^j ≤ (9/8 : ℝ) * w := by
      convert hnear' using 1 <;> norm_num
    have hG : (3 / 2 : ℝ) * τ ≤ collisionMass (trimmedAt p w) := by
      linarith only [hlow, hcap, hlower, trim_gap_inv_card (X := X) (ρ := ρ)]
    have hscore := (hm j).2 w hw.le hnear hj' he
    have hconst :
        (7/8 : ℝ) ≤ 1 - (9/8 - 1)^2 - (9/8)^2 * ((9/8)^2 - 1)^2 := by norm_num
    have hnon : 0 ≤ collisionMass (trimmedAt p w) := by
      unfold collisionMass
      exact sum_nonneg fun x _ => sq_nonneg _
    have hcoef := mul_le_mul_of_nonneg_right hconst hnon
    refine ⟨j,hj,?_⟩
    linarith only [hscore,hG,hcoef,hβ,hτ]

theorem marked_grid_decision {Z : Type*} [Fintype Z]
    (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (R : Z → ℝ) (estimate : X → Z → ℝ) (hR : ∀ z, 0 ≤ R z) (hRs : ∑ z, R z = 1)
    {τ : ℝ} {c d m r : ℕ} (hD : Fintype.card X = 2 ^ m)
    (hc : 0 < c) (hcd : c < d) (hr : d ≤ 2 ^ r)
    (hτ : 0 < τ) (hcap : 1 / (Fintype.card X : ℝ) ≤ τ / 2)
    (hq : IsSmoothMinimum p ((c : ℝ) / d) q)
    (hbad : ∀ x, badCoins R (p x) (9/8) (estimate x) ≤
      1 / (64 * (Fintype.card X : ℝ)^2)) :
    ∃ L ≤ 6 * (m + r) + 1,
      (collisionMass q ≤ τ / 2 → ∀ j < L,
        oracleDual p ((c : ℝ) / d) ((8/9 : ℝ)^j) (9/8) R estimate ≤ τ) ∧
      (2 * τ ≤ collisionMass q → ∃ j < L,
        τ < oracleDual p ((c : ℝ) / d) ((8/9 : ℝ)^j) (9/8) R estimate) := by
  obtain ⟨L,hL,_,hi,lo⟩ := marked_grid_decision_exact p q hp hs R estimate hR hRs hD hc hcd hr
    hτ hcap hq hbad
  exact ⟨L,hL,hi,lo⟩

end
end SmoothEntropyRelease
