import SmoothEntropyRelease.OracleGap

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

def sampledScore (z : ℝ) : ℝ := if z ≤ 1 then z else 2 - 1 / z

theorem sampledScore_bounds {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ sampledScore z ∧ sampledScore z ≤ 2 := by
  by_cases h : z ≤ 1
  · simpa [sampledScore, h] using And.intro hz (h.trans (by norm_num : (1 : ℝ) ≤ 2))
  · have hz' : 0 < z := by linarith
    have h₁ := (div_le_iff₀ hz').2 (show (1 : ℝ) ≤ 1 * z by linarith)
    have h₀ : 0 ≤ 1 / z := by positivity
    exact ⟨by simp only [sampledScore, if_neg h]; linarith,
      by simp only [sampledScore, if_neg h]; linarith⟩

private theorem sampledScore_hi {z : ℝ} (hz : 1 ≤ z) :
    sampledScore z = 2 - 1 / z := by
  rcases hz.eq_or_lt with rfl | h
  · norm_num [sampledScore]
  · simp [sampledScore, not_le.mpr h]

theorem sampled_coordinate {p u : ℝ} (hp : 0 ≤ p) (hu : 0 < u) :
    p * u * sampledScore (p / u) = p ^ 2 - pos (p - u) ^ 2 := by
  rcases le_total p u with h | h
  · rw [sampledScore, if_pos ((div_le_iff₀ hu).2 (by simpa using h)), pos, max_eq_right (by linarith)]
    field_simp
    ring
  · have hp' : 0 < p := hu.trans_le h
    rw [sampledScore_hi ((le_div_iff₀ hu).2 (by simpa using h)), pos, max_eq_left (by linarith)]
    field_simp
    ring

theorem trimDual_sampled {X : Type*} [Fintype X] (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (ρ : ℝ) {u : ℝ} (hu : 0 < u) :
    trimDual p ρ u = u * ((∑ x, p x * sampledScore (p x / u)) - 2 * ρ) := by
  simp only [trimDual, mul_sub, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro x _
    rw [← sampled_coordinate (hp x) hu]
    ring
  · ring

/-- Strict upper level sets have a single threshold, with the same
strict comparison at ties as in the empirical CDF. -/
private theorem sampled_upper_level {x u s : ℝ} (hx : 0 ≤ x) (hu : 0 < u)
    (hs : 0 ≤ s) (h₂ : s < 2) :
    s < sampledScore (x / u) ↔ x > (if s ≤ 1 then u * s else u / (2 - s)) := by
  have h₂' : 0 < 2 - s := by linarith
  rcases le_total x u with h | h
  · have hxu : x / u ≤ 1 := (div_le_iff₀ hu).2 (by simpa using h)
    rw [sampledScore, if_pos hxu]
    by_cases h₁ : s ≤ 1
    · rw [if_pos h₁, lt_div_iff₀ hu, mul_comm]
    · rw [if_neg h₁]
      have ht : u ≤ u / (2 - s) := (le_div_iff₀ h₂').2 (by nlinarith)
      exact iff_of_false (by linarith) (by linarith)
  · have hxu : 1 ≤ x / u := (le_div_iff₀ hu).2 (by simpa using h)
    have hx' : 0 < x := hu.trans_le h
    have hinv : 1 / (x / u) = u / x := by field_simp
    rw [sampledScore_hi hxu, hinv]
    by_cases h₁ : s ≤ 1
    · rw [if_pos h₁]
      rcases h₁.eq_or_lt with rfl | hs'
      · have he : 1 < 2 - u / x ↔ u / x < 1 := by constructor <;> intro he <;> linarith
        rw [he, div_lt_iff₀ hx', one_mul, mul_one]
      · have hd : u / x ≤ 1 := (div_le_iff₀ hx').2 (by simpa using h)
        exact iff_of_true (by linarith) (by nlinarith)
    · rw [if_neg h₁]
      have he : s < 2 - u / x ↔ u / x < 2 - s := by constructor <;> intro he <;> linarith
      rw [he, div_lt_iff₀ hx', div_lt_iff₀ h₂', mul_comm x]

private theorem score_log_gap {x y u : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hu : 0 < u) :
    0 ≤ sampledScore (y / u) - sampledScore (x / u) ∧
      sampledScore (y / u) - sampledScore (x / u) ≤ Real.log (y / x) := by
  have hy : 0 < y := hx.trans_le hxy
  have logbound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      1 - a / b ≤ Real.log (b / a) := by
    have hl := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at hl
    rw [Real.log_div hb.ne' ha.ne']
    linarith
  have below {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ u) :
      0 ≤ sampledScore (b / u) - sampledScore (a / u) ∧
        sampledScore (b / u) - sampledScore (a / u) ≤ Real.log (b / a) := by
    have hb0 := ha.trans_le hab
    rw [sampledScore, if_pos ((div_le_iff₀ hu).2 (by simpa using hb)),
      sampledScore, if_pos ((div_le_iff₀ hu).2 (by simpa using hab.trans hb)), ← sub_div]
    refine ⟨div_nonneg (sub_nonneg.mpr hab) hu.le, ?_⟩
    have he : (b - a) / b = 1 - a / b := by field_simp
    calc
      _ ≤ (b - a) / b := div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hb0 hb
      _ ≤ _ := by rw [he]; exact logbound ha hb0
  have above {a b : ℝ} (ha : u ≤ a) (hab : a ≤ b) :
      0 ≤ sampledScore (b / u) - sampledScore (a / u) ∧
        sampledScore (b / u) - sampledScore (a / u) ≤ Real.log (b / a) := by
    have ha0 := hu.trans_le ha
    have hb0 := ha0.trans_le hab
    rw [sampledScore_hi ((le_div_iff₀ hu).2 (by simpa using ha.trans hab)),
      sampledScore_hi ((le_div_iff₀ hu).2 (by simpa using ha))]
    have he : 2 - 1 / (b / u) - (2 - 1 / (a / u)) =
        (u / a) * (1 - a / b) := by field_simp; ring
    rw [he]
    have h₁ : 0 ≤ 1 - a / b := sub_nonneg.mpr ((div_le_iff₀ hb0).2 (by simpa using hab))
    have h₂ : u / a ≤ 1 := (div_le_iff₀ ha0).2 (by simpa using ha)
    refine ⟨mul_nonneg (by positivity) h₁, ?_⟩
    calc
      _ ≤ 1 * (1 - a / b) := mul_le_mul_of_nonneg_right h₂ h₁
      _ ≤ _ := by simpa using logbound ha0 hb0
  by_cases hbu : y ≤ u
  · exact below hx hxy hbu
  by_cases hau : u ≤ x
  · exact above hau hxy
  have h₁ := below hx (le_of_not_ge hau) le_rfl
  have h₂ := above le_rfl (le_of_not_ge hbu)
  rw [Real.log_div hu.ne' hx.ne'] at h₁
  rw [Real.log_div hy.ne' hu.ne'] at h₂
  rw [Real.log_div hy.ne' hx.ne']
  exact ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩

theorem sampled_multiplicative_error {x y u δ : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hδ : 0 ≤ δ)
    (hxy : x ≤ (1 + δ) * y) (hyx : y ≤ (1 + δ) * x) :
    |sampledScore (y / u) - sampledScore (x / u)| ≤ δ := by
  have step {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ (1 + δ) * a) :
      |sampledScore (b / u) - sampledScore (a / u)| ≤ δ := by
    have hg := score_log_gap ha hab hu
    rw [abs_of_nonneg hg.1]
    exact hg.2.trans ((Real.log_le_sub_one_of_pos (div_pos (ha.trans_le hab) ha)).trans
      (by have h := (div_le_iff₀ ha).2 hb; linarith))
  rcases le_total x y with h | h
  · exact step hx h hyx
  · rw [abs_sub_comm]
    exact step hy h hxy

/-- Finite layer-cake estimate, including atomic laws. Remove the
highest remaining level and account for its excess as a single tail. -/
private theorem signed_layer_bound {I : Type*} [Fintype I] (w : I → ℝ)
    (hw : ∑ i, w i = 0) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ (n : ℕ) (levels : Finset ℝ), levels.card ≤ n →
      ∀ (g : I → ℝ) (M : ℝ), (∀ i, g i ∈ levels) →
        (∀ v ∈ levels, 0 ≤ v ∧ v ≤ M) → 0 ≤ M →
        (∀ z, |∑ i, w i * (if z < g i then 1 else 0)| ≤ ε) →
        |∑ i, w i * g i| ≤ ε * M := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro levels hsize g M hg hlevels hM htail
      by_cases hne : levels.Nonempty
      · let c := levels.max' hne
        have hc : c ∈ levels := max'_mem levels hne
        let rest := levels.erase c
        by_cases hr : rest.Nonempty
        · let b := rest.max' hr
          have hb : b ∈ rest := max'_mem rest hr
          have hbc : b ≤ c := le_max' levels b (mem_erase.mp hb).2
          let g' := fun i => min (g i) b
          have hmem (i : I) : g' i ∈ rest := by
            by_cases he : g i = c
            · simpa [g', he, min_eq_right hbc] using hb
            · have hx := mem_erase.mpr ⟨he, hg i⟩
              have hle := le_max' rest (g i) hx
              simpa [g', min_eq_left hle] using hx
          have hrest : rest.card < n := by
            have he := card_erase_of_mem hc
            change (levels.erase c).card < n
            have hp := card_pos.mpr hne
            omega
          have ht' (z : ℝ) : |∑ i, w i * (if z < g' i then 1 else 0)| ≤ ε := by
            by_cases hz : z < b
            · simpa [g', lt_min_iff, hz] using htail z
            · simp [g', lt_min_iff, hz, hε]
          have hsmall := ih rest.card hrest rest le_rfl g' b hmem
            (fun v hv => ⟨(hlevels v (mem_erase.mp hv).2).1, le_max' rest v hv⟩)
            (hlevels b (mem_erase.mp hb).2).1 ht'
          have split (i : I) :
              g i = g' i + (c - b) * (if b < g i then 1 else 0) := by
            by_cases he : g i = c
            · rw [he, show g' i = b by simp [g', he, min_eq_right hbc]]
              rcases hbc.eq_or_lt with h | h
              · simp [h]
              · simp [h]
            · have hx := mem_erase.mpr ⟨he, hg i⟩
              have hh := le_max' rest (g i) hx
              simp [g', min_eq_left hh, not_lt.mpr hh]
          have he :
              (∑ i, w i * g i) = (∑ i, w i * g' i) + (c - b) *
                (∑ i, w i * (if b < g i then 1 else 0)) := by
            rw [mul_sum, ← sum_add_distrib]
            apply sum_congr rfl
            intro i _
            rw [split i]
            ring
          rw [he]
          apply (abs_add_le _ _).trans
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hbc)]
          have hsum := add_le_add hsmall (mul_le_mul_of_nonneg_left (htail b) (sub_nonneg.mpr hbc))
          have hsum' : ε * b + (c - b) * ε = ε * c := by ring
          rw [hsum'] at hsum
          exact hsum.trans (mul_le_mul_of_nonneg_left (hlevels c hc).2 hε)
        · have all (i : I) : g i = c := by
            by_contra hn
            exact hr ⟨g i, mem_erase.mpr ⟨hn, hg i⟩⟩
          simp [all, ← sum_mul, hw, mul_nonneg hε hM]
      · have hz : (∑ i, w i * g i) = 0 := by
          apply sum_eq_zero
          intro i _
          exact (hne ⟨g i, hg i⟩).elim
        simp [hz, mul_nonneg hε hM]

theorem sampledScore_cdf_bound {I : Type*} [Fintype I] (v w : I → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hw : ∑ i, w i = 0)
    {ε u : ℝ} (hε : 0 ≤ ε) (hu : 0 < u)
    (cdf : ∀ z, |∑ i, w i * (if v i ≤ z then 1 else 0)| ≤ ε) :
    |∑ i, w i * sampledScore (v i / u)| ≤ 2 * ε := by
  let g := fun i => sampledScore (v i / u)
  let levels := (univ : Finset I).image g
  rw [mul_comm]
  apply signed_layer_bound w hw hε levels.card levels le_rfl g 2
  · intro i
    exact mem_image_of_mem _ (mem_univ i)
  · intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact sampledScore_bounds (div_nonneg (hv i) hu.le)
  · norm_num
  · intro z
    by_cases h0 : z < 0
    · have hall (i : I) : z < g i := h0.trans_le (sampledScore_bounds (div_nonneg (hv i) hu.le)).1
      simpa [hall, hw] using hε
    by_cases h2 : z < 2
    · let t := if z ≤ 1 then u * z else u / (2 - z)
      have top (i : I) : z < g i ↔ t < v i :=
        sampled_upper_level (hv i) hu (le_of_not_gt h0) h2
      have he : (∑ i, w i * (if z < g i then 1 else 0)) =
          -(∑ i, w i * (if v i ≤ t then 1 else 0)) := by
        have h := calc
          (∑ i, w i * (if z < g i then 1 else 0)) +
              (∑ i, w i * (if v i ≤ t then 1 else 0)) =
            ∑ i, w i := by
              rw [← sum_add_distrib]
              apply sum_congr rfl
              intro i _
              rw [top]
              by_cases hi : v i ≤ t
              · simp [hi, not_lt.mpr hi]
              · simp [hi, lt_of_not_ge hi]
          _ = 0 := hw
        linarith
      rw [he, abs_neg]
      exact cdf t
    · have hn (i : I) : ¬ z < g i :=
        not_lt.mpr ((sampledScore_bounds (div_nonneg (hv i) hu.le)).2.trans (le_of_not_gt h2))
      simp [hn, hε]

def empiricalDual {k : ℕ} (estimate : Fin k → ℝ) (ρ u : ℝ) : ℝ :=
  u * (((∑ i, sampledScore (estimate i / u)) / k) - 2 * ρ)

theorem empirical_radius_sandwich {X : Type*} [Fintype X] {k : ℕ} (hk : 0 < k)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (observed estimate : Fin k → ℝ) (ho : ∀ i, 0 < observed i) (he : ∀ i, 0 < estimate i)
    {ρY ρN : ℝ} (hρ : ρY ≤ ρN)
    (cdf : ∀ z, |(∑ i : Fin k, if observed i ≤ z then (1 : ℝ) else 0) / k -
      ∑ x, p x * (if p x ≤ z then 1 else 0)| ≤ (ρN - ρY) / 4)
    (upper : ∀ i, estimate i ≤ (1 + (ρN - ρY) / 4) * observed i)
    (lower : ∀ i, observed i ≤ (1 + (ρN - ρY) / 4) * estimate i)
    {u : ℝ} (hu : 0 < u) :
    |empiricalDual estimate ((ρY + ρN) / 2) u - trimDual p ((ρY + ρN) / 2) u| ≤
        3 * (ρN - ρY) * u / 4 ∧
      trimDual p ρN u ≤ empiricalDual estimate ((ρY + ρN) / 2) u ∧
      empiricalDual estimate ((ρY + ρN) / 2) u ≤ trimDual p ρY u := by
  let δ := ρN - ρY
  have hδ : 0 ≤ δ := sub_nonneg.mpr hρ
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  let v : Fin k ⊕ X → ℝ := Sum.elim observed p
  let w : Fin k ⊕ X → ℝ := Sum.elim (fun _ => 1 / (k : ℝ)) (fun x => -p x)
  have hv (a : Fin k ⊕ X) : 0 ≤ v a := by
    cases a with
    | inl i => exact (ho i).le
    | inr x => exact hp x
  have hw : ∑ a, w a = 0 := by
    simp [Fintype.sum_sum_type, w, hk0.ne', hs]
  have shift (f : ℝ → ℝ) :
      (∑ a, w a * f (v a)) =
        (∑ i, f (observed i)) / k - ∑ x, p x * f (p x) := by
    simp only [Fintype.sum_sum_type, v, w, Sum.elim_inl, Sum.elim_inr, neg_mul, sum_neg_distrib]
    rw [← mul_sum]
    ring
  have hcdf (z : ℝ) : |∑ a, w a * (if v a ≤ z then 1 else 0)| ≤ δ / 4 := by
    simpa only [shift (fun x => if x ≤ z then 1 else 0)] using cdf z
  have hlayer := sampledScore_cdf_bound v w hv hw (div_nonneg hδ (by norm_num)) hu hcdf
  rw [shift (fun x => sampledScore (x / u))] at hlayer
  have hest :
      |(∑ i, sampledScore (estimate i / u)) / k -
        (∑ i, sampledScore (observed i / u)) / k| ≤ δ / 4 := by
    rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hk0]
    apply (div_le_iff₀ hk0).2
    calc
      _ ≤ ∑ i : Fin k, |sampledScore (estimate i / u) - sampledScore (observed i / u)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin k, δ / 4 :=
        sum_le_sum fun i _ => sampled_multiplicative_error (ho i) (he i) hu
          (div_nonneg hδ (by norm_num)) (lower i) (upper i)
      _ = _ := by simp [mul_comm]
  have herr :
      |(∑ i, sampledScore (estimate i / u)) / k -
        (∑ x, p x * sampledScore (p x / u))| ≤ 3 * δ / 4 := by
    calc
      _ ≤ |(∑ i, sampledScore (estimate i / u)) / k -
          (∑ i, sampledScore (observed i / u)) / k| +
          |(∑ i, sampledScore (observed i / u)) / k -
          (∑ x, p x * sampledScore (p x / u))| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  have hscore (ρ : ℝ) := trimDual_sampled p hp ρ hu
  have heq :
      empiricalDual estimate ((ρY + ρN) / 2) u - trimDual p ((ρY + ρN) / 2) u =
        u * ((∑ i, sampledScore (estimate i / u)) / k -
          (∑ x, p x * sampledScore (p x / u))) := by
    rw [hscore, empiricalDual]
    ring
  have ht := mul_le_mul_of_nonneg_left herr hu.le
  have hmid : |empiricalDual estimate ((ρY + ρN) / 2) u -
      trimDual p ((ρY + ρN) / 2) u| ≤ 3 * δ * u / 4 := by
    rw [heq, abs_mul, abs_of_pos hu]
    linarith only [ht]
  have hendpoints :
      trimDual p ρN u = trimDual p ((ρY + ρN) / 2) u - δ * u ∧
      trimDual p ρY u = trimDual p ((ρY + ρN) / 2) u + δ * u := by
    simp only [trimDual, δ]
    constructor <;> ring
  have hprod : 0 ≤ δ * u := mul_nonneg hδ hu.le
  have hside := abs_le.mp hmid
  refine ⟨hmid, ?_, ?_⟩
  · rw [hendpoints.1]
    linarith only [hside.1, hprod]
  · rw [hendpoints.2]
    linarith only [hside.2, hprod]

theorem empirical_low_accepts {X : Type*} [Fintype X] (p : X → ℝ)
    {ρ w u τ score : ℝ} (hτ : 0 < τ) (hE : excess p w = ρ)
    (hw : 0 ≤ w) (hwu : w ≤ u) (hu : u ≤ (3 / 2 : ℝ) * w)
    (hG : (3 / 2 : ℝ) * τ ≤ collisionMass (trimmedAt p w))
    (sandwich : trimDual p ρ u ≤ score) :
    τ < score := by
  have gap := trimDual_gap p hE hw hwu (show (1 : ℝ) ≤ 3 / 2 by norm_num) hu
  norm_num at gap
  linarith

theorem sampled_height_witness {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (h : ∃ j : ℕ, (2 / 3 : ℝ) ^ j ≤ w) :
    ∃ j : ℕ, j ≤ Nat.find h ∧ w ≤ (2 / 3 : ℝ) ^ j ∧
      (2 / 3 : ℝ) ^ j ≤ (3 / 2 : ℝ) * w := by
  let k := Nat.find h
  have hk : (2 / 3 : ℝ) ^ k ≤ w := Nat.find_spec h
  by_cases hz : k = 0
  · rw [hz, pow_zero] at hk
    exact ⟨0, Nat.zero_le _, by simpa, by simp; linarith⟩
  let j := k - 1
  have hj : j + 1 = k := by dsimp [j]; omega
  have hlt : w < (2 / 3 : ℝ) ^ j := by
    by_contra! hn
    have hmin : k ≤ j := Nat.find_min' h hn
    omega
  refine ⟨j, by omega, hlt.le, ?_⟩
  rw [← hj, pow_succ] at hk
  linarith

end
end SmoothEntropyRelease
