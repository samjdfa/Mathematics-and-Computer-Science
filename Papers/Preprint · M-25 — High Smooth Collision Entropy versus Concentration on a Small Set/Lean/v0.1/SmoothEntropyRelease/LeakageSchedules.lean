import SmoothEntropyRelease.ProductHashGap

namespace SmoothEntropyRelease

open Filter
open scoped BigOperators

noncomputable section

def couplingDelta (N b : ℕ) : ℝ :=
  1 - (1 - ((N : ℝ) ^ 2)⁻¹) ^ b

/-- A finite criterion for the high and low hash gaps. Its three
inequalities are the public numerical conditions in the manuscript. -/
def LeakageBudget (N t b : ℕ) (η : ℝ) : Prop :=
  8 ≤ (2 * (1 - η)) ^ b ∧ couplingDelta N b ≤ 1 / 2 ∧
    binaryEntropy (couplingDelta N b) + couplingDelta N b * (b * t : ℕ) ≤ (1 : ℝ) / 2 ^ b

private theorem log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.log_lt_sub_one_of_pos (show 0 < (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) ≠ 1 by norm_num)
  rw [one_div, Real.log_inv] at h
  linarith

private theorem logb_le_bits {x : ℝ} {u : ℕ} (hx : 0 < x) (hu : x ≤ (2 : ℝ) ^ u) :
    Real.logb 2 x ≤ u := by
  unfold Real.logb
  apply (div_le_iff₀ (Real.log_pos (by norm_num))).2
  simpa [Real.log_pow] using Real.log_le_log hx hu

/-- The elementary finite estimate used for all three choices of b. -/
theorem leakage_continuity_budget {N b t u : ℕ}
    (hN : 0 < N) (hb : 0 < b) (ht : t ≤ 3 * N)
    (hbits : (N : ℝ) ≤ (2 : ℝ) ^ u)
    (hsize : (b : ℝ) / (N : ℝ) ^ 2 ≤ 1 / 2) :
    0 ≤ couplingDelta N b ∧ couplingDelta N b ≤ 1 / 2 ∧
      binaryEntropy (couplingDelta N b) + couplingDelta N b * (b * t : ℕ) ≤
        (b : ℝ) * (2 * (u : ℝ) + 2) / (N : ℝ) ^ 2 + 3 * (b : ℝ) ^ 2 / (N : ℝ) := by
  let δ := couplingDelta N b
  let e := (b : ℝ) / (N : ℝ) ^ 2
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hr0 : 0 ≤ ((N : ℝ) ^ 2)⁻¹ := by positivity
  have hr1 : ((N : ℝ) ^ 2)⁻¹ ≤ 1 := by
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hN1)
  have hδ : 0 ≤ δ := by
    dsimp [δ, couplingDelta]
    exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hr1) (sub_le_self _ hr0) _)
  have hde : δ ≤ e := by
    simpa [δ, e, couplingDelta, div_eq_mul_inv] using coupling_failure_le hr0 hr1 b
  have he0 : 0 < e := by dsimp [e]; positivity
  have he1 : e < 1 := hsize.trans_lt (by norm_num)
  have hlog : Real.logb 2 (1 / e) ≤ 2 * (u : ℝ) := by
    have he : 1 / e ≤ (N : ℝ) ^ 2 := by
      dsimp [e]
      rw [one_div_div]
      exact div_le_self (by positivity) (by exact_mod_cast hb)
    have hsq := pow_le_pow_left₀ hN0.le hbits 2
    rw [← pow_mul] at hsq
    have h := logb_le_bits (div_pos zero_lt_one he0) (he.trans hsq)
    push_cast at h
    simpa [mul_comm] using h
  have hinv : 1 / Real.log 2 ≤ 2 :=
    (div_le_iff₀ (Real.log_pos (by norm_num))).2 (by linarith [log_two_gt_half])
  have hentropy : binaryEntropy δ ≤ e * (2 * (u : ℝ) + 2) :=
    (binary_entropy_monotone_half hδ hde hsize).trans
      ((binary_entropy_small he0 he1).trans
        (mul_le_mul_of_nonneg_left (add_le_add hlog hinv) he0.le))
  have hbt : (b * t : ℕ) ≤ 3 * b * N := by
    have h := Nat.mul_le_mul_left b ht
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
  have hbt' : ((b * t : ℕ) : ℝ) ≤ 3 * (b : ℝ) * N := by exact_mod_cast hbt
  have hlinear : δ * (b * t : ℕ) ≤ 3 * (b : ℝ) ^ 2 / (N : ℝ) := by
    calc
      _ ≤ e * (3 * (b : ℝ) * N) := mul_le_mul hde hbt' (by positivity) he0.le
      _ = _ := by dsimp [e]; field_simp; ring
  refine ⟨hδ, hde.trans hsize, ?_⟩
  have hrewrite : e * (2 * (u : ℝ) + 2) = (b : ℝ) * (2 * (u : ℝ) + 2) / (N : ℝ) ^ 2 := by
    dsimp [e]
    ring
  rw [← hrewrite]
  exact add_le_add hentropy hlinear

/-- The advertised inverse-square leakage schedule uses b=4 for
every seed length at least 1024, without any asymptotic premise. -/
theorem inverse_square_leakage_budget {N t : ℕ} (hN : 1024 ≤ N) (ht : t ≤ 3 * N) :
    LeakageBudget N t 4 ((N : ℝ) ^ 2)⁻¹ := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN' : (1024 : ℝ) ≤ N := by exact_mod_cast hN
  have hρ : ((N : ℝ) ^ 2)⁻¹ ≤ 1 / 8 := by
    rw [← one_div]
    apply (div_le_iff₀ (by positivity : 0 < (N : ℝ) ^ 2)).2
    nlinarith [sq_nonneg ((N : ℝ) - 1024)]
  have hδ0 : 0 ≤ couplingDelta N 4 := by
    dsimp [couplingDelta]
    apply sub_nonneg.mpr
    have hr0 : 0 ≤ ((N : ℝ) ^ 2)⁻¹ := by positivity
    exact pow_le_one₀ (by linarith) (sub_le_self _ hr0) _
  have hδ : couplingDelta N 4 ≤ 4 / (N : ℝ) ^ 2 := by
    simpa [couplingDelta, div_eq_mul_inv] using
      coupling_failure_le (show 0 ≤ ((N : ℝ) ^ 2)⁻¹ by positivity) (show ((N : ℝ) ^ 2)⁻¹ ≤ 1 by linarith) 4
  have hz : 4 / (N : ℝ) ^ 2 ≤ (1 : ℝ) / 2 ^ (18 : ℕ) := by
    apply (div_le_iff₀ (by positivity : 0 < (N : ℝ) ^ 2)).2
    nlinarith [sq_nonneg ((N : ℝ) - 1024)]
  have hhalf : (1 : ℝ) / 2 ^ (18 : ℕ) ≤ 1 / 2 := by norm_num
  have hflag := binary_entropy_monotone_half hδ0 (hδ.trans hz) hhalf
  have hsmall := binary_entropy_small (show 0 < (1 : ℝ) / 2 ^ (18 : ℕ) by positivity)
    (show (1 : ℝ) / 2 ^ (18 : ℕ) < 1 by norm_num)
  have hlog : Real.logb 2 (1 / ((1 : ℝ) / 2 ^ (18 : ℕ))) = 18 := by
    rw [one_div_div, div_one]
    unfold Real.logb
    rw [Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
    norm_num
  rw [hlog] at hsmall
  have h₂ : 1 / Real.log 2 ≤ 2 :=
    (div_le_iff₀ (Real.log_pos (by norm_num))).2 (by linarith [log_two_gt_half])
  have hflag' : binaryEntropy (couplingDelta N 4) ≤ 20 * ((1 : ℝ) / 2 ^ (18 : ℕ)) := by
    apply hflag.trans (hsmall.trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hprod : couplingDelta N 4 * (4 * t : ℕ) ≤ 48 / (N : ℝ) := by
    have ht' : ((4 * t : ℕ) : ℝ) ≤ 12 * N := by exact_mod_cast (show 4 * t ≤ 12 * N by omega)
    calc
      _ ≤ (4 / (N : ℝ) ^ 2) * (12 * N) := mul_le_mul hδ ht' (by positivity) (by positivity)
      _ = _ := by field_simp; ring
  have hdecay : (48 : ℝ) / N ≤ 48 / 1024 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN'
  have hratio : (8 : ℝ) ≤ (2 * (1 - ((N : ℝ) ^ 2)⁻¹)) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 4)
      (show (7 / 4 : ℝ) ≤ 2 * (1 - ((N : ℝ) ^ 2)⁻¹) by linarith) 4
    exact (by norm_num : (8 : ℝ) ≤ (7 / 4) ^ 4).trans h
  exact ⟨hratio, (hδ.trans hz).trans hhalf, by linarith only [hflag', hprod, hdecay]⟩

private theorem bernoulli_natural {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      have h := mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1 + x)
      nlinarith only [h, mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sq_nonneg x)]

theorem fixed_leakage_ratio {η : ℝ} (hη : η < 1 / 2) :
    ∃ b : ℕ, 0 < b ∧ 8 ≤ (2 * (1 - η)) ^ b := by
  let x := 1 - 2 * η
  have hx : 0 < x := by dsimp [x]; linarith
  obtain ⟨b, hb⟩ := exists_nat_gt (7 / x)
  have hprod := (div_lt_iff₀ hx).1 hb
  have hb' : 0 < b := by
    have h : 0 < (b : ℝ) := (div_pos (by norm_num) hx).trans hb
    exact_mod_cast h
  refine ⟨b, hb', ?_⟩
  have hbase : 1 + x = 2 * (1 - η) := by dsimp [x]; ring
  rw [← hbase]
  exact (by linarith : (8 : ℝ) ≤ 1 + (b : ℝ) * x).trans (bernoulli_natural hx.le b)

private theorem log_one_add_lower {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ≤ Real.log (1 + x) := by
  have h₀ : 0 < 1 + x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h₀)
  rw [Real.log_inv] at h
  have he : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by field_simp; ring
  rw [he] at h
  linarith

/-- For the near-half schedule the exact rounded b already gives the
required ratio once the public integer u satisfies two explicit
inequalities. No limit of rounded real powers is needed. -/
theorem near_half_ratio {u : ℕ} {c θ : ℝ} (hu : 0 < u) (hc : 0 < c) (hθ : 0 < θ)
    (ratio : 3 * Real.log 2 * ((u : ℝ) + 2 * c) ≤
      2 * c * (θ * (u : ℝ) - 1)) :
    8 ≤ (1 + 2 * c / (u : ℝ)) ^ ⌊θ * (u : ℝ)⌋₊ := by
  let b := ⌊θ * (u : ℝ)⌋₊
  have hu' : 0 < (u : ℝ) := by exact_mod_cast hu
  let x := 2 * c / (u : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hlog := log_one_add_lower hx
  have hfrac : x / (1 + x) = 2 * c / ((u : ℝ) + 2 * c) := by dsimp [x]; field_simp; ring
  rw [hfrac] at hlog
  have hb : θ * (u : ℝ) - 1 ≤ (b : ℝ) := by
    have h := Nat.lt_floor_add_one (θ * (u : ℝ))
    dsimp [b]
    linarith
  have hl : 3 * Real.log 2 ≤ (θ * (u : ℝ) - 1) * (2 * c / ((u : ℝ) + 2 * c)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < (u : ℝ) + 2 * c)).2
    simpa [mul_comm] using ratio
  have hm := hl.trans ((mul_le_mul_of_nonneg_right hb (by positivity)).trans
    (mul_le_mul_of_nonneg_left hlog (by positivity)))
  apply (Real.log_le_log_iff (by norm_num : 0 < (8 : ℝ)) (pow_pos (by linarith : 0 < 1 + x) b)).1
  rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow, Real.log_pow]
  simpa [b, x] using hm


def ceilingSeedLog (N : ℕ) : ℕ := ⌈Real.logb 2 (N : ℝ)⌉₊

private theorem ceilingSeedLog_bounds {N : ℕ} (hN : 0 < N) :
    let u := ceilingSeedLog N
    (N : ℝ) ≤ (2 : ℝ) ^ u ∧ (2 : ℝ) ^ u ≤ 2 * (N : ℝ) ∧ u ≤ N := by
  intro u
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lognon : 0 ≤ Real.logb 2 (N : ℝ) := by
    unfold Real.logb
    exact div_nonneg (Real.log_nonneg hN1) hl.le
  have hlo : Real.logb 2 (N : ℝ) ≤ (u : ℝ) := Nat.le_ceil _
  have hhi : (u : ℝ) < Real.logb 2 (N : ℝ) + 1 := Nat.ceil_lt_add_one lognon
  have h₁ : (N : ℝ) ≤ (2 : ℝ) ^ u := by
    apply (Real.log_le_log_iff hN0 (by positivity)).1
    rw [Real.log_pow]
    exact (div_le_iff₀ hl).1 hlo
  have h₂ : (2 : ℝ) ^ u ≤ 2 * (N : ℝ) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).1
    rw [Real.log_pow, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hN0.ne']
    unfold Real.logb at hhi
    have h : (u : ℝ) - 1 ≤ Real.log (N : ℝ) / Real.log 2 := by linarith
    have h' := (le_div_iff₀ hl).1 h
    linarith
  have htwo (u : ℕ) : 2 * u ≤ (2 : ℕ) ^ u := by
    induction u with
    | zero => decide
    | succ n ih =>
        by_cases h : n = 0
        · subst n
          decide
        · rw [pow_succ]
          omega
  have he : (2 * u : ℕ) ≤ 2 * N := (htwo u).trans (by exact_mod_cast h₂)
  exact ⟨h₁, h₂, by omega⟩

theorem ceilingSeedLog_eventually (U : ℕ) :
    ∀ᶠ N : ℕ in atTop, U ≤ ceilingSeedLog N := by
  filter_upwards [eventually_ge_atTop (2 ^ U : ℕ)] with N hN
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) U)
    (show (2 : ℝ) ^ U ≤ N by exact_mod_cast hN)
  rw [Real.log_pow] at h
  have hb : (U : ℝ) ≤ Real.logb 2 (N : ℝ) := (le_div_iff₀ hl).2 h
  exact_mod_cast (hb.trans (Nat.le_ceil (Real.logb 2 (N : ℝ))))

private theorem geometric_dominates_square {A C : ℝ} (hA : 1 < A) (hC : 0 ≤ C) :
    ∀ᶠ u : ℕ in atTop, C * (u : ℝ) ^ 2 ≤ A ^ u := by
  let a := A - 1
  have ha : 0 < a := by dsimp [a]; linarith
  obtain ⟨U, hU⟩ := exists_nat_ge (C / (a / 6) ^ 3)
  filter_upwards [eventually_ge_atTop U, eventually_ge_atTop (6 : ℕ)] with u hu h6
  let q := u / 3
  have hq : 6 * q ≥ u := by dsimp [q]; omega
  have hq' : 3 * q ≤ u := by dsimp [q]; omega
  have hcast : (u : ℝ) ≤ 6 * (q : ℝ) := by exact_mod_cast hq
  have hb := bernoulli_natural ha.le q
  rw [show 1 + a = A by dsimp [a]; ring] at hb
  have hfirst : (a / 6) * (u : ℝ) ≤ A ^ q := by
    have h := mul_le_mul_of_nonneg_right hcast ha.le
    nlinarith only [h, hb]
  have hlow : C ≤ (a / 6) ^ 3 * (u : ℝ) := by
    have h : C / (a / 6) ^ 3 ≤ (u : ℝ) := hU.trans (by exact_mod_cast hu)
    have h' := (div_le_iff₀ (by positivity : 0 < (a / 6) ^ 3)).1 h
    simpa [mul_comm] using h'
  calc
    _ ≤ ((a / 6) ^ 3 * (u : ℝ)) * (u : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hlow (sq_nonneg _)
    _ = ((a / 6) * (u : ℝ)) ^ 3 := by ring
    _ ≤ (A ^ q) ^ 3 := pow_le_pow_left₀ (by positivity) hfirst 3
    _ ≤ A ^ u := by rw [← pow_mul, Nat.mul_comm]; exact pow_le_pow_right₀ hA.le hq'

private theorem leakage_polynomial_upper {N b t : ℕ} (hN : 2 ≤ N) (hb : 0 < b)
    (ht : t ≤ 3 * N) (hbu : b ≤ ceilingSeedLog N) :
    couplingDelta N b ≤ 1 / 2 ∧
      binaryEntropy (couplingDelta N b) + couplingDelta N b * (b * t : ℕ) ≤
        7 * (ceilingSeedLog N : ℝ) ^ 2 / (N : ℝ) := by
  let u := ceilingSeedLog N
  obtain ⟨hbits, _, huN⟩ := ceilingSeedLog_bounds (show 0 < N by omega)
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := by positivity
  have hb' : (b : ℝ) ≤ u := by exact_mod_cast hbu
  have hu' : (u : ℝ) ≤ N := by exact_mod_cast huN
  have hu₁ : 1 ≤ (u : ℝ) := by exact_mod_cast (show 1 ≤ u by omega)
  have he : (b : ℝ) / (N : ℝ) ^ 2 ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < (N : ℝ) ^ 2)).2
    nlinarith only [hb', hu', hN', mul_nonneg hN0.le (sub_nonneg.mpr hN')]
  obtain ⟨_, hδ, hbudget⟩ := leakage_continuity_budget (show 0 < N by omega) hb ht hbits he
  refine ⟨hδ, hbudget.trans ?_⟩
  have hmul : (b : ℝ) * (2 * (u : ℝ) + 2) ≤ 4 * (u : ℝ) ^ 2 := by
    have h := mul_le_mul hb' (show 2 * (u : ℝ) + 2 ≤ 4 * u by linarith) (by positivity) (by positivity)
    nlinarith only [h]
  have hsq := pow_le_pow_left₀ (show 0 ≤ (b : ℝ) by positivity) hb' 2
  calc
    _ ≤ (4 * (u : ℝ) ^ 2) / (N : ℝ) ^ 2 + 3 * (u : ℝ) ^ 2 / (N : ℝ) := by
      exact add_le_add (div_le_div_of_nonneg_right hmul (by positivity))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hN0.le)
    _ ≤ _ := by
      have hn : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      have h := div_le_div_of_nonneg_left (show 0 ≤ 4 * (u : ℝ) ^ 2 by positivity) hN0 hn
      linarith only [h]

theorem fixed_leakage_eventual_budget {η : ℝ} (hη : η < 1 / 2) :
    ∃ b : ℕ, 0 < b ∧ ∀ᶠ N : ℕ in atTop, ∀ t : ℕ, t ≤ 3 * N → LeakageBudget N t b η := by
  obtain ⟨b, hb, hratio⟩ := fixed_leakage_ratio hη
  let C : ℝ := 14 * 2 ^ b
  have h := geometric_dominates_square (A := (2 : ℝ)) (C := C) (by norm_num) (by positivity)
  obtain ⟨U, hU⟩ := eventually_atTop.1 h
  refine ⟨b, hb, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), ceilingSeedLog_eventually (max U b)] with N hN hbig
  intro t ht
  let u := ceilingSeedLog N
  obtain ⟨hδ, hpoly⟩ := leakage_polynomial_upper hN hb ht ((le_max_right U b).trans hbig)
  have hg : 14 * (2 : ℝ) ^ b * (u : ℝ) ^ 2 ≤ 2 ^ u := hU u ((le_max_left U b).trans hbig)
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hpower := (ceilingSeedLog_bounds (show 0 < N by omega)).2.1
  have hdecay : 7 * (u : ℝ) ^ 2 / N ≤ 1 / (2 : ℝ) ^ b := by
    apply (div_le_iff₀ hN0).2
    rw [one_div_mul_eq_div]
    apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ b)).2
    linarith only [hg.trans hpower]
  exact ⟨hratio, hδ, hpoly.trans hdecay⟩

/-- The rounded near-half schedule satisfies both budget inequalities
for all sufficiently large seed lengths. -/
theorem near_half_leakage_eventual_budget {c θ : ℝ}
    (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ < 1) (hgap : 3 * Real.log 2 < 2 * c * θ) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℕ, t ≤ 3 * N →
      let u := ceilingSeedLog N
      let b := ⌊θ * (u : ℝ)⌋₊
      let η := 1 / 2 - c / (u : ℝ)
      0 < b ∧ 0 ≤ η ∧ η < 1 / 2 ∧ LeakageBudget N t b η := by
  let A := (2 : ℝ) ^ (1 - θ)
  have hA : 1 < A := Real.one_lt_rpow (by norm_num) (by linarith)
  obtain ⟨U, hU⟩ := eventually_atTop.1 (geometric_dominates_square hA (by norm_num : (0 : ℝ) ≤ 14))
  let γ := 2 * c * θ - 3 * Real.log 2
  have hγ : 0 < γ := sub_pos.mpr hgap
  obtain ⟨T, hT⟩ := exists_nat_ge (max (1 / θ) (max (2 * c) ((6 * c * Real.log 2 + 2 * c) / γ)))
  filter_upwards [eventually_ge_atTop (2 : ℕ), ceilingSeedLog_eventually (max U (max T 1))] with N hN hu
  intro t ht u b η
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hbig : max (1 / θ) (max (2 * c) ((6 * c * Real.log 2 + 2 * c) / γ)) ≤ (u : ℝ) :=
    hT.trans (by exact_mod_cast (show T ≤ u by omega))
  have hθu : 1 ≤ θ * (u : ℝ) :=
    (by simpa [mul_comm] using (div_le_iff₀ hθ).1 ((le_max_left _ _).trans hbig))
  have hb : 0 < b := (Nat.le_floor_iff (by positivity)).2 (by exact_mod_cast hθu)
  have hcert : (b : ℝ) ≤ θ * (u : ℝ) := Nat.floor_le (by positivity)
  have hbu : b ≤ u := by
    exact_mod_cast (hcert.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hθ'.le) hu0.le]))
  have hη : 0 ≤ η := by
    dsimp [η]
    have hCu := (le_max_left (2 * c) _).trans ((le_max_right _ _).trans hbig)
    exact sub_nonneg.mpr ((div_le_iff₀ hu0).2 (by linarith))
  have hη' : η < 1 / 2 := by dsimp [η]; exact sub_lt_self _ (div_pos hc hu0)
  have hr := (le_max_right (2 * c) _).trans ((le_max_right _ _).trans hbig)
  have hr' := (div_le_iff₀ hγ).1 hr
  have hin : 3 * Real.log 2 * ((u : ℝ) + 2 * c) ≤ 2 * c * (θ * (u : ℝ) - 1) := by
    dsimp [γ] at hr'
    linarith only [hr']
  have hratio := near_half_ratio (show 0 < u by omega) hc hθ hin
  have he : 2 * (1 - η) = 1 + 2 * c / (u : ℝ) := by dsimp [η]; ring
  obtain ⟨hδ, hpoly⟩ := leakage_polynomial_upper hN hb ht hbu
  have hg : 14 * (u : ℝ) ^ 2 ≤ A ^ u := hU u (by omega)
  have hdecay : 7 * (u : ℝ) ^ 2 / (N : ℝ) ≤ 1 / (2 : ℝ) ^ b := by
    have hpow : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (θ * (u : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hcert
    have hg' := mul_le_mul_of_nonneg_right hg (show 0 ≤ (2 : ℝ) ^ (θ * (u : ℝ)) by positivity)
    have clear : A ^ u * (2 : ℝ) ^ (θ * (u : ℝ)) = (2 : ℝ) ^ u := by
      dsimp [A]
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num)]
      rw [show (1 - θ) * (u : ℝ) + θ * u = u by ring, Real.rpow_natCast]
    rw [clear] at hg'
    have hm := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 14 * (u : ℝ) ^ 2 by positivity)
    have hh := (hm.trans hg').trans (ceilingSeedLog_bounds (show 0 < N by omega)).2.1
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < N by omega))).2
    rw [one_div_mul_eq_div]
    apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ b)).2
    linarith only [hh]
  refine ⟨hb, hη, hη', ?_⟩
  unfold LeakageBudget
  rw [he]
  exact ⟨hratio, hδ, hpoly.trans hdecay⟩

end
end SmoothEntropyRelease
