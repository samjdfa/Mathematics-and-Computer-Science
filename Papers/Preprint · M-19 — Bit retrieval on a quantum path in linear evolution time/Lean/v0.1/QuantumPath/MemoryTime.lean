import Mathlib

namespace QuantumPath

open Set

/-- Binary entropy in bits, with the endpoint terms interpreted as zero
by Lean's real logarithm. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2

theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by simp [binaryEntropy]

theorem binaryEntropy_half : binaryEntropy (1 / 2) = 1 := by
  have nonzero : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have half : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [binaryEntropy, half, Real.log_div (by norm_num : (1 : ℝ) ≠ 0)
    (by norm_num : (2 : ℝ) ≠ 0), Real.log_one]
  field_simp [nonzero] <;> ring

theorem continuous_binaryEntropy : Continuous binaryEntropy := by
  have f : Continuous (fun x : ℝ => x * Real.log x) := by
    first | exact Real.continuous_mul_log | exact?
  exact (f.add (f.comp (continuous_const.sub continuous_id))).neg.div_const _

theorem binaryEntropy_derivative {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1) :
    HasDerivAt binaryEntropy ((Real.log (1 - p) - Real.log p) / Real.log 2) p := by
  have notZero := ne_of_gt h₀
  have notOne : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr h₁)
  have z : HasDerivAt (fun x : ℝ => 1 - x) (-1 : ℝ) p := by
    simpa using (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)
  have logComp : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - p)⁻¹ * (-1)) p := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log notOne).comp p z
  have h := (((hasDerivAt_id p).mul (Real.hasDerivAt_log notZero)).add
    (z.mul logComp)).neg.div_const (Real.log 2)
  convert h using 1 <;> field_simp [notZero, notOne] <;> ring

theorem binaryEntropy_strictMono :
    StrictMonoOn binaryEntropy (Icc 0 (1 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_binaryEntropy.continuousOn
  intro p hp
  rw [interior_Icc] at hp
  have h₁ : p < 1 := by linarith [hp.2]
  rw [(binaryEntropy_derivative hp.1 h₁).deriv]
  exact div_pos (sub_pos.mpr (Real.log_lt_log hp.1 (by linarith [hp.2])))
    (Real.log_pos (by norm_num))

theorem exists_entropy_inverse (y : ℝ) (hy : y ∈ Icc 0 1) :
    ∃ p ∈ Icc (0 : ℝ) (1 / 2), binaryEntropy p = y := by
  have ivt : Icc (binaryEntropy 0) (binaryEntropy (1 / 2)) ⊆
      binaryEntropy '' Icc 0 (1 / 2) := by
    first
    | exact intermediate_value_Icc (by norm_num) continuous_binaryEntropy.continuousOn
    | exact?
  exact ivt (by simpa only [binaryEntropy_zero, binaryEntropy_half] using hy)

noncomputable def beta (s m : ℝ) (hs : 0 ≤ s) (hm : 0 < m) : ℝ :=
  Classical.choose (exists_entropy_inverse (max 0 (1 - s / m))
    ⟨le_max_left _ _, max_le (by norm_num) (by linarith [div_nonneg hs hm.le])⟩)

theorem beta_spec {s m : ℝ} (hs : 0 ≤ s) (hm : 0 < m) :
    beta s m hs hm ∈ Icc 0 (1 / 2) ∧
      binaryEntropy (beta s m hs hm) = max 0 (1 - s / m) :=
  Classical.choose_spec _

theorem beta_zero_of_ge {s m : ℝ} (hs : 0 ≤ s) (hm : 0 < m) (h : m ≤ s) :
    beta s m hs hm = 0 := by
  obtain ⟨hb, eq⟩ := beta_spec hs hm
  have nonpos : 1 - s / m ≤ 0 := by
    have yes := (le_div_iff₀ hm).2 (by simpa using h : 1 * m ≤ s)
    linarith
  rw [max_eq_left nonpos, ← binaryEntropy_zero] at eq
  exact binaryEntropy_strictMono.injOn hb (by constructor <;> norm_num) eq

/-- Invert the paper's memory–exposure inequality at one protected-prefix
threshold. The premise is exactly its conclusion with η = aT/r. -/
theorem threshold_tradeoff {a r m s δ T : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hm : 0 < m) (hs : 0 ≤ s)
    (hδ : 0 ≤ δ) (time : 0 ≤ T)
    (decode : δ + (a * T / r) / 2 < 1 / 2 →
      m * (1 - binaryEntropy (δ + (a * T / r) / 2)) ≤ s) :
    (2 * r / a) * max 0 (beta s m hs hm - δ) ≤ T := by
  let b := beta s m hs hm
  obtain ⟨hb, entropy⟩ := beta_spec hs hm
  by_cases trivial : b ≤ δ
  · simpa only [max_eq_left (sub_nonpos.mpr trivial), mul_zero] using time
  · have bpos : 0 < b := hδ.trans_lt (lt_of_not_ge trivial)
    have small : s < m := by
      by_contra! contrary
      have z := beta_zero_of_ge hs hm contrary
      exact (ne_of_gt bpos) z
    have one : 0 ≤ 1 - s / m := by
      have := (div_lt_iff₀ hm).2 (by simpa using small : s < 1 * m)
      linarith
    rw [max_eq_right one] at entropy
    by_contra! tooFast
    rw [max_eq_right (sub_nonneg.mpr (le_of_lt (lt_of_not_ge trivial)))] at tooFast
    have cross := (lt_div_iff₀ ha).1 (show T < (2 * r * (b - δ)) / a by
      simpa only [div_mul_eq_mul_div] using tooFast)
    have epslt : δ + (a * T / r) / 2 < b := by
      have h : a * T / r < 2 * (b - δ) := by
        apply (div_lt_iff₀ hr).2
        simpa only [mul_comm, mul_left_comm, mul_assoc] using cross
      linarith
    have nonneg : 0 ≤ δ + (a * T / r) / 2 := by positivity
    have epsDomain : δ + (a * T / r) / 2 ∈ Icc 0 (1 / 2) :=
      ⟨nonneg, (epslt.trans_le hb.2).le⟩
    have strict := binaryEntropy_strictMono epsDomain hb epslt
    have contradiction := decode (epslt.trans_le hb.2)
    have rank := mul_lt_mul_of_pos_left (sub_lt_sub_left strict 1) hm
    rw [entropy] at rank
    have identity : m * (1 - (1 - s / m)) = s := by field_simp [ne_of_gt hm] <;> ring
    rw [identity] at rank
    linarith

end QuantumPath
