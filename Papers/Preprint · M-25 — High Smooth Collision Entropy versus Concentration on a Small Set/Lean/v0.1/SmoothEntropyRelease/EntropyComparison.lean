import SmoothEntropyRelease.RobustProduct

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

variable {X : Type*} [Fintype X]

def information (p : X → ℝ) (x : X) : ℝ := -Real.log (p x) / Real.log 2

def shannonEntropy (p : X → ℝ) : ℝ := ∑ x, p x * information p x

def renyiEntropy (α : ℝ) (p : X → ℝ) : ℝ :=
  -(Real.log (∑ x, (p x) ^ α) / Real.log 2) / (α - 1)

/-- Retaining the contribution from a distinguished label gives the
order-dependent entropy bound used in the majority reduction. -/
theorem renyi_atom_upper {p : X → ℝ} {α : ℝ} (hα : 1 < α)
    (hp : ∀ x, 0 ≤ p x) (x : X) (hx : 0 < p x) :
    renyiEntropy α p ≤ (α / (α - 1)) * information p x := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα' : 0 < α - 1 := by linarith
  have hs : p x ^ α ≤ ∑ j, (p j) ^ α :=
    single_le_sum (fun j _ => Real.rpow_nonneg (hp j) _) (mem_univ x)
  have he := Real.log_le_log (Real.rpow_pos_of_pos hx _) hs
  rw [Real.log_rpow hx] at he
  have hc : -(Real.log (∑ j, (p j) ^ α) / Real.log 2) ≤
      -(Real.log (p x) * α / Real.log 2) :=
    neg_le_neg (div_le_div_of_nonneg_right he hlog.le)
  have hh := div_le_div_of_nonneg_right hc hα'.le
  unfold renyiEntropy information
  apply hh.trans_eq
  field_simp [hlog.ne', hα'.ne'] <;> ring

theorem information_bound_from_floor {p : X → ℝ} {B : ℝ}
    (hfloor : ∀ x, (2 : ℝ) ^ (-B) ≤ p x) (hcap : ∀ x, p x ≤ 1) :
    ∀ x, 0 ≤ information p x ∧ information p x ≤ B := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro x
  have hp : 0 < p x := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-B)).trans_le (hfloor x)
  refine ⟨div_nonneg (neg_nonneg.mpr (Real.log_nonpos hp.le (hcap x))) hlog.le, ?_⟩
  apply (div_le_iff₀ hlog).2
  have he := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-B)) (hfloor x)
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at he
  linarith only [he]

def centeredInformationMoment (p : X → ℝ) (v : ℝ) : ℝ :=
  ∑ x, p x * Real.exp (-v * Real.log 2 * (information p x - shannonEntropy p))

/-- Exact moment identity for both sides of order one. -/
theorem centeredMoment_factorization {p : X → ℝ} (hp : ∀ x, 0 < p x) (v : ℝ) :
    centeredInformationMoment p v =
      Real.exp (v * Real.log 2 * shannonEntropy p) * ∑ x, (p x) ^ (1 + v) := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold centeredInformationMoment
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  have hinfo : -v * Real.log 2 * (information p x - shannonEntropy p) =
      v * Real.log 2 * shannonEntropy p + Real.log (p x) * v := by
    unfold information
    field_simp [hlog] <;> ring
  rw [hinfo, Real.exp_add, Real.rpow_add (hp x), Real.rpow_one, Real.rpow_def_of_pos (hp x)]
  ring

theorem centeredMoment_ge_one {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (v : ℝ) : 1 ≤ centeredInformationMoment p v := by
  let mean := shannonEntropy p
  have hzero : (∑ x, p x * (information p x - mean)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul]
    rfl
  calc
    _ = ∑ x, p x * (1 + (-v * Real.log 2) * (information p x - mean)) := by
      simp_rw [mul_add, mul_one, mul_comm (-v * Real.log 2), ← mul_assoc, sum_add_distrib,
        ← sum_mul, hzero, zero_mul, add_zero, hs]
    _ ≤ _ := sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp _) (hp x)

theorem renyi_minus_shannon_eq {p : X → ℝ} (hp : ∀ x, 0 < p x) {v : ℝ} (hv : v ≠ 0) :
    renyiEntropy (1 + v) p - shannonEntropy p =
      -Real.log (centeredInformationMoment p v) / (v * Real.log 2) := by
  classical
  by_cases hempty : IsEmpty X
  · letI : IsEmpty X := hempty
    simp [renyiEntropy, centeredInformationMoment, shannonEntropy]
  · haveI : Nonempty X := not_isEmpty_iff.mp hempty
    have hs : 0 < ∑ x, (p x) ^ (1 + v) := by
      obtain ⟨x⟩ := ‹Nonempty X›
      exact sum_pos' (fun j _ => (Real.rpow_pos_of_pos (hp j) _).le)
        ⟨x, mem_univ _, Real.rpow_pos_of_pos (hp x) _⟩
    rw [centeredMoment_factorization hp, Real.log_mul (Real.exp_pos _).ne' hs.ne', Real.log_exp]
    unfold renyiEntropy
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [show 1 + v - 1 = v by ring]
    field_simp [hlog, hv] <;> ring

/-- The entropy comparison follows from the Hoeffding bound on the
centered moment. The lower bound one is proved from centering. -/
theorem renyi_near_shannon {p : X → ℝ} (hp : ∀ x, 0 < p x) (hs : ∑ x, p x = 1)
    {v B : ℝ} (hv : v ≠ 0)
    (hoeffding : centeredInformationMoment p v ≤ Real.exp ((v * Real.log 2) ^ 2 * B ^ 2 / 8)) :
    |renyiEntropy (1 + v) p - shannonEntropy p| ≤
      Real.log 2 / 8 * |v| * B ^ 2 := by
  have h₁ := centeredMoment_ge_one (fun i => (hp i).le) hs v
  have hpos : 0 < centeredInformationMoment p v := zero_lt_one.trans_le h₁
  have hlog₀ := Real.log_nonneg h₁
  have hlog := Real.log_le_log hpos hoeffding
  rw [Real.log_exp] at hlog
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hvpos : 0 < |v| := abs_pos.mpr hv
  rw [renyi_minus_shannon_eq hp hv, abs_div, abs_neg, abs_of_nonneg hlog₀,
    abs_mul, abs_of_pos hln]
  apply (div_le_iff₀ (mul_pos hvpos hln)).2
  rw [show (Real.log 2 / 8 * |v| * B ^ 2) * (|v| * Real.log 2) =
    (v * Real.log 2) ^ 2 * B ^ 2 / 8 by
      rw [show |v| * |v| = v ^ 2 by rw [← pow_two, sq_abs]]
      ring]
  exact hlog

/-- The exact constants in the near-one reduction, given the two
logarithmic padding estimates. -/
theorem near_one_margin {raw smooth orderError continuity : ℝ}
    (hentropy : |smooth - raw| ≤ continuity + orderError)
    (hcontinuity : continuity < 1 / 16)
    (horder : orderError ≤ 32 * Real.log 2 / 25) :
    |smooth - raw| < 31 / 32 := by
  have hlog : Real.log 2 < 7 / 10 := by
    have h : (2 : ℝ) < Real.exp (7 / 10 : ℝ) := by
      have hb := Real.sum_le_exp_of_nonneg (show 0 ≤ (7 / 10 : ℝ) by norm_num) 4
      have hsum : (2 : ℝ) <
          ∑ k ∈ range 4, (7 / 10 : ℝ) ^ k / (k.factorial : ℝ) := by
        norm_num [sum_range_succ, Nat.factorial]
      exact hsum.trans_le hb
    have he := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h
    simpa using he
  linarith

end
end SmoothEntropyRelease
