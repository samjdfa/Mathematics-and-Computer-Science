import QuantumPath.Majorant

namespace QuantumPath

/-- Exact rationalization gives the interior square-root Laplacian bound,
including distance one. -/
theorem sqrt_laplacian (d : ℝ) (hd : 1 ≤ d) :
    Real.sqrt (d - 1) + Real.sqrt (d + 1) - 2 * Real.sqrt d ≤
      -(1 / (4 * (Real.sqrt (d + 1)) ^ 3)) := by
  let a := Real.sqrt (d - 1)
  let b := Real.sqrt d
  let c := Real.sqrt (d + 1)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 < b := Real.sqrt_pos.2 (by linarith)
  have hc : 0 < c := Real.sqrt_pos.2 (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hbc : b ≤ c := Real.sqrt_le_sqrt (by linarith)
  have ha₂ : a ^ 2 = d - 1 := Real.sq_sqrt (by linarith)
  have hb₂ : b ^ 2 = d := Real.sq_sqrt (by linarith)
  have hc₂ : c ^ 2 = d + 1 := Real.sq_sqrt (by linarith)
  have first : (b - a) * (a + b) = 1 := by nlinarith only [ha₂, hb₂]
  have second : (c - b) * (b + c) = 1 := by nlinarith only [hb₂, hc₂]
  let D := (a + b) * (b + c) * (a + c)
  have hD : 0 < D := by dsimp [D]; positivity
  have formula : (2 * b - a - c) * D = 2 := by
    calc
      _ = ((b - a) * (a + b) * (b + c) - (c - b) * (b + c) * (a + b)) *
          (a + c) := by dsimp [D]; ring
      _ = (c - a) * (a + c) := by rw [first, second]; ring
      _ = 2 := by nlinarith only [ha₂, hc₂]
  have upper : D ≤ 8 * c ^ 3 := by
    have hc' : 0 ≤ 2 * c := by positivity
    calc
      _ ≤ (2 * c) * (2 * c) * (2 * c) := by
        apply mul_le_mul
        · apply mul_le_mul <;> linarith
        · linarith
        · linarith
        · positivity
      _ = _ := by ring
  have gapPos : 0 ≤ 2 * b - a - c := by
    by_contra! negative
    have h := mul_neg_of_neg_of_pos negative hD
    rw [formula] at h
    norm_num at h
  have lower : 2 ≤ (2 * b - a - c) * (8 * c ^ 3) := by
    calc
      2 = (2 * b - a - c) * D := formula.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left upper gapPos
  have inv : 1 / (4 * c ^ 3) ≤ 2 * b - a - c := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [lower]
  change a + c - 2 * b ≤ -(1 / (4 * c ^ 3))
  linarith

theorem sqrt_laplacian_short (d : ℝ) (hl : 1 ≤ d) (hu : d ≤ 15) :
    Real.sqrt (d - 1) + Real.sqrt (d + 1) - 2 * Real.sqrt d ≤ -(1 / 256) := by
  have c : Real.sqrt (d + 1) ≤ 4 := by
    have h := Real.sqrt_le_sqrt (show d + 1 ≤ 16 by linarith)
    norm_num at h ⊢
    exact h
  have cup : 4 * (Real.sqrt (d + 1)) ^ 3 ≤ 256 := by
    calc
      _ ≤ 4 * (4 : ℝ) ^ 3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) c 3) (by norm_num)
      _ = _ := by norm_num
  have h : 1 / (256 : ℝ) ≤ 1 / (4 * (Real.sqrt (d + 1)) ^ 3) :=
    one_div_le_one_div_of_le (by positivity) cup
  linarith [sqrt_laplacian d hl]

theorem sqrt_endpoint_short (d : ℝ) (hl : 1 ≤ d) (hu : d ≤ 15) :
    Real.sqrt (d - 1) - Real.sqrt d ≤ -(1 / 256) := by
  let a := Real.sqrt (d - 1)
  let b := Real.sqrt d
  have h : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : b ≤ 4 := by
    have c := Real.sqrt_le_sqrt (show d ≤ 16 by linarith)
    norm_num at c
    exact c
  have a₂ : a ^ 2 = d - 1 := Real.sq_sqrt (by linarith)
  have b₂ : b ^ 2 = d := Real.sq_sqrt (by linarith)
  have gap : (b - a) * (b + a) = 1 := by nlinarith only [a₂, b₂]
  have larger := mul_le_mul_of_nonneg_left (show b + a ≤ 8 by linarith)
    (show 0 ≤ b - a by linarith)
  rw [gap] at larger
  change a - b ≤ _
  linarith

/-- The numerical conclusion of the short-wait branch from its actual
diagonal Taylor formula and the fourth-order remainder bound. -/
theorem short_wait_arithmetic (d expectation laplace remainder : ℝ)
    (hl : 1 ≤ d) (hu : d ≤ 15) (laplaceBound : laplace ≤ -1 / 256)
    (remainderBound : remainder ≤ 3 * (1 / 64 : ℝ) ^ 4)
    (taylor : expectation = Real.sqrt d + (1 / 64 : ℝ) ^ 2 / 4 * laplace + remainder) :
    expectation ≤ (1 - (2 : ℝ) ^ (-(26 : ℤ))) * Real.sqrt d := by
  have hroot : Real.sqrt d ≤ 4 := by
    have h := Real.sqrt_le_sqrt (show d ≤ 16 by linarith)
    norm_num at h
    exact h
  have ht := mul_le_mul_of_nonneg_left laplaceBound
    (show 0 ≤ (1 / 64 : ℝ) ^ 2 / 4 by norm_num)
  norm_num at ht remainderBound taylor ⊢
  linarith

/-- Substituting the second and fourth moments at z=d/4 yields the
constant in (eq:halfbound), before the boundary-drift split. -/
theorem half_line_moment_arithmetic (b d drift second fourth potential c : ℝ)
    (hd : 0 < d) (hc : 1 / 2 ≤ c)
    (virial : second + 2 * (b + 1) * drift = c * (d / 4) ^ 2)
    (fourthBound : fourth ≤ (3 / 2) * (d / 4) ^ 2 + (9 / 8) * (d / 4) ^ 4)
    (majorant : potential ≤ 1 - drift / (2 * d) - second / (16 * d ^ 2)
      + fourth / (4 * d ^ 4)) :
    potential ≤ 1 - 7 / 8192 + 3 / (128 * d ^ 2) +
      drift * ((b + 1) / (8 * d ^ 2) - 1 / (2 * d)) := by
  have secondEq : second = c * (d / 4) ^ 2 - 2 * (b + 1) * drift := by linarith only [virial]
  calc
    _ ≤ 1 - drift / (2 * d) -
        (c * (d / 4) ^ 2 - 2 * (b + 1) * drift) / (16 * d ^ 2) +
        ((3 / 2) * (d / 4) ^ 2 + (9 / 8) * (d / 4) ^ 4) / (4 * d ^ 4) := by
      rw [secondEq] at majorant
      have scaledFourth : fourth / (4 * d ^ 4) ≤
          ((3 / 2) * (d / 4) ^ 2 + (9 / 8) * (d / 4) ^ 4) / (4 * d ^ 4) :=
        div_le_div_of_nonneg_right fourthBound (by positivity)
      exact majorant.trans (add_le_add le_rfl scaledFourth)
    _ = 1 - c / 256 + 9 / 8192 + 3 / (128 * d ^ 2) +
        drift * ((b + 1) / (8 * d ^ 2) - 1 / (2 * d)) := by
      field_simp [ne_of_gt hd] <;> ring
    _ ≤ _ := by linarith

theorem half_line_finish (b d drift potential : ℝ) (hd : 8 ≤ d) (drift_nonneg : 0 ≤ drift)
    (momentBound : potential ≤ 1 - 7 / 8192 + 3 / (128 * d ^ 2) +
      drift * ((b + 1) / (8 * d ^ 2) - 1 / (2 * d)))
    (remoteDrift : 4 * d < b + 1 → drift * ((b + 1) / (8 * d ^ 2)) ≤ 1 / 8192) :
    potential ≤ 1 - 3 / 8192 := by
  have positive : 0 < d := by linarith
  have small : 3 / (128 * d ^ 2) ≤ (3 / 8192 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg (show 0 ≤ d - 8 by linarith) (show 0 ≤ d + 8 by linarith)]
  have driftTerm : drift * ((b + 1) / (8 * d ^ 2) - 1 / (2 * d)) ≤ 1 / 8192 := by
    by_cases near : b + 1 ≤ 4 * d
    · have le : (b + 1) / (8 * d ^ 2) ≤ 1 / (2 * d) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith [mul_le_mul_of_nonneg_right near (show 0 ≤ 2 * d by positivity)]
      exact (mul_nonpos_of_nonneg_of_nonpos drift_nonneg (sub_nonpos.mpr le)).trans (by norm_num)
    · exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) drift_nonneg).trans
        (remoteDrift (lt_of_not_ge near))
  linarith

end QuantumPath
