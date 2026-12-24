import RB_RandomBases.Proofs.Miss
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Random bases, Lemma 2.2, in the uniform affine-pair model. -/
namespace BasisExchange.RB
open Fintype
open scoped Classical
variable {I K : Type} [Fintype I] [Field K] [Fintype K]

noncomputable def rho (q : ℝ) : ℝ := (2*q-1)/q^2

theorem rho_range {q : ℝ} (h : 2 ≤ q) : 0 ≤ rho q ∧ rho q ≤ 3/4 := by
  have pos : 0 < q := by linarith
  constructor
  · exact div_nonneg (by linarith) (sq_nonneg _)
  · rw [rho,div_le_iff₀ (pow_pos pos _)]
    nlinarith [sq_nonneg (q-2)]

noncomputable def missFraction (L : Form I K) (S : Finset I) : ℝ :=
  (card (Miss L S) : ℝ) / card (Solutions L)

variable [Nonempty I]

private theorem size (I K : Type) [Fintype I] [Nonempty I] [Fintype K] [Field K] :
    1 < (card K : ℝ) ^ card I := by
  have h : 1 < (card K : ℝ) := by exact_mod_cast (one_lt_card (α := K))
  exact one_lt_pow₀ h (Nat.ne_of_gt card_pos)

omit [Nonempty I] in
private theorem normalize (L : Form I K) (h0 : L 0 = 0)
    (onto : ∀ a, a ≠ 0 → ∃ b, L a b = 1) (S : Finset I) :
    missFraction L S = ((card (Miss L S) : ℝ) * card K) /
      (((card K : ℝ)^card I - 1) * (card K : ℝ)^card I) := by
  have h := congrArg (fun x : ℕ => (x : ℝ)) (total L h0 onto)
  simp only [Nat.cast_mul,Nat.cast_sub (Nat.one_le_pow _ _ card_pos),
    Nat.cast_pow,Nat.cast_one] at h
  have hn : (card K : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (card_pos (α := K)))
  rw [← h,mul_div_mul_right _ _ hn]
  rfl

/-- Uniform probability on all solutions, with S fixed. -/
theorem subset_probability (L : Form I K) (h0 : L 0 = 0)
    (onto : ∀ a, a ≠ 0 → ∃ b, L a b = 1) (S : Finset I) :
    missFraction L S ≤ ((card K : ℝ)^card I * (rho (card K))^S.card - 1) /
      ((card K : ℝ)^card I - 1) ∧
    ((card K : ℝ)^card I * (rho (card K))^S.card - 1) /
      ((card K : ℝ)^card I - 1) ≤ (rho (card K))^S.card := by
  have hq : (2 : ℝ) ≤ card K := by
    exact_mod_cast (show 2 ≤ card K from one_lt_card)
  have hp : (0 : ℝ) < card K := by linarith
  have hm := size I K
  have hd := sub_pos.mpr hm
  constructor
  · have h := Nat.cast_le (α := ℝ) |>.mpr (subset_miss L h0 S)
    have h2 : 1 ≤ 2 * card K := by have : 1 < card K := one_lt_card; omega
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sub h2,
      Nat.cast_one,Nat.cast_ofNat] at h
    have eq : ((card K : ℝ)^card I)^2 * rho (card K)^S.card =
        (2*(card K : ℝ)-1)^S.card * ((card K : ℝ)^2)^(card I-S.card) := by
      rw [rho,div_pow,← pow_mul,Nat.mul_comm,pow_mul]
      conv_lhs =>
        arg 1
        rw [← Nat.sub_add_cancel (Finset.card_le_univ S),pow_add]
      rw [mul_assoc,mul_div_cancel₀ _ (pow_pos (pow_pos hp _) _).ne',mul_comm]
    rw [← eq] at h
    rw [normalize L h0 onto]
    conv_rhs => rw [← mul_div_mul_right _ _ (pow_pos hp (card I)).ne']
    exact div_le_div_of_nonneg_right (by linarith only [h]) (mul_pos hd (pow_pos hp _)).le
  · have hr := rho_range hq
    have hs : rho (card K)^S.card ≤ 1 :=
      pow_le_one₀ hr.1 (hr.2.trans (by norm_num))
    rw [div_le_iff₀ hd]
    linarith only [hs]

/-- The extra subtraction for the entire free set. -/
theorem full_probability (L : Form I K) (h0 : L 0 = 0)
    (onto : ∀ a, a ≠ 0 → ∃ b, L a b = 1) :
    missFraction L Finset.univ ≤
      ((2*(card K : ℝ)-1)^card I - (card K : ℝ)^card I - ((card K : ℝ)-1)^card I) /
        (((card K : ℝ)^card I - 1) * (card K : ℝ)^card I) := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (full_miss L h0)
  have h1 : 1 ≤ card K := card_pos
  have h2 : 1 ≤ 2 * card K := by omega
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sub h2,Nat.cast_sub h1,
    Nat.cast_one,Nat.cast_ofNat] at h
  have hm := size I K
  rw [normalize L h0 onto]
  exact div_le_div_of_nonneg_right (by linarith only [h])
    (mul_nonneg (sub_nonneg.mpr hm.le) (le_trans zero_le_one hm.le))


noncomputable def ordinaryMiss (q : ℝ) (m : ℕ) : ℝ :=
  ((2*q-1)^m-q^m-(q-1)^m)/(q^m*(q^m-1))

/-- The full free set has the sharper two-axis subtraction. -/
noncomputable def missCeiling (q : ℝ) (m s : ℕ) : ℝ :=
  min (rho q^s) (if s = m then ordinaryMiss q m else rho q^s)

theorem missCeiling_le_power (q : ℝ) (m s : ℕ) : missCeiling q m s ≤ rho q^s :=
  min_le_left _ _

theorem missCeiling_le_full (q : ℝ) (m : ℕ) : missCeiling q m m ≤ ordinaryMiss q m := by
  unfold missCeiling
  simpa only [if_pos rfl] using min_le_right (rho q^m) (ordinaryMiss q m)

end BasisExchange.RB
