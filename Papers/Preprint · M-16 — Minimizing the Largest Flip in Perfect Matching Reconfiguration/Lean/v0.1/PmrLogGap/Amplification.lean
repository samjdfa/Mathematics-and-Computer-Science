import PmrLogGap.FlipCost

namespace PmrLogGap

theorem order_upper_bound (v m L : ℕ) (hL : 1 ≤ L) :
    2*v+(4*L-2)*m ≤ 4*L*(v+m) := by
  rw [Nat.mul_add]
  have h₁ : 2*v ≤ (4*L)*v := Nat.mul_le_mul_right _ (by omega)
  have h₂ : (4*L-2)*m ≤ (4*L)*m := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  omega

/-- The polynomial chain length beats the n^(1-epsilon)
approximation factor once the positive exponent left by amplification
clears the constant from the graph order. -/
theorem amplification_inequality (ε s L N : ℝ) (R : ℕ)
    (he : 0 < ε) (he1 : ε < 1)
    (hs : 1 ≤ s) (hL : 0 < L) (hN : 0 ≤ N)
    (hsize : N ≤ 4*L*s) (hchain : s^(R:ℝ) ≤ L)
    (hlarge : 2*(4:ℝ)^(1-ε) < s^((R:ℝ)*ε-(1-ε))) :
    2*N^(1-ε) < L := by
  let p := 1-ε
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hs0 : 0 < s := by linarith
  have hsP : 0 < s^p := Real.rpow_pos_of_pos hs0 _
  have hLp : 0 < L^p := Real.rpow_pos_of_pos hL _
  have hg : (s^(R:ℝ))^ε ≤ L^ε :=
    Real.rpow_le_rpow (Real.rpow_nonneg hs0.le _) hchain he.le
  rw [← Real.rpow_mul hs0.le] at hg
  have hmul := mul_lt_mul_of_pos_right hlarge hsP
  change 2 * (4:ℝ)^p * s^p < s^((R:ℝ)*ε-p) * s^p at hmul
  rw [← Real.rpow_add hs0, sub_add_cancel] at hmul
  have hbound : 2*(4:ℝ)^p*s^p < L^ε := hmul.trans_le hg
  have hmono := Real.rpow_le_rpow hN hsize hp
  calc
    _ ≤ 2*(4*L*s)^p := mul_le_mul_of_nonneg_left hmono (by norm_num)
    _ = (2*(4:ℝ)^p*s^p)*L^p := by
      rw [Real.mul_rpow (by positivity) hs0.le, Real.mul_rpow (by norm_num) hL.le]
      ring
    _ < L^ε*L^p := mul_lt_mul_of_pos_right hbound hLp
    _ = L := by rw [← Real.rpow_add hL, show ε+p = 1 by dsimp [p]; ring,Real.rpow_one]

/-- A fixed integer power of the source size provides the required
chain length for all sufficiently large source inputs. -/
theorem fixed_power_amplification (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) :
    ∃ (R : ℕ) (S : ℝ), ∀ s L N : ℝ, 1 ≤ s → S < s → 0 < L → 0 ≤ N →
      N ≤ 4*L*s → s^(R:ℝ) ≤ L → 2*N^(1-ε) < L := by
  obtain ⟨R,hR⟩ := exists_nat_gt ((1-ε)/ε)
  have hR' : 1-ε < (R:ℝ)*ε := (div_lt_iff₀ he).mp hR
  let q := (R:ℝ)*ε-(1-ε)
  let C : ℝ := 2*(4:ℝ)^(1-ε)
  have hq : 0 < q := sub_pos.mpr hR'
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨R,C^(1/q),?_⟩
  intro s L N hs hS hL hN hsize hchain
  have hS₀ : 0 ≤ C^(1/q) := Real.rpow_nonneg hC.le _
  have hstrict := Real.rpow_lt_rpow hS₀ hS hq
  rw [← Real.rpow_mul hC.le, one_div_mul_cancel₀ hq.ne', Real.rpow_one] at hstrict
  exact amplification_inequality ε s L N R he he1 hs hL hN hsize hchain hstrict

/-- A numerical upper approximation can be separated at a strict
gap threshold regardless of integrality of its output. -/
theorem estimate_decodes_gap (κ z factor L : ℝ) (hf : 0 ≤ factor)
    (hz : κ ≤ z ∧ z ≤ factor*κ) (hgap : 2*factor < L)
    (hpromise : κ ≤ 2 ∨ L ≤ κ) :
    (z < L ↔ κ ≤ 2) := by
  constructor
  · intro h
    rcases hpromise with hκ | hκ
    · exact hκ
    · exact ((not_lt_of_ge (hκ.trans hz.1)) h).elim
  · intro h
    exact (hz.2.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left h hf)).trans_lt hgap

end PmrLogGap
