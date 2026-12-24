import RB_RandomBases.Proofs.Probability
import RB_RandomBases.Proofs.Stopping

/-! Random bases, §§4.1 and 5.3. The numerical source of 1/25. -/
namespace BasisExchange.RB

/-- All coefficients of q^8 - (2q-1)^5 are positive in powers of q-2. -/
theorem reserve_gap {q : ℝ} (h : 2 ≤ q) : (2*q-1)^5 < q^8 := by
  let t := q-2
  have ht : 0 ≤ t := sub_nonneg.mpr h
  have eq : q^8 - (2*q-1)^5 =
      13 + 214*t + 712*t^2 + 1072*t^3 + 880*t^4 + 416*t^5 +
        112*t^6 + 16*t^7 + t^8 := by unfold t; ring
  apply sub_pos.mp
  rw [eq]
  linarith only [ht,pow_nonneg ht 2,pow_nonneg ht 3,pow_nonneg ht 4,
    pow_nonneg ht 5,pow_nonneg ht 6,pow_nonneg ht 7,pow_nonneg ht 8]

theorem fifth {q : ℝ} (h : 2 ≤ q) : rho q ^ 5 * q^2 < 1 := by
  have hq : 0 < q := by linarith
  rw [rho,div_pow,div_mul_eq_mul_div,div_lt_iff₀ (pow_pos (pow_pos hq _) _),one_mul]
  calc
    _ < q^8 * q^2 := mul_lt_mul_of_pos_right (reserve_gap h) (pow_pos hq _)
    _ = _ := by ring

/-- Without fractional powers, express ρ^(d+1) < n^(-1/25). -/
theorem exponent {q n : ℝ} {d : ℕ} (h : 2 ≤ q) (hn : n < q^(10*(d+1))) :
    n * (rho q ^ (d+1))^25 < 1 := by
  have hr := (rho_range h).1
  have h' : 0 ≤ rho q ^ 5 * q^2 := mul_nonneg (pow_nonneg hr _) (sq_nonneg _)
  have he := pow_lt_one₀ h' (fifth h) (show 5*(d+1) ≠ 0 by omega)
  calc
    _ ≤ q^(10*(d+1)) * (rho q ^ (d+1))^25 :=
      mul_le_mul_of_nonneg_right hn.le (pow_nonneg (pow_nonneg hr _) _)
    _ = (rho q ^ 5 * q^2)^(5*(d+1)) := by
      rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm]
      rw [show (d+1)*25 = 5*(5*(d+1)) by omega,show 10*(d+1) = 2*(5*(d+1)) by omega]
    _ < 1 := he

/-- Combine the recurrence and the choice of parameters on the ordinary phase.
The separate probability that no reserve was found is outside this bound. -/
theorem ordinary_phase {q n : ℝ} {d : ℕ} {p : ℕ → ℕ → ℝ}
    (h : 2 ≤ q) (hn : n < q^(10*(d+1))) (hp : Recurrence (rho q) p) (s : ℕ) :
    ∃ ε : ℝ, 0 ≤ ε ∧ n * ε^25 < 1 ∧ p s d ≤ 1000 * (d+1) * ε :=
  ⟨_,pow_nonneg (rho_range h).1 _,exponent h hn,stopping (rho_range h).1 (rho_range h).2 hp s d⟩
end BasisExchange.RB
