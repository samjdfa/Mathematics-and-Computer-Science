import RB_RandomBases.Proofs.ConcreteReserveLaw
import RB_RandomBases.Proofs.ParameterBounds

namespace BasisExchange.RB

open scoped Classical

noncomputable section

-- The admissible dimensions form a finite, nonempty initial interval.
private def admissibleReserves (q n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter (fun d => q^(10*d) ≤ n)

def chosenReserve (q n : ℕ) : ℕ :=
  if h : (admissibleReserves q n).Nonempty then (admissibleReserves q n).max' h else 0

theorem chosenReserve_bounds {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) :
    q^(10*chosenReserve q n) ≤ n ∧ n < q^(10*(chosenReserve q n+1)) := by
  have hs : (admissibleReserves q n).Nonempty :=
    ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n),by simpa using hn⟩⟩
  let d := (admissibleReserves q n).max' hs
  have hmem := Finset.max'_mem (admissibleReserves q n) hs
  have hdMax : ∀ j ∈ admissibleReserves q n, j ≤ d :=
    fun j hj => Finset.le_max' _ j hj
  rw [chosenReserve,dif_pos hs]
  refine ⟨(Finset.mem_filter.mp hmem).2,?_⟩
  by_contra! h
  have hd : d+1 ≤ q^(d+1) := index_le_power hq _
  have hl : q^(d+1) ≤ q^(10*(d+1)) :=
    Nat.pow_le_pow_right (by omega : 0 < q) (by omega)
  have hm : d+1 ∈ admissibleReserves q n :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hd.trans (hl.trans h); omega),h⟩
  have hc := hdMax _ hm
  omega

def targetRate (n : ℕ) : ℝ := (n : ℝ)^(-(1/25 : ℝ))

theorem targetRate_pos {n : ℕ} (hn : 0 < n) : 0 < targetRate n :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

theorem targetRate_pow {n : ℕ} (hn : 0 < n) : targetRate n ^ 25 = (n : ℝ)⁻¹ := by
  rw [targetRate,← Real.rpow_natCast,← Real.rpow_mul (by positivity),
    show (-(1/25 : ℝ))*25 = -1 by norm_num,Real.rpow_neg_one]

theorem rate_of_power {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a)
    (h : (n : ℝ)*a^25 < 1) : a ≤ targetRate n := by
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  by_contra! h'
  have hh := pow_lt_pow_left₀ h' (targetRate_pos hn).le (by decide : (25 : ℕ) ≠ 0)
  rw [targetRate_pow hn] at hh
  have he := mul_lt_mul_of_pos_left hh hnp
  rw [mul_inv_cancel₀ hnp.ne'] at he
  exact (lt_asymm h he)

theorem reserveSize_log {q n d : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (hd : q^(10*d) ≤ n) :
    (d : ℝ) ≤ Real.log n/(10*Real.log 2) := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : 0 < (q : ℝ) := by positivity
  have hl := Real.log_le_log (pow_pos hqp _) (show (q : ℝ)^(10*d) ≤ n by exact_mod_cast hd)
  have hlq := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hqr
  rw [Real.log_pow] at hl
  push_cast at hl
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (le_div_iff₀ (show 0 < 10*Real.log 2 by positivity)).mpr
  have hm := mul_le_mul_of_nonneg_left hlq (show 0 ≤ 10*(d : ℝ) by positivity)
  nlinarith only [hl,hm]

/-- The two finite estimates give the stated rate with an absolute
constant, uniformly also when the field size depends on n. -/
theorem uniform_main_rate {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) (good fail : Finset Ω)
    (hsearch : ((Finset.univ \ good).card : ℝ) / Fintype.card Ω ≤
      if chosenReserve q n = 0 then 0 else
        let d := chosenReserve q n
        (q : ℝ)^(4*d)/(q : ℝ)^(n-n/2) +
          ((5*d : ℕ) : ℝ)*Real.exp (-((n/2/(5*d) : ℕ) : ℝ)*((q : ℝ)^(8*d))⁻¹))
    (hstop : ∀ h : good.Nonempty, ((fail ∩ good).card : ℝ) / good.card ≤
      1000 * (chosenReserve q n+1) * (rho q)^(chosenReserve q n+1)) :
    (fail.card : ℝ) / Fintype.card Ω ≤
      (5001 + 1000/(10*Real.log 2)) * (1+Real.log n) * targetRate n := by
  let d := chosenReserve q n
  obtain ⟨hscale,hnext⟩ := chosenReserve_bounds hq hn
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hnr : (n : ℝ) < (q : ℝ)^(10*(d+1)) := by exact_mod_cast hnext
  have hrho := (rho_range hqr).1
  have hrate := rate_of_power hn (pow_nonneg hrho (d+1)) (exponent hqr hnr)
  have hbad : ((Finset.univ \ good).card : ℝ) / Fintype.card Ω ≤ 4001 * targetRate n := by
    by_cases hd : d = 0
    · exact (by simpa [d,hd] using hsearch : _ ≤ 0).trans (by positivity)
    · have hR := reserve_search_bound hq (Nat.pos_of_ne_zero hd) hscale
      have hR' :
        (q : ℝ)^(4*d)/(q : ℝ)^(n-n/2) +
          ((5*d : ℕ) : ℝ)*Real.exp (-((n/2/(5*d) : ℕ) : ℝ)*((q : ℝ)^(8*d))⁻¹) ≤
            4001 / (q : ℝ)^d := by simpa [show 2*(4*d) = 8*d by omega] using hR
      have he := reserve_exponent hq (Nat.pos_of_ne_zero hd) hnext
      have hsmall : (1/(q : ℝ)^d) ≤ targetRate n :=
        rate_of_power hn (by positivity) (by simpa [one_div] using he)
      have hs : ((Finset.univ \ good).card : ℝ) / Fintype.card Ω ≤ 4001/(q : ℝ)^d :=
        (by simpa [d,hd] using hsearch : _ ≤ _).trans hR'
      exact hs.trans (by simpa [mul_one_div] using
        mul_le_mul_of_nonneg_left hsmall (by norm_num : (0 : ℝ) ≤ 4001))
  have hfail := partition_failure (good := good) (fail := fail)
    (show 0 ≤ 1000 * (d+1) * targetRate n by positivity) hbad
    (fun hg => (hstop hg).trans (mul_le_mul_of_nonneg_left hrate (by positivity)))
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hℓ : 0 < 10*Real.log 2 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hdl := reserveSize_log hq hn hscale
  have hlin : 4001+1000*((d : ℝ)+1) ≤
      (5001+1000/(10*Real.log 2))*(1+Real.log n) := by
    have hm := mul_le_mul_of_nonneg_left hdl (by norm_num : (0 : ℝ) ≤ 1000)
    have hp : 0 ≤ (1000/(10*Real.log 2)) := by positivity
    have hh : Real.log n / (10*Real.log 2) * 1000 =
        (1000 / (10*Real.log 2))*Real.log n := by ring
    nlinarith only [hm,hlog,hp,hh]
  apply hfail.trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hlin (targetRate_pos hn).le

end
end BasisExchange.RB
