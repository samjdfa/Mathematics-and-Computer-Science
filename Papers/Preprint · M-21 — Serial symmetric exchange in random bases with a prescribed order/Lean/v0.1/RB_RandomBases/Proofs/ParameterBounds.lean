import RB_RandomBases.Proofs.FailureComposition

/-! The reserve-search term decays uniformly in the field order. -/
namespace BasisExchange.RB

theorem index_le_power {q : ℕ} (hq : 2 ≤ q) (d : ℕ) : d ≤ q^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hp : 0 < q^d := pow_pos (by omega) _
    rw [pow_succ]
    calc
      d+1 ≤ q^d+q^d := by omega
      _ = q^d*2 := by ring
      _ ≤ q^d*q := Nat.mul_le_mul_left _ hq

theorem search_groups_floor {n w : ℕ} (hw : 0 < w) (hn : 2*w ≤ n) :
    n ≤ 4*w*(n/2/w) := by
  let m := n/2/w
  have hN : w ≤ n/2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hw).mpr (by simpa using hN)
  have hd : n/2 = w*m + n/2%w := (Nat.div_add_mod (n/2) w).symm
  have hmod := Nat.mod_lt (n/2) hw
  have hhalf := Nat.div_add_mod n 2
  have htwo := Nat.mod_lt n (by decide : 0 < 2)
  have hwm : w ≤ w*m := by simpa using Nat.mul_le_mul_left w hm
  change n ≤ 4*w*m
  nlinarith only [hd,hmod,hhalf,htwo,hwm]

private theorem sq_half_le_exp {x : ℝ} (hx : 0 ≤ x) : x^2/2 ≤ Real.exp x := by
  rw [Real.exp_eq_tsum_div]
  have hs := (Real.hasSum_pow_div_factorial x).summable
  simpa using hs.le_tsum (i := 2) (fun n _ => div_nonneg (pow_nonneg hx n) (by positivity))

/-- A concrete uniform bound on the two reserve-search terms. The
denominator q^d gives a stronger power than n^(-1/25) under the
paper's choice of d. -/
theorem reserve_search_bound {q n d : ℕ} (hq : 2 ≤ q) (hd : 0 < d)
    (hn : q^(10*d) ≤ n) :
    let k := 4*d
    let w := 5*d
    let N := n/2
    let L := n-N
    (q : ℝ)^k / (q : ℝ)^L +
      (w : ℝ)*Real.exp (-(N/w : ℕ) * ((q : ℝ)^(2*k))⁻¹) ≤
        4001/(q : ℝ)^d := by
  let Q : ℝ := q
  let a := Q^d
  have hQ : 2 ≤ Q := by exact_mod_cast hq
  have hQp : 0 < Q := by linarith
  have ha : 0 < a := pow_pos hQp _
  have hd' : d ≤ q^d := index_le_power hq d
  have h2 : 2 ≤ q^d := by
    exact hq.trans (Nat.le_self_pow hd.ne' _)
  have hlarge : 10*d ≤ q^(10*d) := by
    rw [Nat.mul_comm, pow_mul]
    have ha₄ : 16 ≤ (q^d)^4 := Nat.pow_le_pow_left h2 _
    have hrest : 1 ≤ (q^d)^5 := Nat.one_le_pow _ _ (by omega)
    have hseq : 10 ≤ (q^d)^9 := by
      rw [show (9 : ℕ) = 4+5 by decide,pow_add]
      calc
        10 ≤ 16*1 := by decide
        _ ≤ _ := Nat.mul_le_mul ha₄ hrest
    exact (Nat.mul_le_mul hd' hseq).trans_eq (by rw [← pow_succ', show 9+1=10 by decide])
  have hnd : 10*d ≤ n := hlarge.trans hn
  have hgroups := search_groups_floor (n := n) (w := 5*d) (by omega) (by omega)
  have hL : 5*d ≤ n-n/2 := by omega
  have htail : Q^(4*d)/Q^(n-n/2) ≤ 1/a := by
    rw [div_le_div_iff₀ (pow_pos hQp _) ha,one_mul,← pow_add]
    exact pow_le_pow_right₀ (by linarith : 1 ≤ Q) (by omega)
  have hw : (5*d : ℝ) ≤ 5*a := by
    have h : (d : ℝ) ≤ a := by exact_mod_cast hd'
    linarith
  have hm : (n : ℝ) ≤ 4*(5*d : ℝ)*((n/2/(5*d) : ℕ) : ℝ) := by exact_mod_cast hgroups
  have hqp : Q^(10*d) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow : Q^(10*d) = a^2 * Q^(8*d) := by
    dsimp [a]
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have harg : a/20 ≤ ((n/2/(5*d) : ℕ) : ℝ) * (Q^(2*(4*d)))⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_right hw
      (show 0 ≤ 4 * ((n/2/(5*d) : ℕ) : ℝ) by positivity)
    rw [hpow] at hqp
    have hh : a^2 * Q^(8*d) ≤ 20*a*((n/2/(5*d) : ℕ) : ℝ) := by linarith only [hqp,hm,hmul]
    have hc' : a * Q^(8*d) ≤ 20*((n/2/(5*d) : ℕ) : ℝ) := by
      apply (mul_le_mul_left ha).mp
      nlinarith only [hh]
    rw [show 2*(4*d) = 8*d by omega, ← div_eq_mul_inv,
      div_le_div_iff₀ (by norm_num : 0 < (20 : ℝ)) (pow_pos hQp _)]
    simpa only [mul_comm] using hc'
  have hexp : Real.exp (-(a/20)) ≤ 800/a^2 := by
    have hh := sq_half_le_exp (show 0 ≤ a/20 by positivity)
    have hmul := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-(a/20))).le
    rw [mul_comm (Real.exp (a/20)), ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    apply (le_div_iff₀ (pow_pos ha 2)).mpr
    nlinarith only [hmul]
  have hfind :
      (5*d : ℝ)*Real.exp (-(((n/2/(5*d) : ℕ) : ℝ)) * (Q^(2*(4*d)))⁻¹) ≤ 4000/a := calc
    _ ≤ (5*a)*Real.exp (-(a/20)) := by
      apply mul_le_mul hw _ (Real.exp_pos _).le (by positivity)
      apply Real.exp_le_exp.mpr
      rw [neg_mul]
      linarith only [harg]
    _ ≤ (5*a)*(800/a^2) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by field_simp [ha.ne'] <;> ring
  change Q^(4*d)/Q^(n-n/2) +
    (5*d : ℕ) * Real.exp (-(((n/2/(5*d) : ℕ) : ℝ)) * (Q^(2*(4*d)))⁻¹) ≤ 4001/a
  push_cast
  linarith only [htail,hfind,show (1:ℝ)/a+4000/a=4001/a by ring]

/-- The reserve contribution fits the same exponent scale as the
ordinary-phase bound without a field-dependent constant. -/
theorem reserve_exponent {q n d : ℕ} (hq : 2 ≤ q) (hd : 0 < d) (hn : n < q^(10*(d+1))) :
    (n : ℝ) * ((q : ℝ)^d)⁻¹ ^ 25 < 1 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : 0 < (q : ℝ) := by linarith
  have hpow : (n : ℝ) < ((q : ℝ)^d)^25 := by
    have hn' : (n : ℝ) < (q : ℝ)^(10*(d+1)) := by exact_mod_cast hn
    rw [← pow_mul]
    exact hn'.trans_le (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ q) (by omega))
  rw [inv_pow, ← div_eq_mul_inv, div_lt_one (pow_pos (pow_pos hqpos _) _)]
  exact hpow

theorem reserve_work_polynomial {q n d : ℕ} (hq : 2 ≤ q) (hn : q^(10*d) ≤ n) :
    (4*d)*d*q^(3*d) + n*(4*d)*(5*d) + (4*d)^3 ≤ 88*n^3 := by
  have hd : d ≤ n := (index_le_power hq d).trans
    ((Nat.pow_le_pow_right (by omega) (by omega : d ≤ 10*d)).trans hn)
  have hpow : q^(3*d) ≤ n :=
    (Nat.pow_le_pow_right (by omega) (by omega : 3*d ≤ 10*d)).trans hn
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hd) hd) hpow
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.mul_le_mul_left 4 hd))
    (Nat.mul_le_mul_left 5 hd)
  have h₃ := Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hd) 3
  nlinarith only [h₁,h₂,h₃]

end BasisExchange.RB
