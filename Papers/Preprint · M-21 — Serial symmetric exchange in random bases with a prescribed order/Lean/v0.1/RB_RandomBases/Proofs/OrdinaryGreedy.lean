import RB_RandomBases.Proofs.ParameterBounds

/-! The finite ordinary-greedy bounds, including the binary constant. -/
namespace BasisExchange.RB

open scoped BigOperators

theorem ordinaryMiss_one (q : ℝ) : ordinaryMiss q 1 = 0 := by
  unfold ordinaryMiss
  simp only [pow_one]
  rw [show 2*q-1-q-(q-1)=0 by ring,zero_div]

private theorem pow_add_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    x^(m+1)+y^(m+1) ≤ (x+y)^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ x,pow_succ y,pow_succ (x+y)]
    have he := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    have h₁ := mul_nonneg (pow_nonneg hx (m+1)) hy
    have h₂ := mul_nonneg (pow_nonneg hy (m+1)) hx
    nlinarith only [he,h₁,h₂]

theorem ordinaryMiss_range {q : ℝ} (hq : 2 ≤ q) (m : ℕ) :
    0 ≤ ordinaryMiss q (m+1) ∧ ordinaryMiss q (m+1) ≤ rho q^(m+1) := by
  have hq₀ : 0 < q := by linarith
  have hq₁ : 1 < q := by linarith
  have hp : 1 < q^(m+1) := one_lt_pow₀ hq₁ (Nat.succ_ne_zero _)
  have hd : 0 < q^(m+1)*(q^(m+1)-1) := mul_pos (pow_pos hq₀ _) (sub_pos.mpr hp)
  constructor
  · apply div_nonneg _ hd.le
    have he := pow_add_lower hq₀.le (by linarith : 0 ≤ q-1) m
    rw [show q+(q-1)=2*q-1 by ring] at he
    linarith
  · have hρ := rho_range hq
    have hle : rho q^(m+1) ≤ 1 := pow_le_one₀ hρ.1 (hρ.2.trans (by norm_num))
    rw [ordinaryMiss,div_le_iff₀ hd]
    have he : (2*q-1)^(m+1) = rho q^(m+1)*(q^(m+1))^2 := by
      unfold rho
      rw [div_pow, ← pow_mul, Nat.mul_comm, pow_mul]
      field_simp [hq₀.ne']
    rw [he]
    have hmul := mul_le_mul_of_nonneg_right hle (pow_nonneg hq₀.le (m+1))
    have hn := pow_nonneg (show 0 ≤ q-1 by linarith) (m+1)
    nlinarith only [hmul,hn]

private theorem geom_tail_bound {ρ : ℝ} (hρ : 0 ≤ ρ) (h₁ : ρ < 1) (k n : ℕ) :
    (∑ j ∈ Finset.range n, ρ^(k+j)) ≤ ρ^k/(1-ρ) := by
  have hs : (∑ j ∈ Finset.range n, ρ^j)*(1-ρ) = 1-ρ^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,add_mul,ih,pow_succ]
      ring
  simp only [pow_add,← Finset.mul_sum]
  rw [le_div_iff₀ (sub_pos.mpr h₁),mul_assoc,hs]
  exact mul_le_of_le_one_right (pow_nonneg hρ _) (by linarith [pow_nonneg hρ n])

theorem ordinary_failure_sum {q : ℝ} (hq : 2 ≤ q) (r n : ℕ) :
    (∑ j ∈ Finset.range n, ordinaryMiss q (r+1+j)) ≤ rho q^(r+1)/(1-rho q) := by
  have hρ := rho_range hq
  apply (Finset.sum_le_sum (fun j _ => ?_)).trans
    (geom_tail_bound hρ.1 (hρ.2.trans_lt (by norm_num)) (r+1) n)
  simpa only [Nat.add_right_comm] using (ordinaryMiss_range hq (r+j)).2

private theorem product_survive_ge {f : ℕ → ℝ}
    (hf₀ : ∀ j, 0 ≤ f j) (hf₁ : ∀ j, f j ≤ 1) (n : ℕ) :
    1-(∑ j ∈ Finset.range n, f j) ≤ ∏ j ∈ Finset.range n, (1-f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsum : 0 ≤ ∑ j ∈ Finset.range n, f j := Finset.sum_nonneg fun j _ => hf₀ j
    rw [Finset.sum_range_succ,Finset.prod_range_succ]
    apply le_trans ?_ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (hf₁ n)))
    nlinarith only [mul_nonneg hsum (hf₀ n)]

private theorem binary_prefix_product :
    1/8 < (∏ j ∈ Finset.range 10, (1-ordinaryMiss 2 (j+1))) *
      (1-4*(3/4:ℝ)^11) := by
  norm_num [ordinaryMiss,Finset.prod_range_succ]

private theorem rho_at_least_three {q : ℝ} (hq : 3 ≤ q) : rho q ≤ 5/9 := by
  have hprod : 0 ≤ (q-3)*(5*q-3) := mul_nonneg (by linarith) (by linarith)
  rw [rho,div_le_iff₀ (sq_pos_of_pos (show 0 < q by linarith))]
  nlinarith only [hprod]

/-- The paper's finite product is uniformly larger than 1/8. -/
theorem ordinary_success_product {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    1/8 < (∏ j ∈ Finset.range n, (1-ordinaryMiss (q : ℝ) (j+1))) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h₀ (j : ℕ) := (ordinaryMiss_range hq' j).1
  have h₁ (j : ℕ) : ordinaryMiss (q : ℝ) (j+1) ≤ 1 :=
    (ordinaryMiss_range hq' j).2.trans
      (pow_le_one₀ (rho_range hq').1 ((rho_range hq').2.trans (by norm_num)))
  rcases eq_or_lt_of_le hq with rfl | hq3
  · have hf (j : ℕ) : 0 ≤ 1-ordinaryMiss 2 (j+1) := sub_nonneg.mpr (h₁ j)
    have htail (n : ℕ) :
        1-4*(3/4:ℝ)^11 ≤ ∏ j ∈ Finset.range n, (1-ordinaryMiss 2 (j+11)) := by
      apply le_trans _ (product_survive_ge (f := fun j => ordinaryMiss 2 (j+11))
        (fun j => h₀ (j+10)) (fun j => h₁ (j+10)) n)
      have ht := ordinary_failure_sum (q := (2 : ℝ)) (by norm_num) 10 n
      have he : rho 2 = 3/4 := by norm_num [rho]
      rw [he] at ht
      simp only [show (10 : ℕ)+1=11 by decide, Nat.add_comm 11] at ht
      linarith only [ht]
    by_cases hn : n ≤ 10
    · have hl : (∏ j ∈ Finset.range 10, (1-ordinaryMiss 2 (j+1))) ≤
          ∏ j ∈ Finset.range n, (1-ordinaryMiss 2 (j+1)) :=
        Finset.prod_le_prod_of_subset_of_le_one (Finset.range_subset_range.mpr hn)
          (fun j _ => hf j) (fun j _ _ => sub_le_self _ (h₀ j))
      have hp : 0 ≤ ∏ j ∈ Finset.range 10, (1-ordinaryMiss 2 (j+1)) :=
        Finset.prod_nonneg fun j _ => hf j
      exact (binary_prefix_product.trans_le (mul_le_of_le_one_right hp
        (sub_le_self _ (by positivity)))).trans_le hl
    · let m := n-10
      have he : n = 10+m := by dsimp [m]; omega
      rw [he,Finset.prod_range_add]
      exact binary_prefix_product.trans_le
        (mul_le_mul_of_nonneg_left (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htail m)
          (Finset.prod_nonneg fun j _ => hf j))
  · cases n with
    | zero => norm_num
    | succ n =>
      have hq'' : (3 : ℝ) ≤ q := by exact_mod_cast hq3
      have hs := ordinary_failure_sum hq' 1 n
      have hρ := rho_range hq'
      have hρ' := rho_at_least_three hq''
      have hnum : rho (q : ℝ)^2 ≤ (5/9 : ℝ)^2 := pow_le_pow_left₀ hρ.1 hρ' _
      have hden : (4/9 : ℝ) ≤ 1-rho (q : ℝ) := by linarith
      have hfrac : rho (q : ℝ)^2/(1-rho (q : ℝ)) ≤ 25/36 := by
        rw [div_le_iff₀ (by linarith : 0 < 1-rho (q : ℝ))]
        nlinarith only [hnum,hden]
      have hl := product_survive_ge h₀ h₁ (n+1)
      have hsum : (∑ j ∈ Finset.range (n+1), ordinaryMiss (q : ℝ) (j+1)) ≤ 25/36 := by
        rw [Finset.sum_range_succ',ordinaryMiss_one,add_zero]
        simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hs.trans hfrac
      linarith only [hl,hsum]

end BasisExchange.RB
