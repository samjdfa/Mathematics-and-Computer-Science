import MMS.Iteration

open scoped BigOperators

namespace MMS.Rounding

abbrev Choice (n : ℕ) := Fin n × Fin n

/-- A partition into triples for each agent, numbered by rank.
The bijection says every rank appears exactly once in each partition. -/
structure RankedPartitions (n : ℕ) where
  rank : Fin n → Fin n × Fin 3 → Fin (3*n)
  bijective : ∀ a, Function.Bijective (rank a)

def RankedPartitions.request {n : ℕ} (P : RankedPartitions n) (r : Request (Choice n)) : ℕ :=
  (P.rank r.1.1 (r.1.2,r.2)).val + 1

private theorem uniform_agent {n : ℕ} (hn : 0 < n) (a : Fin n) :
    (∑ i ∈ (Finset.univ : Finset (Choice n)).filter (fun i => i.1 = a),
      (1 / (n : ℚ))) = 1 := by
  classical
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have h (i : Fin n) :
      (∑ j : Fin n, if i = a then (1 / (n : ℚ)) else 0) = if i = a then 1 else 0 := by
    by_cases hi : i = a <;> simp [hi, hq, mul_one_div_cancel₀]
  simp only [h]
  simp

private theorem rank_prefix_card (s k : ℕ) :
    ((Finset.univ : Finset (Fin s)).filter (fun r => r.val+1 ≤ k)).card = min k s := by
  let inc : Fin (min k s) ↪ Fin s :=
    ⟨fun i => ⟨i.val, i.isLt.trans_le (min_le_right _ _)⟩,fun _ _ h => Fin.ext (congrArg Fin.val h)⟩
  have he : (Finset.univ : Finset (Fin s)).filter (fun r => r.val+1 ≤ k) =
      (Finset.univ : Finset (Fin (min k s))).map inc := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi
      refine ⟨⟨i.val,lt_min (by omega) i.isLt⟩,trivial,Fin.ext rfl⟩
    · rintro ⟨r,_,rfl⟩
      exact (r.isLt.trans_le (min_le_left _ _))
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem uniform_prefix {n : ℕ} (hn : 0 < n) (P : RankedPartitions n) (k : ℕ) :
    prefixMass P.request (fun _ => 1/(n:ℚ)) k = (min k (3*n) : ℕ) := by
  classical
  have hq : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold prefixMass
  rw [Fintype.sum_prod_type]
  have hsum (a : Fin n) :
      (∑ j : Fin n, ∑ s : Fin 3, if P.request ((a,j),s) ≤ k then 1/(n:ℚ) else 0) =
        (min k (3*n) : ℕ)/(n:ℚ) := by
    rw [← Fintype.sum_prod_type]
    calc
      _ = ∑ r : Fin (3*n), if r.val+1 ≤ k then (1/(n:ℚ)) else 0 :=
        Fintype.sum_equiv (Equiv.ofBijective (P.rank a) (P.bijective a)) _ _ (fun _ => rfl)
      _ = _ := by
        rw [← Finset.sum_filter, Finset.sum_const, rank_prefix_card, nsmul_eq_mul, mul_one_div]
  have hswap :
      (∑ c : Choice n, ∑ s : Fin 3, if P.request (c,s) ≤ k then 1/(n:ℚ) else 0) =
        ∑ a : Fin n, ∑ j : Fin n, ∑ s : Fin 3, if P.request ((a,j),s) ≤ k then 1/(n:ℚ) else 0 :=
    Fintype.sum_prod_type _
  rw [hswap]
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

noncomputable def roundBudget (n : ℕ) : ℕ :=
  ⌈Real.logb (4/3) (4*(n : ℝ))⌉₊

/-- The manuscript's exact ceiling-log budget implies the integer
inequality for the final fractional support. -/
theorem roundBudget_spec (n : ℕ) (hn : 0 < n) :
    3^(roundBudget n)*(4*n) ≤ 4^(roundBudget n) := by
  let r := roundBudget n
  have hceil : Real.logb (4/3) (4*(n:ℝ)) ≤ (r:ℝ) := Nat.le_ceil _
  have hbase : (1:ℝ) < 4/3 := by norm_num
  have hpos : (0:ℝ) < 4/3 := by norm_num
  have hlog := Real.log_pos hbase
  have hmul : Real.log (4*(n:ℝ)) ≤ (r:ℝ) * Real.log (4/3) := by
    exact (div_le_iff₀ hlog).mp hceil
  have hexp := Real.exp_le_exp.mpr hmul
  have hN : 0 < (4*(n:ℝ)) := by positivity
  rw [Real.exp_log hN, mul_comm (r:ℝ), ← Real.rpow_def_of_pos hpos,
    Real.rpow_natCast, div_pow] at hexp
  have hm := (le_div_iff₀ (by positivity : 0 < (3:ℝ)^r)).mp hexp
  rw [mul_comm (4*(n:ℝ))] at hm
  exact_mod_cast hm

/-- A partition choice for every agent with the simultaneous rank
prefix excess of Proposition 2. Weights are integral at the output. -/
theorem rounded_triple_weights {n : ℕ} (hn : 0 < n) (P : RankedPartitions n) :
    ∃ y : Choice n → ℚ, (∀ i, y i = 0 ∨ y i = 1) ∧
      (∀ a, (∑ i ∈ Finset.univ.filter (fun i : Choice n => i.1 = a), y i) = 1) ∧
      ∀ k, prefixMass P.request y k ≤ (k : ℚ) + 6*(roundBudget n : ℚ) := by
  classical
  let x : Choice n → ℚ := fun _ => 1/(n:ℚ)
  have hx : InBox x := by
    intro i
    have hnq : (1:ℚ) ≤ (n:ℚ) := by exact_mod_cast hn
    refine ⟨by dsimp [x]; positivity, ?_⟩
    dsimp [x]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa using hnq)
  have hr (r : Request (Choice n)) : P.request r < 3*n+1 := by
    unfold RankedPartitions.request
    have h := (P.rank r.1.1 (r.1.2,r.2)).isLt
    omega
  /- For the initial rows use the zero-based ranks, so there are
     exactly 3n rank equations. -/
  let rank₀ (r : Request (Choice n)) : ℕ := (P.rank r.1.1 (r.1.2,r.2)).val
  obtain ⟨z,hz,hcard,hagent,hprefix⟩ := initial_sparse Prod.fst rank₀ (3*n)
    (fun r => (P.rank r.1.1 (r.1.2,r.2)).isLt) x hx
  have hcard' : (fractional z).card ≤ 4*n := by
    rw [Fintype.card_fin] at hcard
    omega
  have hzu : ∀ a : Fin n, (∑ i ∈ Finset.univ.filter (fun i : Choice n => i.1 = a), z i) = 1 :=
    fun a => (hagent a).trans (uniform_agent hn a)
  have hdec : 3^(roundBudget n)*(fractional z).card ≤ 4^(roundBudget n) :=
    (Nat.mul_le_mul_left _ hcard').trans (roundBudget_spec n hn)
  obtain ⟨y,hy,hyu,hd⟩ := integral_after_rounds Prod.fst P.request (roundBudget n) z hz hzu hdec
  refine ⟨y,hy,hyu,?_⟩
  intro k
  have hp : prefixMass P.request z k = prefixMass P.request x k := by
    cases k with
    | zero => simp [prefixMass, RankedPartitions.request]
    | succ k =>
      simpa only [prefixMass, rank₀, RankedPartitions.request, Nat.succ_le_succ_iff] using hprefix k
  have habs := (abs_le.mp (hd k)).2
  rw [hp, show prefixMass P.request x k = _ from uniform_prefix hn P k] at habs
  have hmin : (min k (3*n) : ℚ) ≤ k := by exact_mod_cast min_le_left k (3*n)
  linarith

end MMS.Rounding
