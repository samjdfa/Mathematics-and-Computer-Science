import RB_RandomBases.Proofs.GreedyPrefixes
import RB_RandomBases.Proofs.OrderedBasisInterpretation
import RB_RandomBases.Proofs.AllRunBudget

namespace BasisExchange.RB

open Set Filter
open scoped BigOperators Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] {n : ℕ}

theorem uniformProbability_indexed_union
    {Ω I : Type*} [Fintype Ω] [Fintype I] (E : I → Ω → Prop) :
    uniformProbability Ω (fun x => ∃ i, E i x) ≤ ∑ i, uniformProbability Ω (E i) := by
  simp_rw [uniformProbability_filter,← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast calc
    (((Finset.univ : Finset Ω).filter (fun x => ∃ i, E i x)).card) =
        ((Finset.univ : Finset I).biUnion (fun i => (Finset.univ : Finset Ω).filter (E i))).card := by
      congr 1
      ext x
      simp
    _ ≤ _ := Finset.card_biUnion_le

/-- A uniform change of the prescribed row order simultaneously
reindexes the two paired matrices. -/
def permuteRows (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Sample n K) := by
  let R (σ : Equiv.Perm (Fin n)) (P : Sample n K) : Sample n K :=
    ⟨(fun i j => P.val.1 (σ i) j,fun i j => P.val.2 (σ i) j),by
      ext i j
      have hp := congrFun (congrFun P.property (σ i)) (σ j)
      simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,σ.injective.eq_iff] using hp⟩
  exact ⟨R σ,R σ.symm,fun P => Subtype.ext (Prod.ext (by ext i j; simp [R]) (by ext i j; simp [R])),
    fun P => Subtype.ext (Prod.ext (by ext i j; simp [R]) (by ext i j; simp [R]))⟩

/-- Extend a list of distinct row labels by an arbitrary enumeration of
its complement. The resulting order begins with that exact list. -/
def extendRowOrder {l : ℕ} (a : Fin l ↪ Fin n) : Equiv.Perm (Fin n) := by
  have h : l ≤ n := by simpa using Fintype.card_le_of_injective a a.injective
  let Z := {i : Fin n // i ∉ range a}
  have hc : Fintype.card Z = n-l := by
    have ht := Fintype.card_congr (Equiv.sumCompl (fun i : Fin n => i ∈ range a))
    let e : Fin l ≃ ↥(range a) := Equiv.ofInjective _ a.injective
    rw [Fintype.card_sum,← Fintype.card_congr e,Fintype.card_fin,Fintype.card_fin] at ht
    exact Nat.eq_sub_of_add_eq ht
  let e := (Fintype.equivFinOfCardEq hc).symm
  let J := (rowPrefixEquiv h).symm
  let L : Fin l ⊕ Fin (n-l) ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective _ a.injective) e).trans (Equiv.sumCompl _)
  exact J.trans L

theorem extendRowOrder_prefix {l : ℕ} (a : Fin l ↪ Fin n) (h : l ≤ n) (i : Fin l) :
    extendRowOrder a (prefixIndex h i) = a i := by
  unfold extendRowOrder
  change (Equiv.sumCompl _)
    ((Equiv.sumCongr _ _) ((rowPrefixEquiv _).symm (rowPrefixEquiv _ (Sum.inl i)))) = _
  simp

def orderedDemandFails {l : ℕ} (a : Fin l ↪ Fin n) (P : Sample n K) : Prop :=
  greedyPrefix (permuteRows (extendRowOrder a) P) l [] = none

theorem ordered_demand_failure (P₀ : Sample n K) {l : ℕ} (hl : l ≤ n) (a : Fin l ↪ Fin n) :
    uniformProbability (Sample n K) (orderedDemandFails a) ≤ 4*(3/4 : ℝ)^(n-l+1) := by
  have h := (random_greedy_prefix_failure P₀ (r := n-l) (by omega)).2
  have hq : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have hρ := rho_range hq
  have hR : rho (Fintype.card K)^(n-l+1)/(1-rho (Fintype.card K)) ≤ 4*(3/4 : ℝ)^(n-l+1) := by
    rw [div_le_iff₀ (by linarith [hρ.2])]
    have hPow := pow_le_pow_left₀ hρ.1 hρ.2 (n-l+1)
    have hC := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 4*(1-rho (Fintype.card K)) by linarith [hρ.2])
      (by positivity : 0 ≤ (3/4 : ℝ)^(n-l+1))
    nlinarith only [hPow,hC]
  unfold orderedDemandFails
  rw [uniformProbability_equiv]
  simpa only [Nat.sub_sub_self hl] using h.trans hR

theorem ordered_demand_success {l : ℕ} {a : Fin l ↪ Fin n} {P : Sample n K}
    (h : ¬ orderedDemandFails a P) :
    ∃ C, C.length = l ∧ LegalMatrixPrefix (permuteRows (extendRowOrder a) P) C := by
  cases hC : greedyPrefix (permuteRows (extendRowOrder a) P) l [] with
  | none => exact (h hC).elim
  | some C =>
    obtain ⟨hPath,hLen⟩ := greedyPrefix_correct ActualPrefix.start hC
    exact ⟨C,by simpa using hLen,hPath.legal⟩

/-- The union bound for all distinct ordered requests of one length.
The count is bounded by all maps, including the noninjective ones. -/
theorem all_ordered_demands_failure (P₀ : Sample n K) {l : ℕ} (hl : l ≤ n) :
    uniformProbability (Sample n K) (fun P => ∃ a : Fin l ↪ Fin n, orderedDemandFails a P) ≤
      4*(n : ℝ)^l*(3/4 : ℝ)^(n-l+1) := by
  let I := Fin l ↪ Fin n
  have hc : (Fintype.card I : ℝ) ≤ (n : ℝ)^l := by
    exact_mod_cast (Fintype.card_le_of_injective (fun a : I => (a : Fin l → Fin n))
      (fun a b h => Function.Embedding.ext fun i => congrFun h i)).trans_eq (by simp [Fintype.card_fun])
  apply (uniformProbability_indexed_union (fun a : I => orderedDemandFails a)).trans
  calc
    _ ≤ ∑ _ : I, 4*(3/4 : ℝ)^(n-l+1) := Finset.sum_le_sum (fun a _ => ordered_demand_failure P₀ hl a)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      nlinarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ (3/4 : ℝ)^(n-l+1) by positivity)]

/-- Arbitrarily many simultaneous requests can be presented by one
chosen ordering for each index. This is used with increasing orders
of subsets in the inherited-order result. -/
theorem selected_ordered_demands_failure {I : Type*} [Fintype I] (P₀ : Sample n K)
    {l : ℕ} (hl : l ≤ n) (a : I → Fin l ↪ Fin n) :
    uniformProbability (Sample n K) (fun P => ∃ i, orderedDemandFails (a i) P) ≤
      4*(Fintype.card I : ℝ)*(3/4 : ℝ)^(n-l+1) := by
  apply (uniformProbability_indexed_union (fun i => orderedDemandFails (a i))).trans
  apply (Finset.sum_le_sum fun i _ => ordered_demand_failure P₀ hl (a i)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring


def orderedRequestsUpTo (n l : ℕ) :=
  Σ j : Fin (l+1), (Fin j.val ↪ Fin n)

theorem all_short_ordered_demands_failure (P₀ : Sample n K) {l : ℕ} (hl : l ≤ n) (hn : 0 < n) :
    uniformProbability (Sample n K) (fun P => ∃ a : orderedRequestsUpTo n l,
      orderedDemandFails a.2 P) ≤
      (l+1 : ℝ)*4*(n : ℝ)^l*(3/4 : ℝ)^(n-l+1) := by
  let D := orderedRequestsUpTo n l
  let B := (4 : ℝ)*(n : ℝ)^l*(3/4 : ℝ)^(n-l+1)
  have hq : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hI (j : Fin (l+1)) : j.val ≤ l := by omega
  have hLocal (j : Fin (l+1)) :
      uniformProbability (Sample n K) (fun P => ∃ a : Fin j.val ↪ Fin n, orderedDemandFails a P) ≤ B := by
    apply (all_ordered_demands_failure P₀ ((hI j).trans hl)).trans
    unfold B
    have hP₁ : (n : ℝ)^j.val ≤ (n : ℝ)^l := pow_le_pow_right₀ hq (hI j)
    have hP₂ : (3/4 : ℝ)^(n-j.val+1) ≤ (3/4 : ℝ)^(n-l+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hP₁ (by norm_num)) hP₂ (by positivity) (by positivity)
  have he :
      (fun P : Sample n K => ∃ a : D, orderedDemandFails a.2 P) =
        (fun P => ∃ j : Fin (l+1), ∃ a : Fin j.val ↪ Fin n, orderedDemandFails a P) := by
    funext P
    exact propext ⟨fun ⟨a,ha⟩ => ⟨a.1,a.2,ha⟩,fun ⟨i,a,ha⟩ => ⟨⟨i,a⟩,ha⟩⟩
  rw [he]
  apply (uniformProbability_indexed_union (fun j P => ∃ a : Fin j.val ↪ Fin n, orderedDemandFails a P)).trans
  apply (Finset.sum_le_sum fun j _ => hLocal j).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,B]
  ring

def orderExponent : ℝ := Real.log (4/3)

theorem orderExponent_pos : 0 < orderExponent := Real.log_pos (by norm_num)

theorem short_order_factor_exp {n l : ℕ} {ε : ℝ} (hn : 1 < n)
    (hε : 0 < ε) (hεL : ε < orderExponent) (hl : l ≤ n)
    (hLength : (l : ℝ) ≤ (orderExponent-ε)*(n : ℝ)/Real.log n)
    (hLog : 2*orderExponent*(orderExponent-ε)/ε ≤ Real.log n) :
    (n : ℝ)^l*(3/4 : ℝ)^(n-l+1) ≤ Real.exp (-(ε/2)*(n : ℝ)) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn'
  have hL := orderExponent_pos
  have h₁ := (le_div_iff₀ hlog).mp hLength
  have h₂ : orderExponent*l ≤ ε/2*(n : ℝ) := by
    have h := (div_le_iff₀ hε).mp hLog
    have hL' : (orderExponent-ε)/(Real.log n) ≤ ε/(2*orderExponent) := by
      rw [div_le_div_iff₀ hlog (by positivity)]
      linarith
    have hL'' := mul_le_mul_of_nonneg_right hL' (show 0 ≤ (n : ℝ) by positivity)
    have heq : (orderExponent-ε)/(Real.log n)*(n : ℝ) =
        (orderExponent-ε)*(n : ℝ)/(Real.log n) := by ring
    rw [heq] at hL''
    have hFinal := mul_le_mul_of_nonneg_left (hLength.trans hL'') hL.le
    convert hFinal using 1
    field_simp [hL.ne']
    ring
  have hlog' : Real.log (3/4 : ℝ) = -orderExponent := by
    unfold orderExponent
    rw [← Real.log_inv]
    congr 1
    norm_num
  rw [← Real.exp_log (by positivity : 0 < (n : ℝ)),← Real.exp_log (by norm_num : 0 < (3/4 : ℝ)),
    ← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [hlog',Nat.cast_succ,Nat.cast_sub hl]
  nlinarith only [h₁,h₂,hL]

theorem all_short_ordered_demands_asymptotic (P₀ : ∀ n, Sample n K)
    (l : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) (hεL : ε < orderExponent)
    (hl : ∀ᶠ n in Filter.atTop, l n ≤ n)
    (hLen : ∀ᶠ n in Filter.atTop, (l n : ℝ) ≤ (orderExponent-ε)*(n : ℝ)/Real.log n) :
    Filter.Tendsto
      (fun n => uniformProbability (Sample n K) (fun P => ∃ a : orderedRequestsUpTo n (l n), orderedDemandFails a.2 P))
      Filter.atTop (𝓝 0) := by
  have hCast : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
  have hLog : ∀ᶠ n : ℕ in Filter.atTop, 2*orderExponent*(orderExponent-ε)/ε ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp hCast).eventually (eventually_ge_atTop _)
  have hSmall : Filter.Tendsto (fun n : ℕ => ((n : ℝ)+1)*4*Real.exp (-(ε/2)*(n : ℝ))) Filter.atTop (𝓝 0) := by
    have hε' : 0 < ε/2 := by positivity
    have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hScale : Filter.Tendsto (fun n : ℕ => ε/2*(n : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hε' hCast
    have hn := (h.comp hScale).const_mul (4/(ε/2))
    have he := (Real.tendsto_exp_atBot.comp hScale.neg_atTop_atBot).const_mul 4
    have hEq (n : ℕ) : ((n : ℝ)+1)*4*Real.exp (-(ε/2)*(n : ℝ)) =
        (4/(ε/2))*((ε/2*(n : ℝ))^1*Real.exp (-(ε/2*(n : ℝ))))+
          4*Real.exp (-(ε/2*(n : ℝ))) := by
      rw [pow_one,neg_mul]
      field_simp [hε.ne']
      ring
    simpa only [hEq,Function.comp_apply,mul_zero,zero_add] using hn.add he
  apply squeeze_zero' (Eventually.of_forall fun _ => by unfold uniformProbability; positivity) ?_ hSmall
  filter_upwards [hl,hLen,hLog,eventually_gt_atTop (1 : ℕ)] with n hn hL hlog h1
  apply (all_short_ordered_demands_failure (P₀ n) hn (by omega)).trans
  have hBound := short_order_factor_exp h1 hε hεL hn hL hlog
  have hM : (l n : ℝ)+1 ≤ (n : ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hn
  push_cast
  nlinarith only [mul_le_mul (mul_le_mul_of_nonneg_right hM (by norm_num : 0 ≤ (4 : ℝ))) hBound
    (by positivity : 0 ≤ (n : ℝ)^(l n)*(3/4 : ℝ)^(n-l n+1)) (by positivity : 0 ≤ ((n : ℝ)+1)*4)]

private def increasingRowDemand (S : Finset (Fin n)) : Fin S.card ↪ Fin n :=
  S.orderEmbOfFin rfl

def inheritedRequests (n m : ℕ) :=
  Σ j : Fin (m+1), ↥((Finset.univ : Finset (Fin n)).powersetCard j.val)

def inheritedDemandFails {m : ℕ} (S : inheritedRequests n m) (P : Sample n K) : Prop :=
  orderedDemandFails (increasingRowDemand S.2.val) P

private theorem small_subsets_generating_bound (n m : ℕ) (hm : m ≤ n) :
    (∑ j ∈ Finset.range (m+1), (n.choose j : ℝ)) ≤ 16^m*(17/16 : ℝ)^n := by
  have hP (j : ℕ) (hj : j ∈ Finset.range (m+1)) :
      (n.choose j : ℝ) ≤ 16^m*((n.choose j : ℝ)*(1/16 : ℝ)^j) := by
    have hj₁ : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : (16 : ℝ)^j ≤ 16^m := pow_le_pow_right₀ (by norm_num) hj₁
    calc
      _ = (16 : ℝ)^j*((n.choose j : ℝ)*(1/16 : ℝ)^j) := by
        rw [one_div,pow_inv,show (16 : ℝ)^j*((n.choose j : ℝ)*((16 : ℝ)^j)⁻¹) =
          (n.choose j : ℝ)*((16 : ℝ)^j*((16 : ℝ)^j)⁻¹) by ring, mul_inv_cancel₀ (by positivity),mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)
  apply (Finset.sum_le_sum hP).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)*(1/16 : ℝ)^j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
    _ = (1/16+1 : ℝ)^n := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro j _
      rw [one_pow,mul_one,mul_comm]
    _ = _ := by norm_num

theorem inherited_demands_failure (P₀ : Sample n K) {m : ℕ} (hm : m ≤ n) :
    uniformProbability (Sample n K) (fun P => ∃ S : inheritedRequests n m, inheritedDemandFails S P) ≤
      4*16^m*(17/16 : ℝ)^n*(3/4 : ℝ)^(n-m+1) := by
  let W := (4 : ℝ)*(3/4 : ℝ)^(n-m+1)
  apply (uniformProbability_indexed_union (inheritedDemandFails (n := n) (m := m))).trans
  have hS (S : inheritedRequests n m) :
      uniformProbability (Sample n K) (inheritedDemandFails S) ≤ W := by
    have he := (Finset.mem_powersetCard.mp S.2.property).2
    have hm' : S.2.val.card ≤ m := by omega
    have h := ordered_demand_failure P₀ (hm'.trans hm) (increasingRowDemand S.2.val)
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      (by norm_num))
  apply (Finset.sum_le_sum fun S _ => hS S).trans
  have hCount : (Fintype.card (inheritedRequests n m) : ℝ) =
      ∑ j ∈ Finset.range (m+1), (n.choose j : ℝ) := by
    rw [inheritedRequests,Fintype.card_sigma,Nat.cast_sum,Finset.sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp [Fintype.card_coe,Finset.card_powersetCard]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hCount]
  exact (mul_le_mul_of_nonneg_right (small_subsets_generating_bound n m hm) (by positivity : 0 ≤ W)).trans_eq
    (by dsimp [W]; ring)

theorem inherited_demands_asymptotic (P₀ : ∀ n, Sample n K) :
    Filter.Tendsto (fun n =>
      uniformProbability (Sample n K) (fun P => ∃ S : inheritedRequests n (n/16), inheritedDemandFails S P))
      Filter.atTop (𝓝 0) := by
  let q : ℝ := 16*(17/16)^16*(3/4)^15
  have hq : ‖q‖ < 1 := by norm_num [q,Real.norm_eq_abs]
  have hD : Filter.Tendsto (fun n : ℕ => n/16) Filter.atTop Filter.atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (16*b)] with n hn
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr (by omega)
  have hGeo := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp hD).const_mul (4*(17/16 : ℝ)^15)
  simp only [mul_zero] at hGeo
  apply squeeze_zero' (Eventually.of_forall fun _ => by unfold uniformProbability; positivity) ?_ hGeo
  refine Eventually.of_forall fun n => (inherited_demands_failure (P₀ n) (Nat.div_le_self n 16)).trans ?_
  let m := n/16
  let r := n%16
  have he : n = 16*m+r := by dsimp [m,r]; omega
  have he' : n-m+1 = 15*m+r+1 := by omega
  change (4 : ℝ)*16^m*(17/16)^n*(3/4)^(n-m+1) ≤ 4*(17/16)^15*q^m
  rw [he',show (17/16 : ℝ)^n = ((17/16 : ℝ)^16)^m*(17/16)^r by rw [← pow_mul,← pow_add,← he],
    pow_succ,pow_add,pow_mul]
  have hEq : (4 : ℝ)*16^m*(((17/16 : ℝ)^16)^m*(17/16)^r)*(((3/4 : ℝ)^15)^m*(3/4)^r*(3/4)) =
      4*((17/16 : ℝ)^r*(3/4)^(r+1))*q^m := by
    unfold q
    simp only [mul_pow,pow_succ]
    ring
  rw [hEq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hR : r ≤ 15 := by dsimp [r]; omega
  have hP := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 17/16) hR
  have hP' := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num : (3/4 : ℝ) ≤ 1) (r+1)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hP hP' (by positivity) (by positivity)) (by norm_num)).trans_eq (by ring)

end
end BasisExchange.RB
