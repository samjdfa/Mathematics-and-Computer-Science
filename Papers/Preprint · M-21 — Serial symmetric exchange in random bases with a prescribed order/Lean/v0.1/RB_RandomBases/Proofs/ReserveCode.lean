import RB_RandomBases.Proofs.Exponent
import RB_RandomBases.Proofs.Projection

/-! The deterministic survivor reduction in the intersecting reserve construction. -/
namespace BasisExchange.RB

open Fintype
open scoped BigOperators Classical

variable {I K : Type} [Fintype I] [Field K] [Fintype K]

abbrev ObstructingPair (I K : Type) [Field K] :=
  {p : Rows I K × Rows I K // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ ∀ i, p.1 i = 0 ∨ p.2 i = 0}

def rowEval (z : Rows I K) : Rows I K →ₗ[K] K :=
  ∑ i, z i • LinearMap.proj i

theorem rowEval_apply (z v : Rows I K) : rowEval z v = ∑ i, z i * v i := by
  simp [rowEval, LinearMap.sum_apply, smul_eq_mul]

def pairEval (p : ObstructingPair I K) : Rows I K →ₗ[K] K × K :=
  (rowEval p.val.1).prod (rowEval p.val.2)

theorem pairEval_surjective (p : ObstructingPair I K) :
    Function.Surjective (pairEval p) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, p.val.1 i ≠ 0 := by
    by_contra! h
    exact p.property.1 (funext h)
  obtain ⟨j,hj⟩ : ∃ j, p.val.2 j ≠ 0 := by
    by_contra! h
    exact p.property.2.1 (funext h)
  have hi' := (p.property.2.2 i).resolve_left hi
  have hj' := (p.property.2.2 j).resolve_right hj
  have hij : i ≠ j := fun e => hi (e.symm ▸ hj')
  rintro ⟨a,b⟩
  let v : Rows I K := fun k =>
    (if k = i then a / p.val.1 i else 0) + (if k = j then b / p.val.2 j else 0)
  refine ⟨v, Prod.ext ?_ ?_⟩
  · change rowEval p.val.1 v = a
    simp [rowEval_apply, v, mul_add, Finset.sum_add_distrib, mul_ite, hi, hj', div_eq_mul_inv,
      mul_assoc, mul_comm, mul_left_comm]
  · change rowEval p.val.2 v = b
    simp [rowEval_apply, v, mul_add, Finset.sum_add_distrib, mul_ite, hj, hi', div_eq_mul_inv,
      mul_assoc, mul_comm, mul_left_comm]

def SurvivesRow (v : Rows I K) (p : ObstructingPair I K) : Prop :=
  rowEval p.val.1 v = 0 ∨ rowEval p.val.2 v = 0

/-- Equal-size fibers of a surjective linear map, as a direct
decomposition into a chosen representative and a kernel vector. -/
noncomputable def affineFibers {U W : Type} [AddCommGroup U] [Module K U]
    [AddCommGroup W] [Module K W] (L : U →ₗ[K] W) (onto : Function.Surjective L)
    (P : W → Prop) : {u : U // P (L u)} ≃ {v : W // P v} × LinearMap.ker L := by
  let s (w : W) := (onto w).choose
  have hs (w : W) : L (s w) = w := (onto w).choose_spec
  refine
    { toFun := fun u => (⟨L u.val,u.property⟩, ⟨u.val - s (L u.val), by
        change L (u.val - s (L u.val)) = 0
        simp [map_sub,hs]⟩)
      invFun := fun p => ⟨s p.1.val + p.2.val, by
        have hz : L p.2.val = 0 := p.2.property
        simpa [map_add,hs,hz] using p.1.property⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro u
    apply Subtype.ext
    change s (L u.val) + (u.val - s (L u.val)) = u.val
    abel
  · rintro ⟨v,w⟩
    have hw : L w.val = 0 := w.property
    have he : L (s v.val + w.val) = v.val := by simp [map_add, hs, hw]
    apply Prod.ext (Subtype.ext he)
    apply Subtype.ext
    change s v.val + w.val - s (L (s v.val + w.val)) = w.val
    rw [he]
    abel

private theorem cell_card_le :
    card {x : K × K // x.1 = 0 ∨ x.2 = 0} ≤ 2 * card K - 1 := by
  let f : {x : K × K // x.1 = 0 ∨ x.2 = 0} →
    {p : Rows Unit K × Rows Unit K // ∀ i, p.1 i = 0 ∨ p.2 i = 0} :=
    fun x => ⟨(fun _ => x.val.1, fun _ => x.val.2), fun _ => x.property⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun t => t.val.1 ()) he
    · exact congrArg (fun t => t.val.2 ()) he
  exact (card_le_of_injective f hf).trans (by simpa using disjoint_pairs_card (I := Unit) (K := K))

theorem surviving_row_count (p : ObstructingPair I K) :
    (card {v : Rows I K // SurvivesRow v p} : ℝ) ≤
      rho (card K) * card (Rows I K) := by
  let L := pairEval p
  have hb := card_congr (affineFibers L (pairEval_surjective p) (fun z => z.1 = 0 ∨ z.2 = 0))
  change card {v : Rows I K // SurvivesRow v p} = _ at hb
  have ha := card_congr (affineFibers L (pairEval_surjective p) (fun _ => True))
  have ht : card {v : Rows I K // True} = card (Rows I K) :=
    card_congr ⟨Subtype.val, fun v => ⟨v,trivial⟩, fun _ => Subtype.ext rfl, fun _ => rfl⟩
  have ht' : card {v : K × K // True} = card (K × K) :=
    card_congr ⟨Subtype.val, fun v => ⟨v,trivial⟩, fun _ => Subtype.ext rfl, fun _ => rfl⟩
  rw [card_prod, ht, ht', card_prod] at ha
  rw [card_prod] at hb
  have hq : 0 < (card K : ℝ) := by exact_mod_cast card_pos (α := K)
  have hq' : 1 ≤ 2 * card K := by have : 0 < card K := card_pos; omega
  have hle := Nat.cast_le (α := ℝ) |>.mpr
    (hb.le.trans (Nat.mul_le_mul_right _ (cell_card_le (K := K))))
  simp only [Nat.cast_mul, Nat.cast_sub hq', Nat.cast_one, Nat.cast_ofNat] at hle
  calc
    _ ≤ (2 * (card K : ℝ) - 1) * card (LinearMap.ker L) := hle
    _ = rho (card K) * card (Rows I K) := by
      have he := congrArg (fun n : ℕ => (n : ℝ)) ha
      simp only [Nat.cast_mul] at he
      rw [he, rho]
      field_simp [hq.ne'] <;> ring

theorem reducing_row (S : Finset (ObstructingPair I K)) :
    ∃ v : Rows I K, ((S.filter (SurvivesRow v)).card : ℝ) ≤ rho (card K) * S.card := by
  classical
  have hsum :
      (∑ v : Rows I K, ((S.filter (SurvivesRow v)).card : ℝ)) ≤
        (card (Rows I K) : ℝ) * (rho (card K) * S.card) := by
    calc
      _ = ∑ p ∈ S, (card {v : Rows I K // SurvivesRow v p} : ℝ) := by
        simp only [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        exact Finset.sum_comm
      _ ≤ ∑ _p ∈ S, rho (card K) * card (Rows I K) :=
        Finset.sum_le_sum fun p _ => surviving_row_count p
      _ = _ := by simp [mul_comm, mul_left_comm, mul_assoc]
  by_contra! h
  have hn : (Finset.univ : Finset (Rows I K)).Nonempty := Finset.univ_nonempty
  have hlt := Finset.sum_lt_sum_of_nonempty hn (fun v _ => h v)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  exact (not_lt_of_ge hsum) hlt

def survivors (S : Finset (ObstructingPair I K)) (rows : List (Rows I K)) :
    Finset (ObstructingPair I K) := by
  classical
  exact S.filter fun p => ∀ v ∈ rows, SurvivesRow v p

theorem choose_reserve_rows (S : Finset (ObstructingPair I K)) (k : ℕ) :
    ∃ rows : List (Rows I K), rows.length = k ∧
      ((survivors S rows).card : ℝ) ≤ rho (card K)^k * S.card := by
  classical
  have hρ := (rho_range (q := (card K : ℝ)) (by exact_mod_cast (one_lt_card (α := K)))).1
  induction k with
  | zero => exact ⟨[], rfl, by simp [survivors]⟩
  | succ k ih =>
    obtain ⟨rows, hlen, hs⟩ := ih
    obtain ⟨v,hv⟩ := reducing_row (survivors S rows)
    refine ⟨v :: rows, by simp [hlen], ?_⟩
    have he : survivors S (v :: rows) = (survivors S rows).filter (SurvivesRow v) := by
      ext p
      simp [survivors, and_comm, and_left_comm, and_assoc]
    rw [he, pow_succ']
    exact hv.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs hρ)

theorem reserve_cover_of_bound (hd : 0 < card I) (rows : List (Rows I K))
    (hred : ((survivors Finset.univ rows).card : ℝ) ≤
      rho (card K)^(4 * card I) * card (ObstructingPair I K)) :
    ∀ p : ObstructingPair I K, ∃ v ∈ rows, rowEval p.val.1 v ≠ 0 ∧ rowEval p.val.2 v ≠ 0 := by
  classical
  let S : Finset (ObstructingPair I K) := Finset.univ
  have hred' : ((survivors S rows).card : ℝ) ≤ rho (card K)^(4 * card I) * S.card := by
    simpa [S] using hred
  have hcard : S.card ≤ (2 * card K - 1)^card I := by
    rw [show S.card = card (ObstructingPair I K) from Finset.card_univ]
    let j (p : ObstructingPair I K) :
        {q : Rows I K × Rows I K // ∀ i, q.1 i = 0 ∨ q.2 i = 0} :=
      ⟨p.val,p.property.2.2⟩
    exact (card_le_of_injective j (fun _ _ h => Subtype.ext (congrArg Subtype.val h))).trans
      disjoint_pairs_card
  have hq : 2 ≤ (card K : ℝ) := by exact_mod_cast (one_lt_card (α := K))
  have hn : 0 < (card K : ℝ) := by linarith
  have hρ := (rho_range hq).1
  have hi : 1 ≤ 2 * card K := by have : 0 < card K := card_pos; omega
  have hreal := Nat.cast_le (α := ℝ) |>.mpr hcard
  simp only [Nat.cast_pow, Nat.cast_sub hi, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hreal
  have hgap : rho (card K)^4 * (2 * (card K : ℝ)-1) < 1 := by
    rw [rho, div_pow, div_mul_eq_mul_div, div_lt_iff₀ (pow_pos (sq_pos_of_pos hn) 4)]
    convert reserve_gap hq using 1 <;> ring
  have hsmall : ((survivors S rows).card : ℝ) < 1 := calc
    _ ≤ rho (card K)^(4 * card I) * S.card := hred'
    _ ≤ rho (card K)^(4 * card I) * (2 * (card K : ℝ)-1)^card I :=
      mul_le_mul_of_nonneg_left hreal (pow_nonneg hρ _)
    _ = (rho (card K)^4 * (2 * (card K : ℝ)-1))^card I := by rw [pow_mul, mul_pow]
    _ < 1 := pow_lt_one₀ (by positivity) hgap hd.ne'
  intro p
  by_contra! hp
  have hm : p ∈ survivors S rows := by
    simp only [survivors, Finset.mem_filter, S, Finset.mem_univ, true_and]
    intro v hv
    exact not_and_or.mp (hp v hv)
  have hp' : (1 : ℝ) ≤ (survivors S rows).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨p,hm⟩
  linarith

theorem reserve_rows (hd : 0 < card I) :
    ∃ rows : List (Rows I K), rows.length = 4 * card I ∧
      ∀ p : ObstructingPair I K, ∃ v ∈ rows, rowEval p.val.1 v ≠ 0 ∧ rowEval p.val.2 v ≠ 0 := by
  obtain ⟨rows,hlen,hred⟩ := choose_reserve_rows (K := K) (I := I) Finset.univ (4 * card I)
  exact ⟨rows,hlen,reserve_cover_of_bound hd rows (by simpa using hred)⟩

/-- Syndrome map for the systematic parity-check matrix `[I | V]`. -/
def reserveCheck {J : Type} (V : J → Rows I K) :
    Rows (J ⊕ I) K →ₗ[K] Rows J K :=
  LinearMap.pi fun j =>
    LinearMap.proj (Sum.inl j) + (rowEval (V j)).comp
      (LinearMap.pi fun i => LinearMap.proj (Sum.inr i))

theorem reserveCheck_apply {J : Type} (V : J → Rows I K)
    (a : Rows (J ⊕ I) K) (j : J) :
    reserveCheck V a j = a (.inl j) + rowEval (V j) (fun i => a (.inr i)) := rfl

private theorem free_nonzero {J : Type} {V : J → Rows I K} {a : Rows (J ⊕ I) K}
    (ha : reserveCheck V a = 0) (hna : a ≠ 0) :
    (fun i : I => a (.inr i)) ≠ 0 := by
  intro hz
  apply hna
  funext i
  rcases i with j | j
  · have he := congrFun ha j
    rw [reserveCheck_apply, hz, map_zero, add_zero] at he
    exact he
  · exact congrFun hz j

/-- If each disjoint pair of nonzero free rows survives some row of V
with both evaluations nonzero, the kernel is intersecting. -/
theorem reserveCheck_intersecting {J : Type} (V : J → Rows I K)
    (hV : ∀ p : ObstructingPair I K,
      ∃ j, rowEval p.val.1 (V j) ≠ 0 ∧ rowEval p.val.2 (V j) ≠ 0) :
    Intersecting (reserveCheck V) := by
  intro a b ha hb hna hnb
  by_contra! hbad
  let p : ObstructingPair I K :=
    ⟨(fun i => a (.inr i),fun i => b (.inr i)), free_nonzero ha hna,
      free_nonzero hb hnb, fun i => or_iff_not_imp_left.mpr (hbad (.inr i))⟩
  obtain ⟨j,hj,hj'⟩ := hV p
  have symmetry (v w : Rows I K) : rowEval v w = rowEval w v := by
    simp only [rowEval_apply, mul_comm]
  have ha' := congrFun ha j
  have hb' := congrFun hb j
  rw [reserveCheck_apply, symmetry] at ha' hb'
  have hn₁ : a (.inl j) ≠ 0 := by
    intro h
    exact hj (by simpa only [h, zero_add, Pi.zero_apply] using ha')
  have hn₂ : b (.inl j) ≠ 0 := by
    intro h
    exact hj' (by simpa only [h, zero_add, Pi.zero_apply] using hb')
  exact hn₂ (hbad (.inl j) hn₁)

/-- Existence of the systematic reserve with four check rows per free coordinate. -/
theorem systematic_reserve (hd : 0 < card I) :
    ∃ V : Fin (4 * card I) → Rows I K, Intersecting (reserveCheck V) := by
  obtain ⟨rows, hlen, hrows⟩ := reserve_rows (K := K) hd
  let V : Fin (4 * card I) → Rows I K := fun i => rows.get (Fin.cast hlen.symm i)
  refine ⟨V, reserveCheck_intersecting V ?_⟩
  intro p
  obtain ⟨v,hv,ha,hb⟩ := hrows p
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hv
  refine ⟨Fin.cast hlen i, ?_, ?_⟩
  · simpa [V,hi] using ha
  · simpa [V,hi] using hb

end BasisExchange.RB
