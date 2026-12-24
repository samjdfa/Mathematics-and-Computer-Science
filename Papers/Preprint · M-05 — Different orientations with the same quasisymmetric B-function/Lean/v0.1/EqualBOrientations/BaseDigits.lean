import EqualBOrientations.MatchingContraction

namespace EqualBOrientations

open Finset
open scoped BigOperators

/-- If fewer than B monomials are counted, there are no carries in
their base-B sum. The proof bounds the entire lower-degree part, and
collects every higher-degree term into a multiple of B^(k+1). -/
theorem monomial_count_base_digit {I : Type*} [Fintype I] (degree : I → ℕ)
    {B : ℕ} (hB : 1 < B) (hcard : Fintype.card I < B) (k : ℕ) :
    ((∑ i, B ^ degree i) / B ^ k) % B =
      ((univ : Finset I).filter fun i => degree i = k).card := by
  classical
  let lo := ((univ : Finset I).filter fun i => degree i < k)
  let mid := ((univ : Finset I).filter fun i => degree i = k)
  let hi := ((univ : Finset I).filter fun i => k < degree i)
  let H := ∑ i ∈ hi, B ^ (degree i - (k+1))
  have hpos : 0 < B ^ k := pow_pos (by omega) _
  have hm : mid.card < B := (card_le_card (filter_subset _ _)).trans_lt hcard
  have hlow : (∑ i ∈ lo, B ^ degree i) < B ^ k := by
    cases k with
    | zero => simp [lo]
    | succ k =>
        calc
          _ ≤ ∑ _ ∈ lo, B ^ k := by
            apply sum_le_sum
            intro i hi
            have hk : degree i ≤ k := Nat.le_of_lt_succ (mem_filter.mp hi).2
            exact pow_le_pow_right₀ hB.le hk
          _ = lo.card * B ^ k := by simp [nsmul_eq_mul]
          _ < B ^ (k+1) := by
            rw [pow_succ, mul_comm]
            have hc : lo.card < B := (card_le_card (filter_subset _ _)).trans_lt hcard
            exact Nat.mul_lt_mul_of_pos_right hc (pow_pos (by omega) _)
  have hsum :
      (∑ i, B ^ degree i) = (∑ i ∈ lo, B ^ degree i) + B ^ k * (mid.card + B * H) := by
    have hsplit (i : I) :
        B ^ degree i =
          (if degree i < k then B ^ degree i else 0) +
          (if degree i = k then B ^ k else 0) +
          (if k < degree i then B ^ (k+1) * B ^ (degree i - (k+1)) else 0) := by
      rcases lt_trichotomy (degree i) k with h | h | h
      · simp [h, h.ne, h.not_gt]
      · simp [h]
      · have he : k+1 + (degree i - (k+1)) = degree i := by omega
        simp [h, h.ne', h.not_gt, ← pow_add, he]
    simp_rw [hsplit, sum_add_distrib, ← sum_filter]
    change (∑ i ∈ lo, B ^ degree i) + (∑ _ ∈ mid, B^k) +
        (∑ i ∈ hi, B^(k+1) * B ^ (degree i - (k+1))) = _
    rw [← mul_sum, pow_succ]
    simp only [sum_const, nsmul_eq_mul, H]
    ring
  rw [hsum, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlow, zero_add]
  simpa only [Nat.add_mul_mod_self_left] using Nat.mod_eq_of_lt hm

theorem interval_base_partition {V : Type*} [Fintype V]
    (arc : V → V → Bool) (B : ℕ) :
    colorPartition arc (fun c d => B ^ q4Interval c d) (fun _ _ => 1) =
      ∑ f : V → Fin 4, B ^ q4ColorDegree arc f := by
  classical
  have hp (s : Finset V) (e : V → ℕ) : ∏ i ∈ s, B ^ e i = B ^ ∑ i ∈ s, e i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [prod_insert hx, sum_insert hx, ih, pow_add]
  unfold colorPartition q4ColorDegree
  simp only [prod_const_one, one_mul]
  apply sum_congr rfl
  intro f _
  simp_rw [show ∀ x y : V, (if arc x y then B ^ q4Interval (f x) (f y) else 1) =
    B ^ (if arc x y then q4Interval (f x) (f y) else 0) from by
      intro x y; cases arc x y <;> simp]
  simp only [hp]

/-- The exact extraction formula used for both numerical Q₄ rows of
the manuscript's table, for every coefficient of either gadget. -/
theorem q4_gadget_base_digit (d : Bool) (k : ℕ) :
    (colorPartition (gadgetArc d) q4IntervalWeight (fun _ _ => 1)).coeff k =
      (colorPartition (gadgetArc d)
        (fun c t => (2^43 : ℕ) ^ q4Interval c t) (fun _ _ => 1) / ((2^43 : ℕ) ^ k)) % (2^43) := by
  classical
  rw [q4_partition_coeff_is_count, interval_base_partition]
  rw [monomial_count_base_digit (q4ColorDegree (gadgetArc d)) (by norm_num)]
  · rw [card_eq_sum_ones, sum_filter]
  · have h : Fintype.card (GadgetVertex → Fin 4) = 4^21 := by
      simp [Fintype.card_fun, gadget_card]
    rw [h]
    norm_num

end EqualBOrientations
