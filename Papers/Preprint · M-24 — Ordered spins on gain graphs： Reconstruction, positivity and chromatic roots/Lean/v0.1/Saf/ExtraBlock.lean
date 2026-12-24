import Saf.ComponentIndependence

open scoped BigOperators
open Polynomial

namespace Saf.Scalar

/-- At p−1, the binomial coefficient agrees modulo p with the
falling-factorial value at −1 in every degree below p. -/
theorem choose_at_prime_pred (p k : ℕ) (hp : p.Prime) (hk : k < p) :
    (((p-1).choose k : ℕ) : ZMod p) = (-1 : ZMod p)^k := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hDesc (k : ℕ) (hk : k < p) :
      (((p-1).descFactorial k : ℕ) : ZMod p) = (-1 : ZMod p)^k*(k.factorial : ZMod p) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ,Nat.cast_mul,ih (by omega),pow_succ,Nat.factorial_succ,Nat.cast_mul]
      have h : ((p-1-k:ℕ):ZMod p) = -((k:ZMod p)+1) := by
        rw [Nat.cast_sub (by omega),Nat.cast_sub hp.one_le,ZMod.natCast_self,Nat.cast_one]
        ring
      rw [h]
      push_cast
      ring
  have hF : (k.factorial : ZMod p) ≠ 0 := by
    intro h
    have hh := congrArg ZMod.val h
    rw [ZMod.val_natCast,ZMod.val_zero] at hh
    exact (Nat.not_le_of_gt hk) (hp.dvd_factorial.mp (Nat.dvd_of_mod_eq_zero hh))
  have h := hDesc k hk
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_comm ((k.factorial:ℕ):ZMod p)] at h
  exact mul_right_cancel₀ hF h

theorem strict_order_count_prime_pred {P : Type*} [Fintype P] [PartialOrder P]
    (p : ℕ) (hp : p.Prime) (hSize : Fintype.card P < p) :
    (OrderPolynomial.mapCount (P := P) true (p-1) : ZMod p) =
      (-1 : ZMod p)^Fintype.card P := by
  classical
  have hBin (k : ℕ) : (OrderPolynomial.binomial k).eval (-1) = (-1 : ℚ)^k := by
    rw [OrderPolynomial.binomial_reflection]
    rw [show (1:ℚ)+k-1 = (k:ℚ) by ring,OrderPolynomial.binomial_eval_nat,Nat.choose_self]
    simp
  have hOne : OrderPolynomial.mapCount (P := P) false 1 = 1 := by
    unfold OrderPolynomial.mapCount
    letI : Unique (OrderPolynomial.Maps P false 1) :=
      ⟨⟨fun _ => 0,fun _ _ _ => le_rfl⟩,fun f =>
        Subtype.ext (funext (fun x => Subsingleton.elim _ _))⟩
    exact Nat.card_unique
  have hZ :
      (∑ k : Fin (Fintype.card P+1), (-1:ℤ)^k.val*(OrderPolynomial.ontoCount (P := P) true k.val:ℤ)) =
        (-1:ℤ)^Fintype.card P := by
    have h := OrderPolynomial.strict_reciprocity (P := P) 1
    rw [show (1:ℚ) = ((1:ℕ):ℚ) from rfl,OrderPolynomial.eval_nat,hOne] at h
    simp only [OrderPolynomial.polynomial,eval_finset_sum,eval_mul,eval_C,hBin,
      Nat.cast_one,mul_one] at h
    exact_mod_cast (by simpa [mul_comm] using h :
      (∑ k : Fin (Fintype.card P+1), (-1:ℚ)^k.val*(OrderPolynomial.ontoCount (P := P) true k.val:ℚ)) =
        (-1:ℚ)^Fintype.card P)
  rw [OrderPolynomial.count_by_occupied_levels]
  push_cast
  have he (k : Fin (Fintype.card P+1)) : (((p-1).choose k.val : ℕ) : ZMod p) =
      (-1:ZMod p)^k.val := choose_at_prime_pred p k.val hp (by have := k.isLt; omega)
  simp_rw [he]
  have hv := congrArg (fun a : ℤ => (a : ZMod p)) hZ
  push_cast at hv
  exact hv

variable {V E G : Type*} [Fintype V] [Fintype E] [Group G] [Fintype G]

def RowReach (D : RankedDigraph V E G) (x y : V) :=
  Relation.ReflTransGen (selectedEdge D.digraph Set.univ) x y

private theorem strict_along_reach {D : RankedDigraph V E G}
    {Q : Type*} [Preorder Q] (f : V → Q)
    (h : ∀ e, f (D.digraph.tail e) < f (D.digraph.head e)) {x y : V} (hxy : RowReach D x y) :
    f x ≤ f y ∧ (x = y ∨ f x < f y) := by
  induction hxy with
  | refl => exact ⟨le_rfl,Or.inl rfl⟩
  | tail _ h' ih =>
    obtain ⟨e,_,rfl,rfl⟩ := h'
    have hh := lt_of_le_of_lt ih.1 (h e)
    exact ⟨hh.le,Or.inr hh⟩

def rowReachOrder (D : RankedDigraph V E G) : PartialOrder V where
  le := RowReach D
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm x y hxy hyx := by
    rcases (strict_along_reach D.rank D.increases hxy).2 with h | h
    · exact h
    · exact (h.not_ge (strict_along_reach D.rank D.increases hyx).1).elim

/-- An increasing row assignment is a strict order map of the
reachability poset, and the sheets are independent free choices. -/
noncomputable def rowEncodingOrderEquiv (D : RankedDigraph V E G) (L : ℕ) :
    letI := rowReachOrder D
    RowEncoding D.digraph L ≃ OrderPolynomial.Maps V true L × (V → G) := by
  letI := rowReachOrder D
  refine ⟨fun f => (⟨f.row,?_⟩,f.sheet),
    fun f => ⟨f.1.val,f.2,?_⟩,?_ ,?_⟩
  · intro x y he
    rcases (strict_along_reach f.row f.forward he.le).2 with rfl | h
    · exact (lt_irrefl _ he).elim
    · exact h
  · intro e
    have hk : D.digraph.tail e < D.digraph.head e := by
      apply lt_of_le_of_ne
      · exact Relation.ReflTransGen.single ⟨e,Set.mem_univ _,rfl,rfl⟩
      · exact fun he => (D.increases e).ne (congrArg D.rank he)
    exact f.1.property hk
  · intro f
    cases f
    rfl
  · rintro ⟨⟨f,hf⟩,g⟩
    rfl

/-- The extra block on p−1 rows contributes the unit (−|G|)^|V|
to the constant term of each nontrivial component. -/
theorem extra_block_value (D : RankedDigraph V E G) (p : ℕ) (hp : p.Prime)
    (hV : Fintype.card V < p) (hG : Fintype.card G < p) :
    MvPolynomial.eval (fun _ => (1:ZMod p)) (componentPolynomial D.digraph (p-1) p) =
      (-(Fintype.card G : ZMod p))^Fintype.card V ∧
      (-(Fintype.card G : ZMod p))^Fintype.card V ≠ 0 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI := rowReachOrder D
  have hc : Fintype.card (RowEncoding D.digraph (p-1)) =
      OrderPolynomial.mapCount (P := V) true (p-1)*Fintype.card G^Fintype.card V := by
    rw [Fintype.card_congr (rowEncodingOrderEquiv D (p-1)),Fintype.card_prod,Fintype.card_fun,
      OrderPolynomial.mapCount,Nat.card_eq_fintype_card]
  constructor
  · unfold componentPolynomial
    simp only [map_sum,MvPolynomial.eval_monomial,one_pow,Finset.prod_const_one,mul_one]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,hc,Nat.cast_mul,Nat.cast_pow]
    rw [strict_order_count_prime_pred p hp hV,neg_eq_neg_one_mul,mul_pow]
  · have hGpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨(1:G)⟩
    have he : (Fintype.card G : ZMod p) ≠ 0 := by
      intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast,ZMod.val_zero,Nat.mod_eq_of_lt hG] at hv
      omega
    exact pow_ne_zero _ (neg_ne_zero.mpr he)

end Saf.Scalar
