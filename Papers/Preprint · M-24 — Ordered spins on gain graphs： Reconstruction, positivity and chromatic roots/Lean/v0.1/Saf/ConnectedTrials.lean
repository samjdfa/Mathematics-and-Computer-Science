import Saf.TrialTarget

open scoped BigOperators
open Polynomial

namespace Saf.Scalar

variable {J V E G : Type*} [Fintype J] [Fintype V] [Fintype E] [Group G] [Fintype G]
  {L : ℕ} (D : GainDigraph V E G)

def trialWeight (u : J → RowType L G → ℕ) (a : Anchors (TrialBase J L G)) : ℕ :=
  u (anchorsByBlock a).1 (pairType (anchorsByBlock a).2)

private def atBlock (j : J) : RowPoint L G ≃ {x : TrialBase J L G // x.block = j} where
  toFun x := ⟨⟨j,x⟩,rfl⟩
  invFun x := x.val.point
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨⟨k,x⟩,rfl⟩ := x
    rfl

/-- A connected component contributes exactly the sum of its
one-variable row specializations over the chosen trial blocks. -/
theorem connected_scalar_trials (R : Type*) [CommRing R] [Nonempty V]
    (hD : Connected D) (u : J → RowType L G → ℕ) :
    letI : DecidableLE (TrialBase J L G) := Classical.decRel _
    scalarPolynomial D trialAction R (trialWeight u) =
      ∑ j, rowSpecialization D R (u j) := by
  classical
  letI : DecidableLE (TrialBase J L G) := Classical.decRel _
  letI : DecidableLE (RowPoint L G) := Classical.decRel _
  let K := scalarKernel D (trialAction (J := J) (L := L) (G := G)) (R := R) (trialWeight u)
  have hZero (e : E) (x y : TrialBase J L G) (h : x.block ≠ y.block) : K e x y = 0 := by
    unfold K scalarKernel
    exact dif_neg (fun he => h ((trialBase_lt _ _).mp he).1)
  have hSplit := connected_trial_blocks D (R := Polynomial R) TrialBase.block K hD hZero
  change (∑ f : V → TrialBase J L G, ∏ e, K e (f (D.tail e)) (f (D.head e))) = _
  rw [hSplit]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← scalar_row_specialization D R (u j)]
  let f := Equiv.piCongrRight (fun _ : V => atBlock (L := L) (G := G) j)
  symm
  refine Fintype.sum_equiv f _ _ (fun a => Finset.prod_congr rfl (fun e _ => ?_))
  let x := a (D.tail e)
  let y := a (D.head e)
  have hEq : trialAction.act (⟨j,x⟩ : TrialBase J L G) (D.gain e) < ⟨j,y⟩ ↔
      (rowAction L).act x (D.gain e) < y := by
    rw [trialBase_lt]
    exact and_iff_right rfl
  change scalarKernel D (rowAction L) (u j ∘ pairType) e x y = K e ⟨j,x⟩ ⟨j,y⟩
  unfold scalarKernel K
  by_cases h : (rowAction L).act x (D.gain e) < y
  · rw [dif_pos h,dif_pos (hEq.mpr h)]
    rfl
  · rw [dif_neg h,dif_neg (fun hh => h (hEq.mp hh))]

/-- The polynomial recovered from interval weights equals the
formal substitution of X to the corresponding powers. -/
theorem row_specialization_eval (p : ℕ) (u : RowType L G → ℕ) :
    MvPolynomial.eval₂Hom (Polynomial.C : ZMod p →+* (ZMod p)[X])
      (fun a => Polynomial.X^(u a)) (componentPolynomial D L p) =
      rowSpecialization D (ZMod p) u := by
  classical
  letI : Fintype (RowType L G) := Fintype.ofFinite _
  unfold componentPolynomial rowSpecialization
  rw [map_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [MvPolynomial.eval₂Hom_monomial,map_one,one_mul]
  have hProd (s : Finset (RowType L G)) :
      (∏ a ∈ s, ((Polynomial.X:(ZMod p)[X])^(u a))^(f.monomial a)) =
        Polynomial.X^(∑ a ∈ s, u a*f.monomial a) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s h ih => rw [Finset.prod_insert h,Finset.sum_insert h,ih,pow_mul,pow_add]
  change (∏ a ∈ f.monomial.support, ((Polynomial.X:(ZMod p)[X])^(u a))^(f.monomial a)) = _
  rw [hProd]
  congr 1
  have hAll : (∑ a ∈ f.monomial.support, u a*f.monomial a) = ∑ a, u a*f.monomial a := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    rw [Finsupp.notMem_support_iff.mp ha,mul_zero]
  rw [hAll]
  simp_rw [f.monomial_apply,Finset.card_eq_sum_ones,Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.sum_eq_single (f.arcType e)]
  · simp
  · intro a _ ha
    simp [ha.symm]
  · simp

/-- Assigning weight zero to the extra block makes its entire
contribution precisely the nonzero normalization constant. -/
theorem extra_block_specialization (A : RankedDigraph V E G) (p : ℕ)
    (hp : p.Prime) (hV : Fintype.card V < p) (hG : Fintype.card G < p) :
    rowSpecialization (L := p-1) A.digraph (ZMod p) (fun _ => 0) =
      Polynomial.C ((-(Fintype.card G : ZMod p))^Fintype.card V) := by
  have he := row_specialization_eval (L := p-1) A.digraph p (fun _ => 0)
  simp only [pow_zero] at he
  rw [← he,← (extra_block_value A p hp hV hG).1]
  have heq : MvPolynomial.eval₂Hom (Polynomial.C : ZMod p →+* (ZMod p)[X]) (fun _ : RowType (p-1) G => 1) =
      Polynomial.C.comp (MvPolynomial.eval (fun _ : RowType (p-1) G => (1:ZMod p))) := by
    ext <;> simp
  rw [heq,RingHom.comp_apply]

end Saf.Scalar
