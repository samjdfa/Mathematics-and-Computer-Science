import Saf.TrialCollision
import Saf.ConnectedTrials

open scoped BigOperators
open Polynomial

namespace Saf.Scalar

variable {I : Type*} [Fintype I] [DecidableEq I] {n p S : ℕ} [Fact p.Prime]

noncomputable def rowEval (w : Fin n → Fin S) :
    MvPolynomial (Fin n) (ZMod p) →+* (ZMod p)[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.X^(w i).val)

noncomputable def normalizedRow (P : I → MvPolynomial (Fin n) (ZMod p))
    (a : I → ZMod p) (w : Fin n → Fin S) (i : I) : (ZMod p)[X] :=
  Polynomial.C ((a i)⁻¹)*rowEval w (P i)

noncomputable def normalizedTrialTerm (P : I → MvPolynomial (Fin n) (ZMod p))
    (degree : I → ℕ) (a : I → ZMod p) (r : ℕ)
    (w : ℕ → Fin n → Fin S) (i : I) (j : ℕ) : (ZMod p)[X] :=
  Polynomial.X^(degree i*(r+j)*S)*normalizedRow P a (w j) i

theorem startsAt_X_pow_mul (Q : (ZMod p)[X]) (d : ℕ) :
    StartsAt d (Polynomial.X^d*Q) := by
  intro k hk
  rw [coeff_mul]
  refine Finset.sum_eq_zero (fun b hb => ?_)
  have he := Nat.mem_antidiagonal.mp hb
  have hne : b.1≠d := by omega
  simp [coeff_X_pow,hne,Ne.symm hne]

private theorem rowEval_monomial (w : Fin n → Fin S) (s : Fin n →₀ ℕ) (c : ZMod p) :
    rowEval w (MvPolynomial.monomial s c) =
      Polynomial.C c * Polynomial.X^(∑ i, (w i).val*s i) := by
  classical
  rw [rowEval,MvPolynomial.eval₂Hom_monomial]
  congr 1
  have h (A : Finset (Fin n)) :
      (∏ i ∈ A, ((Polynomial.X:(ZMod p)[X])^(w i).val)^(s i)) =
        Polynomial.X^(∑ i ∈ A, (w i).val*s i) := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert i A hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,pow_mul,pow_add]
  rw [h]
  congr 1
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
    rw [Finsupp.notMem_support_iff.mp hi,mul_zero])

/-- The unshifted specialization of a positive-degree component
fits strictly inside the residue window at that arc degree. -/
theorem normalized_row_degree (P : I → MvPolynomial (Fin n) (ZMod p))
    (degree : I → ℕ) (a : I → ZMod p) (hS : 0<S)
    (hHom : ∀ i s, s ∈ (P i).support → (∑ j, s j)=degree i)
    (w : Fin n → Fin S) (i : I) (hi : 0<degree i) (k : ℕ) (hk : degree i*S≤k) :
    (normalizedRow P a w i).coeff k=0 := by
  classical
  unfold normalizedRow
  rw [(P i).as_sum,map_sum,Finset.mul_sum,finset_sum_coeff]
  refine Finset.sum_eq_zero (fun s hs => ?_)
  rw [rowEval_monomial,← mul_assoc,← map_mul,coeff_C_mul,coeff_X_pow]
  have hExp : (∑ j, (w j).val*s j) < degree i*S := by
    calc
      _ ≤ ∑ j, (S-1)*s j := Finset.sum_le_sum (fun j _ =>
        Nat.mul_le_mul_right _ (by have := (w j).isLt; omega))
      _ = (S-1)*degree i := by rw [← Finset.mul_sum,hHom i s hs]
      _ < S*degree i := Nat.mul_lt_mul_of_pos_right (by omega) hi
      _ = _ := Nat.mul_comm _ _
  have hne : k ≠ ∑ j, (w j).val*s j := by omega
  simp [hne,Ne.symm hne]

private theorem sum_by_count {A : Type*} [AddCommMonoid A] (f : I → A) (L : List I) :
    (L.map f).sum = ∑ i, (L.count i) • f i := by
  classical
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.count_cons]
    have h (i : I) : (L.count i + if a=i then 1 else 0) • f i =
        (L.count i) • f i + if a=i then f i else 0 := by
      by_cases h : a=i <;> simp [h,add_nsmul]
    simp_rw [h,Finset.sum_add_distrib]
    rw [Finset.sum_eq_single a]
    · simp [add_comm]
    · intro i _ hi
      simp [Ne.symm hi]
    · simp

private theorem rowEval_smul (w : Fin n → Fin S) (c : ZMod p)
    (P : MvPolynomial (Fin n) (ZMod p)) :
    rowEval w (c • P) = Polynomial.C c*rowEval w P := by
  rw [MvPolynomial.smul_eq_C_mul,map_mul]
  simp [rowEval]

/-- The signed unshifted window sum is the actual substituted
least-degree polynomial of the unmatched component multiplicities. -/
theorem currentSum_eq_leastDifference (P : I → MvPolynomial (Fin n) (ZMod p))
    (degree : I → ℕ) (a : I → ZMod p) (w : Fin n → Fin S) (m : ℕ)
    (L M : List I) :
    currentSum m degree (normalizedRow P a w) L -
      currentSum m degree (normalizedRow P a w) M =
        rowEval w (leastDegreeDifference P degree a L.count M.count m) := by
  classical
  unfold currentSum leastDegreeDifference
  rw [sum_by_count,sum_by_count,← Finset.sum_sub_distrib,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : degree i=m
  · simp only [hi,if_true,normalizedRow,rowEval_smul]
    rw [nsmul_eq_mul,nsmul_eq_mul,← mul_assoc,← mul_assoc,← sub_mul,← map_natCast,
      ← map_natCast,← map_mul,← map_mul,← map_sub,← sub_mul]
  · simp [hi]

private theorem rowEval_into_fraction (w : Fin n → Fin S)
    (P : MvPolynomial (Fin n) (ZMod p)) :
    algebraMap (ZMod p)[X] (FractionRing (ZMod p)[X]) (rowEval w P) =
      MvPolynomial.eval
        (fun i => (algebraMap (ZMod p)[X] (FractionRing (ZMod p)[X]) Polynomial.X)^(w i).val)
        (MvPolynomial.map
          ((algebraMap (ZMod p)[X] (FractionRing (ZMod p)[X])).comp Polynomial.C) P) := by
  let A := algebraMap (ZMod p)[X] (FractionRing (ZMod p)[X])
  let e := MvPolynomial.eval (fun i : Fin n => (A Polynomial.X)^(w i).val)
  have h : A.comp (rowEval w) = e.comp (MvPolynomial.map (A.comp Polynomial.C)) := by
    ext i <;> simp [A,e,rowEval]
  exact DFunLike.congr_fun h P

/-- Equality of the two genuine trial products yields a
Schwartz--Zippel collision at every trial, with an offset from
earlier draws alone. -/
theorem normalized_trial_eq_forces_collision
    (P : I → MvPolynomial (Fin n) (ZMod p)) (degree : I → ℕ) (a : I → ZMod p)
    (r j m : ℕ) (hj : j<r) (hm : 0<m) (hmr : m≤r) (hS : 0<S)
    (hHom : ∀ i s, s ∈ (P i).support → (∑ j, s j)=degree i)
    (L M : List I) (hd : ∀ i, i ∈ L ∨ i ∈ M → m≤degree i)
    (w : ℕ → Fin n → Fin S)
    (he : trialProduct r (normalizedTrialTerm P degree a r w) L =
      trialProduct r (normalizedTrialTerm P degree a r w) M) :
    let A := algebraMap (ZMod p)[X] (FractionRing (ZMod p)[X])
    MvPolynomial.eval (fun i => (A Polynomial.X)^(w j i).val)
      (MvPolynomial.map (A.comp Polynomial.C)
        (leastDegreeDifference P degree a L.count M.count m)) +
      A (retractWindow (m*(r+j)*S) (m*S)
        (earlierDifference j (normalizedTrialTerm P degree a r w) L M)) = 0 := by
  have hWindow := normalized_product_window_collision r j m S hj hm hmr hS L M degree hd
    (normalizedTrialTerm P degree a r w) (normalizedRow P a (w j))
    (fun i _ l _ => startsAt_X_pow_mul (normalizedRow P a (w l) i) _)
    (fun i _ h => by simp [normalizedTrialTerm,h])
    (fun i _ hi k hk =>
      normalized_row_degree P degree a hS hHom (w j) i (hi.symm ▸ hm) k (hi.symm ▸ hk))
    he
  rw [currentSum_eq_leastDifference] at hWindow
  have h := congrArg (algebraMap (ZMod p)[X] (FractionRing (ZMod p)[X])) hWindow
  rw [map_add,map_zero,rowEval_into_fraction] at h
  exact h

end Saf.Scalar
