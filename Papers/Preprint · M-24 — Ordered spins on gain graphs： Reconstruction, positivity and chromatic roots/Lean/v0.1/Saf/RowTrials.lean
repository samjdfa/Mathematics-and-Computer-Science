import Saf.TrialCoefficients

open scoped BigOperators
open Polynomial

namespace Saf.Scalar

variable {V E G : Type*} [Group G] [Fintype G] [Fintype V] [Fintype E]
  {L : ℕ} (D : GainDigraph V E G)

noncomputable def rowSpecialization (R : Type*) [CommSemiring R] (u : RowType L G → ℕ) : Polynomial R :=
  ∑ f : RowEncoding D L, Polynomial.X^(∑ e, u (f.arcType e))

/-- Weighting the intervals by their invariant row-and-gain type
implements the one-variable specialization on the actual base
target. -/
theorem scalar_row_specialization (R : Type*) [CommSemiring R] (u : RowType L G → ℕ) :
    letI : DecidableLE (RowPoint L G) := Classical.decRel _
    scalarPolynomial D (rowAction L) R (u ∘ pairType) = rowSpecialization D R u := by
  classical
  letI : DecidableLE (RowPoint L G) := Classical.decRel _
  let valid (x : V → RowPoint L G) := ∀ e, (x (D.tail e)).row < (x (D.head e)).row
  let T (x : V → RowPoint L G) :=
    ∏ e, scalarKernel D (rowAction L) (R := R) (u ∘ pairType) e (x (D.tail e)) (x (D.head e))
  let e : RowEncoding D L ≃ {x : V → RowPoint L G // valid x} :=
    ⟨fun f => ⟨fun x => ⟨f.row x,f.sheet x⟩,f.forward⟩,
      fun x => ⟨fun v => (x.val v).row,fun v => (x.val v).sheet,x.property⟩,
      fun f => by cases f; rfl,fun f => Subtype.ext (funext (fun x => by cases f.val x; rfl))⟩
  have hBad (x : V → RowPoint L G) (h : ¬ valid x) : T x = 0 := by
    change ¬ (∀ a, _) at h
    push_neg at h
    obtain ⟨a,ha⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    unfold scalarKernel
    exact dif_neg (fun h => ha ((rowPoint_lt _ _).mp h))
  have hGood (f : RowEncoding D L) :
      T (e f).val = Polynomial.X^(∑ a, u (f.arcType a)) := by
    unfold T
    have he (a : E) : scalarKernel D (rowAction L) (R := R) (u ∘ pairType) a
        ((e f).val (D.tail a)) ((e f).val (D.head a)) =
        Polynomial.X^(u (f.arcType a)) := by
      unfold scalarKernel
      rw [dif_pos ((rowPoint_lt _ _).mpr (f.forward a))]
      rfl
    simp_rw [he]
    have hProd (S : Finset E) : (∏ a ∈ S, (Polynomial.X:R[X])^(u (f.arcType a))) =
        Polynomial.X^(∑ a ∈ S, u (f.arcType a)) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih => rw [Finset.prod_insert ha,Finset.sum_insert ha,ih,pow_add]
    exact hProd Finset.univ
  calc
    scalarPolynomial D (rowAction L) R (u ∘ pairType) =
        ∑ x ∈ Finset.univ.filter valid, T x := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun x _ => by by_cases h : valid x <;> simp [h,hBad x h])
    _ = ∑ x : {x : V → RowPoint L G // valid x}, T x.val := by
      rw [Finset.sum_subtype]
      intro x
      simp
    _ = rowSpecialization D R u := by
      symm
      exact Fintype.sum_equiv e _ _ (fun f => (hGood f).symm)

/-- The actual trial specialization lies wholly in its prescribed
degree window, with a strict upper endpoint. -/
theorem row_trial_support (R : Type*) [CommRing R] (r j S : ℕ) (hS : 0 < S)
    (hE : 0 < Fintype.card E) (w : RowType L G → ℕ) (hw : ∀ a, w a < S) :
    ∀ k, k < Fintype.card E*(r+j)*S ∨ Fintype.card E*(r+j+1)*S ≤ k →
      (rowSpecialization D R (fun a => (r+j)*S+w a)).coeff k = 0 := by
  classical
  intro k h
  have hExp (f : RowEncoding D L) :
      Fintype.card E*(r+j)*S ≤ (∑ e, (r+j)*S+w (f.arcType e)) ∧
        (∑ e, (r+j)*S+w (f.arcType e)) < Fintype.card E*(r+j+1)*S := by
    have hBound : (∑ e, w (f.arcType e)) ≤ Fintype.card E*(S-1) := by
      calc
        _ ≤ ∑ _e : E, S-1 := Finset.sum_le_sum (fun a _ => by have := hw (f.arcType a); omega)
        _ = _ := by simp
    have hLt : Fintype.card E*(S-1) < Fintype.card E*S :=
      Nat.mul_lt_mul_of_pos_left (by omega) hE
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    constructor
    · simp [Nat.mul_assoc]
    · calc
        _ < Fintype.card E*((r+j)*S)+Fintype.card E*S := Nat.add_lt_add_left (hBound.trans_lt hLt) _
        _ = _ := by ring
  unfold rowSpecialization
  rw [finset_sum_coeff]
  refine Finset.sum_eq_zero (fun f _ => ?_)
  rw [coeff_X_pow,if_neg]
  have hr := hExp f
  exact fun he => h.elim (fun h => by omega) (fun h => by omega)

/-- The common trial shift is exactly the number of arcs times the
per-arc offset. Thus every current-window equation has the
unshifted specialization plus a contribution from earlier trials. -/
theorem row_trial_shift (R : Type*) [CommSemiring R] (offset : ℕ) (w : RowType L G → ℕ) :
    rowSpecialization D R (fun a => offset+w a) =
      Polynomial.X^(Fintype.card E*offset)*rowSpecialization D R w := by
  classical
  unfold rowSpecialization
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  simp [← pow_add,Finset.sum_add_distrib,nsmul_eq_mul]

end Saf.Scalar
