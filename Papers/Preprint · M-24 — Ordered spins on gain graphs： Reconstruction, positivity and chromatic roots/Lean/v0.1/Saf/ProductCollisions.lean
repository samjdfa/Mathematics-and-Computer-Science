import Saf.NormalizedTrials

open scoped BigOperators
open Polynomial

namespace Saf.Scalar

variable {I : Type*} [Fintype I] [DecidableEq I] {n p S : ℕ} [Fact p.Prime]

/-- Exact cancellation keeps the order-free component inventories
and leaves the two unmatched lists disjoint. -/
theorem cancel_component_lists (L M : List I) :
    ∃ C U V : List I, L.Perm (C++U) ∧ M.Perm (C++V) ∧
      ∀ i ∈ U, i ∉ V := by
  induction L generalizing M with
  | nil => exact ⟨[],[],M,by simp,by simp,by simp⟩
  | cons x L ih =>
    by_cases hx : x ∈ M
    · obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp hx
      obtain ⟨C,U,V,hL,hM,hd⟩ := ih (A++B)
      refine ⟨x::C,U,V,List.Perm.cons x hL,?_,hd⟩
      exact List.perm_middle.trans (List.Perm.cons x hM)
    · obtain ⟨C,U,V,hL,hM,hd⟩ := ih M
      refine ⟨C,x::U,V,(List.Perm.cons x hL).trans List.perm_middle.symm,hM,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact fun hV => hx (hM.mem_iff.mpr (List.mem_append.mpr (Or.inr hV)))
      · exact hd i hi

private theorem normalized_factor_nonzero
    (P : I → MvPolynomial (Fin n) (ZMod p)) (degree : I → ℕ) (a : I → ZMod p)
    (r : ℕ) (hR : 0<r) (hS : 0<S) (hDeg : ∀ i, 0<degree i)
    (w : ℕ → Fin n → Fin S) (i : I) :
    1+trialSeries r (normalizedTrialTerm P degree a r w) i ≠ 0 := by
  intro h
  have hC := congrArg (fun Q : (ZMod p)[X] => Q.coeff 0) h
  have hZero : (trialSeries r (normalizedTrialTerm P degree a r w) i).coeff 0=0 := by
    unfold trialSeries
    rw [finset_sum_coeff]
    refine Finset.sum_eq_zero (fun l _ => ?_)
    have hPos : 0<degree i*(r+l)*S := by positivity
    unfold normalizedTrialTerm
    exact startsAt_X_pow_mul (normalizedRow P a (w l) i) _ 0 hPos
  rw [coeff_add,coeff_one,if_pos rfl,hZero,add_zero,coeff_zero] at hC
  exact one_ne_zero hC

theorem cancel_equal_trial_products
    (P : I → MvPolynomial (Fin n) (ZMod p)) (degree : I → ℕ) (a : I → ZMod p)
    (r : ℕ) (hR : 0<r) (hS : 0<S) (hDeg : ∀ i, 0<degree i)
    (w : ℕ → Fin n → Fin S) (L M C U V : List I)
    (hl : L.Perm (C++U)) (hr : M.Perm (C++V))
    (he : trialProduct r (normalizedTrialTerm P degree a r w) L =
      trialProduct r (normalizedTrialTerm P degree a r w) M) :
    trialProduct r (normalizedTrialTerm P degree a r w) U =
      trialProduct r (normalizedTrialTerm P degree a r w) V := by
  let f (i : I) := 1+trialSeries r (normalizedTrialTerm P degree a r w) i
  have hC : (C.map f).prod ≠ 0 := by
    induction C with
    | nil => simp
    | cons i C ih => exact mul_ne_zero (normalized_factor_nonzero P degree a r hR hS hDeg w i) ih
  change (L.map f).prod=(M.map f).prod at he
  rw [(hl.map f).prod_eq,(hr.map f).prod_eq,List.map_append,List.map_append,
    List.prod_append,List.prod_append] at he
  exact mul_left_cancel₀ hC he

variable {Ω : Type*}

private theorem failure_of_all_prefixes
    (bad : ∀ j : ℕ, (Fin j → Ω) → Ω → Prop) (r : ℕ) (w : Fin r → Ω)
    (h : ∀ j (hj : j<r), bad j (fun i => w ⟨i.val,i.isLt.trans hj⟩) (w ⟨j,hj⟩)) :
    TrialFailure bad r w := by
  induction r with
  | zero => trivial
  | succ r ih =>
    refine ⟨ih (w ∘ Fin.castSucc) ?_,?_⟩
    · intro j hj
      simpa [Function.comp_def] using h j (by omega)
    · simpa [Function.comp_def,Fin.last] using h r (by omega)

variable (S)

def extendTrials (hS : 0<S) {r : ℕ} (w : Fin r → Fin n → Fin S) (j : ℕ) :
    Fin n → Fin S :=
  if h : j<r then w ⟨j,h⟩ else fun _ => ⟨0,hS⟩

variable {S}

noncomputable def componentCollision (P : I → MvPolynomial (Fin n) (ZMod p))
    (degree : I → ℕ) (a : I → ZMod p) (r m : ℕ) (hS : 0<S) (U V : List I)
    (j : ℕ) (past : Fin j → Fin n → Fin S) (draw : Fin n → Fin S) : Prop :=
  let A := algebraMap (ZMod p)[X] (FractionRing (ZMod p)[X])
  MvPolynomial.eval (fun i => (A Polynomial.X)^(draw i).val)
    (MvPolynomial.map (A.comp Polynomial.C)
      (leastDegreeDifference P degree a U.count V.count m)) +
    A (retractWindow (m*(r+j)*S) (m*S)
      (earlierDifference j (normalizedTrialTerm P degree a r (extendTrials S hS past)) U V)) = 0

/-- A collision of normalized products forces an entire bad
history for a nonzero homogeneous difference polynomial. -/
theorem normalized_pair_history
    (P : I → MvPolynomial (Fin n) (ZMod p)) (degree : I → ℕ) (a : I → ZMod p)
    (r : ℕ) (hR : 0<r) (hS : 0<S)
    (hDegree : ∀ i, 0<degree i ∧ degree i≤r ∧ 2*degree i≤S)
    (hHom : ∀ i s, s ∈ (P i).support → (∑ k, s k)=degree i)
    (hIndependent : ∀ c : I → ZMod p, (∑ i, c i • P i)=0 → ∀ i, c i=0)
    (hUnit : ∀ i, a i≠0) (L M : List I)
    (hL : ∀ i, L.count i<p) (hM : ∀ i, M.count i<p) (hne : ¬ L.Perm M) :
    ∃ bad : ∀ j : ℕ, (Fin j → Fin n → Fin S) → (Fin n → Fin S) → Prop,
      (∀ j<r, ∀ w : Fin j → Fin n → Fin S,
        2*Nat.card {b : Fin n → Fin S // bad j w b} ≤ S^n) ∧
      ∀ w : Fin r → Fin n → Fin S,
        trialProduct r (normalizedTrialTerm P degree a r (extendTrials S hS w)) L =
          trialProduct r (normalizedTrialTerm P degree a r (extendTrials S hS w)) M →
        TrialFailure bad r w := by
  classical
  obtain ⟨C,U,V,hl,hr,hd⟩ := cancel_component_lists L M
  have hU (i : I) : U.count i<p := by
    have hc := List.perm_iff_count.mp hl i
    rw [List.count_append] at hc
    have := hL i
    omega
  have hV (i : I) : V.count i<p := by
    have hc := List.perm_iff_count.mp hr i
    rw [List.count_append] at hc
    have := hM i
    omega
  have hDiff : ∃ i, U.count i≠V.count i := by
    by_contra hn
    push_neg at hn
    exact hne (hl.trans (((List.perm_iff_count.mpr hn).append_left C).trans hr.symm))
  have hDis (i : I) (hi : i ∈ U ∨ i ∈ V) : U.count i≠V.count i := by
    rcases hi with hi | hi
    · have hp := List.count_pos_iff.mpr hi
      have hZero := List.count_eq_zero.mpr (hd i hi)
      omega
    · have hp := List.count_pos_iff.mpr hi
      have hZero := List.count_eq_zero.mpr (fun h => hd i h hi)
      omega
  obtain ⟨m,hm,hMin,⟨i,hi,hDiffi⟩,hF,hH⟩ :=
    least_remaining_difference P degree a U.count V.count (fun i => (hDegree i).1)
      hHom hIndependent hUnit hU hV hDiff
  have hMax : m≤r := hi ▸ (hDegree i).2.1
  have hSbound : 2*m≤S := hi ▸ (hDegree i).2.2
  let bad := componentCollision P degree a r m hS U V
  refine ⟨bad,?_,?_⟩
  · intro j hj w
    exact least_difference_trial_estimate P degree a U.count V.count m S hS hSbound hm hF hH _
  · intro w he
    have hep := cancel_equal_trial_products P degree a r hR hS (fun i => (hDegree i).1)
      (extendTrials S hS w) L M C U V hl hr he
    apply failure_of_all_prefixes bad r w
    intro j hj
    let past : Fin j → Fin n → Fin S := fun i => w ⟨i.val,i.isLt.trans hj⟩
    have hActual := normalized_trial_eq_forces_collision P degree a r j m hj hm hMax hS hHom
      U V (fun i hi => hMin i (hDis i hi)) (extendTrials S hS w) hep
    have hPast : earlierDifference j (normalizedTrialTerm P degree a r (extendTrials S hS w)) U V =
        earlierDifference j (normalizedTrialTerm P degree a r (extendTrials S hS past)) U V := by
      apply earlierDifference_congr
      intro i l hl
      simp [normalizedTrialTerm,extendTrials,hl,hl.trans hj,past]
    change bad j past (w ⟨j,hj⟩)
    dsimp [bad,componentCollision]
    simpa only [hPast,extendTrials,dif_pos hj] using hActual

end Saf.Scalar
