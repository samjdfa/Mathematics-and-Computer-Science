import Saf.StabilizerLinkExpansion

open scoped BigOperators
open Polynomial

namespace Saf

variable {V E G Q : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
  [Fintype E] [LinearOrder E] [Group G] [Fintype G] [Fintype Q] [Nonempty Q] [PartialOrder Q]

def unitSpinAction (G : Type*) [Group G] : RightAction G Unit where
  act _ _ := ()
  act_one a := by cases a; rfl
  act_mul _ _ _ := rfl
  act_le_iff x y _ := by cases x; cases y; rfl

theorem externalActivity_empty (D : GainDigraph V E G) (hLoop : ∀ e, D.tail e≠D.head e) :
    externalActivity D ∅=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have h := (externalActivity_mem D ∅ e).mp he
  have hEmpty : Greater (∅ : Finset E) e=∅ := by simp [Greater]
  change (componentSetoid D (↑(Greater ∅ e))).r (D.tail e) (D.head e) at h
  rw [hEmpty] at h
  have ht : Ties D (↑(∅ : Finset E)) (id : V → V) := by simp [Ties]
  exact hLoop e (ht.component_constant h)

theorem activityCore_empty (D : GainDigraph V E G) : activityCore D ∅=∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr (fun e h => Finset.notMem_empty _ (activityCore_subset D ∅ h))

theorem unitSpin_forestWeight (D : GainDigraph V E G) (J : Finset E) :
    forestWeight (unitSpinAction G) D J=(if (externalActivity D J).Nonempty then 0 else 1) := by
  classical
  have hs (f : V → Unit) : successOn (unitSpinAction G) D f=Finset.univ := by
    ext e
    simp [successOn,unitSpinAction]
  have hA (f : V → Unit) : activeEdges D (successOn (unitSpinAction G) D f) J=externalActivity D J := by
    rw [hs]
    rfl
  unfold forestWeight forestAssignments
  by_cases h : (externalActivity D J).Nonempty
  · simp [hA,h]
  · simp [hA,h,hs]

theorem unitSpin_shifted_link (D : GainDigraph V E G) (allowed : Finset E → Prop)
    (hLoop : ∀ e, D.tail e≠D.head e)
    (hAllowed : ∀ J e, activeEdge D J e → allowed (toggleEdge J e) ↔ allowed J) :
    shiftedForestPolynomial D (unitSpinAction G) allowed=linkWithRestriction D allowed ∅ ∅ := by
  classical
  have hA := externalActivity_empty D hLoop
  have hTest (J : Finset E) : allowedCoreForest D ∅ J ↔
      SpanningForest D J ∧ ¬(externalActivity D J).Nonempty := by
    unfold allowedCoreForest
    rw [hA]
    simp [Finset.not_nonempty_iff_eq_empty]
  rw [shiftedForestPolynomial_eq D _ allowed hAllowed]
  unfold linkWithRestriction
  rw [show (forestLinkFaces D (∅ : Finset E) ∅).filter allowed=
    (allowedForests D allowed).filter (fun J => ¬ (externalActivity D J).Nonempty) by
    ext J
    simp [forestLinkFaces,allowedForests,hTest,and_comm,and_assoc,and_left_comm]]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [unitSpin_forestWeight]
  by_cases h : (externalActivity D J).Nonempty <;> simp [h]

variable {r : ℕ} {A : RightAction G Q} (I : StabilizerIndex A r)

noncomputable def emptyCore (D : GainDigraph V E G) : coreForests D :=
  ⟨∅,by
    classical
    simpa [coreForests,allowedForests,activityCore_empty,SpanningForest]⟩

theorem emptyCore_emptyRest (D : GainDigraph V E G) : (∅ : Finset E)∈coreRest D ∅ := by
  classical
  simp [coreRest,allowedCoreForest,SpanningForest]

theorem emptyCore_unit_term (D : GainDigraph V E G) (hLoop : ∀ e, D.tail e≠D.head e) :
    I.coreEdgeWeight D (emptyCore D) ∅=1 := by
  classical
  have hTests (c : Components D (↑(∅ : Finset E))) :
      componentTestGains D ∅ (coreForest_proof D (emptyCore D)) c=∅ := by
    simp [componentTestGains,externalActivity_empty D hLoop]
  have hPrefix (c : Components D (↑(∅ : Finset E))) :
      I.activePrefixBound D ∅ (coreForest_proof D (emptyCore D)) c=r := by
    simp [activePrefixBound,hTests,StabilizerIndex.markBound]
  unfold coreEdgeWeight chainEdgeTerm
  simp only [emptyCore,Finset.prod_empty,mul_one,hPrefix]
  have hEach (f : Components D (↑(∅ : Finset E)) → Fin r) :
      (∏ x, prefixWeight I.probability r (f x))=∏ x, I.probability (f x) :=
    Finset.prod_congr rfl (fun x _ => if_pos (f x).isLt)
  simp_rw [hEach,← Fintype.prod_sum]
  simp [I.probability_total]

/-- For every loopless connected input, C at shift one
dominates the corresponding one-spin polynomial coefficientwise. -/
theorem C_dominates_trivial_spin (D : GainDigraph V E G) (hD : Connected D)
    (hLoop : ∀ e, D.tail e≠D.head e) (hAnti : ∀ x y : Q, x≤y → x=y)
    (hMass : ∀ j : Fin r, 0<j.val → levelPrefix I.probability j.val≤I.probability j) (i : ℕ) :
    (((negativeC (unitSpinAction G) D).map (Rat.castHom ℝ)).comp (Polynomial.X-1)).coeff i≤
      (((negativeC A D).map (Rat.castHom ℝ)).comp (Polynomial.X-1)).coeff i := by
  classical
  change (shiftedForestPolynomial D (unitSpinAction G) (fun _ => True)).coeff i≤
    (shiftedForestPolynomial D A (fun _ => True)).coeff i
  rw [unitSpin_shifted_link D _ hLoop (fun _ _ _ => Iff.rfl),
    shifted_core_link_expansion I D _ (fun _ _ _ => Iff.rfl) hAnti,finset_sum_coeff]
  have hNonneg (B : coreForests D) (L : Finset E) :
      0≤(C (I.coreEdgeWeight D B L)*linkWithRestriction D (fun _ => True) B.val (B.val∪L)).coeff i := by
    rw [coeff_C_mul]
    refine mul_nonneg (I.coreEdgeWeight_nonneg D B L hMass) ?_
    simpa [linkWithRestriction,allForestLink] using allForestLink_coeff_nonnegative
      D hD B.val (B.val∪L) Finset.subset_union_left (Finset.mem_filter.mp B.property).2.1 i
  have h₁ := Finset.single_le_sum (fun B (_ : B∈Finset.univ) => by
    rw [finset_sum_coeff]
    exact Finset.sum_nonneg (fun L _ => hNonneg B L)) (Finset.mem_univ (emptyCore D))
  have h₂ := Finset.single_le_sum (fun L _ => hNonneg (emptyCore D) L)
    (show ∅∈coreRest D (emptyCore D).val from emptyCore_emptyRest D)
  rw [emptyCore_unit_term I D hLoop,C_1,one_mul] at h₂
  rw [← finset_sum_coeff] at h₂
  exact h₂.trans h₁

theorem allForestLink_empty_eval_pos (D : GainDigraph V E G) (hD : Connected D) (x : ℝ)
    (hx : 0<x) : 0<(allForestLink D ∅ ∅).eval x := by
  classical
  rw [allForestLink_formula D hD ∅ ∅ (Finset.empty_subset _) (activityCore_empty D),
    eval_finset_sum]
  obtain ⟨R,_,hR⟩ := forest_extends_to_tree D hD (∅ : Finset E) (by simp [SpanningForest])
  let T := firstExtendingTree D hD (∅ : Finset E) (by simp [SpanningForest])
  have hT : SpanningTree D T := (firstExtendingTree_spec D hD ∅ (by simp [SpanningForest])).2.1
  -- Every graph has an activity-free forest, namely the empty
  -- one. Its interval supplies a tree with the same empty core.
  have hI : T \ ∅⊆internalActivity D T :=
    ((firstExtendingTree_iff D hD ∅ T (by simp [SpanningForest]) hT).mp rfl).2
  have hC : activityCore D T=∅ :=
    (interval_core_constant D hT.1 (Finset.empty_subset _) hI).symm.trans (activityCore_empty D)
  have hMem : T∈forestLinkTrees D ∅ ∅ := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),Finset.empty_subset _,hT,hC⟩
  have h := Finset.single_le_sum (fun R (_ : R∈forestLinkTrees D ∅ ∅) => by
    simpa using (pow_nonneg hx.le ((internalActivity D R \ ∅).card))) hMem
  exact (show 0<(Polynomial.X^((internalActivity D T \ ∅).card) : ℝ[X]).eval x by
    simpa using pow_pos hx ((internalActivity D T \ ∅).card)).trans_le h

theorem C_positive_on_unit_interval (D : GainDigraph V E G) (hD : Connected D)
    (hLoop : ∀ e, D.tail e≠D.head e) (hAnti : ∀ x y : Q, x≤y → x=y)
    (hMass : ∀ j : Fin r, 0<j.val → levelPrefix I.probability j.val≤I.probability j)
    (z : ℝ) (hz : z<1) :
    0<eval₂ (Rat.castHom ℝ) (-z) (negativeC A D) := by
  classical
  let P := shiftedForestPolynomial D A (fun _ => True)
  let P₀ := shiftedForestPolynomial D (unitSpinAction G) (fun _ => True)
  have hP : 0≤(P-P₀).eval (1-z) := by
    apply Polynomial.eval_nonneg_of_coeff_nonneg
    · intro i
      rw [coeff_sub]
      exact sub_nonneg.mpr (C_dominates_trivial_spin I D hD hLoop hAnti hMass i)
    · linarith
  have hP₀ : 0<P₀.eval (1-z) := by
    rw [show P₀=linkWithRestriction D (fun _ => True) ∅ ∅ from
      unitSpin_shifted_link D _ hLoop (fun _ _ _ => Iff.rfl)]
    simpa [linkWithRestriction,allForestLink] using
      allForestLink_empty_eval_pos D hD (1-z) (sub_pos.mpr hz)
  rw [eval_sub] at hP
  have h : 0<P.eval (1-z) := hP₀.trans_le (sub_nonneg.mp hP)
  have he : P.eval (1-z)=eval₂ (Rat.castHom ℝ) (-z) (negativeC A D) := by
    unfold P shiftedForestPolynomial
    rw [eval_comp]
    have ht : (Polynomial.X-1 : ℝ[X]).eval (1-z)= -z := by simp; ring
    rw [ht,eval_map]
    rfl
  exact he ▸ h

end Saf
