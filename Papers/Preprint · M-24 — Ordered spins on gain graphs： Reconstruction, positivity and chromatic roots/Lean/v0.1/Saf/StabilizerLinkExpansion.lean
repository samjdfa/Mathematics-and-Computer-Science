import Saf.ContractedWeightFormula

open Polynomial
open scoped BigOperators

namespace Saf

variable {G Q V E : Type*} [Group G] [Fintype G] [Fintype Q] [Nonempty Q] [PartialOrder Q]
  [Fintype V] [Nonempty V] [DecidableEq V] [Fintype E] [LinearOrder E]
  {r : ℕ} {A : RightAction G Q} (I : StabilizerIndex A r)

noncomputable def linkWithRestriction (D : GainDigraph V E G) (allowed : Finset E → Prop)
    (B U : Finset E) : ℝ[X] := by
  classical
  exact ∑ T∈(forestLinkFaces D B U).filter allowed,
    (Polynomial.X-1)^(Fintype.card V-1-T.card)

noncomputable def coreForests (D : GainDigraph V E G) : Finset (Finset E) :=
  allowedForests D (fun B => activityCore D B=B)

noncomputable def coreRest (D : GainDigraph V E G) (B : Finset E) : Finset (Finset E) := by
  classical
  exact (Finset.univ : Finset E).powerset.filter
    (fun L => Disjoint L B ∧ allowedCoreForest D B (B∪L))

def coreForest_proof (D : GainDigraph V E G) (B : coreForests D) : SpanningForest D B.val :=
  (Finset.mem_filter.mp B.property).2.2

noncomputable def coreEdgeWeight (D : GainDigraph V E G) (B : coreForests D) (L : Finset E) : ℝ :=
  chainEdgeTerm I.probability (I.activePrefixBound D B.val (coreForest_proof D B))
    (contractEdges D B.val).tail (contractEdges D B.val).head L

theorem coreEdgeWeight_nonneg (D : GainDigraph V E G) (B : coreForests D) (L : Finset E)
    (hMass : ∀ j : Fin r, 0<j.val → levelPrefix I.probability j.val≤I.probability j) :
    0≤I.coreEdgeWeight D B L :=
  chainEdgeTerm_nonnegative I.probability I.probability_pos hMass _ _ _ _

theorem forestWeight_sum_coreEdge (D : GainDigraph V E G) (B : coreForests D)
    (T : Finset E) (hT : SpanningForest D T) (hCore : activityCore D T=B.val)
    (hAnti : ∀ x y : Q, x≤y → x=y) :
    forestWeight A D T=∑ L∈(T \ B.val).powerset, I.coreEdgeWeight D B L := by
  rw [contracted_forestWeight I D B.val T (coreForest_proof D B) hT hCore hAnti,
    chainForestKernel_expand I.probability I.probability_pos I.probability_total]
  rfl

private theorem sum_by_finite_fibers {X Y R : Type*} [DecidableEq X] [DecidableEq Y] [AddCommMonoid R]
    (S : Finset X) (T : Finset Y) (f : X → Y) (g : X → R) (h : ∀ x∈S, f x∈T) :
    (∑ x∈S, g x)=∑ y∈T, ∑ x∈S.filter (fun x => f x=y), g x := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro y _ hy
    simp [hy.symm]
  · exact fun hn => (hn (h x hx)).elim

private theorem extend_filter_core (D : GainDigraph V E G) (allowed : Finset E → Prop)
    (B : coreForests D) (L : Finset E) (hL : L∈coreRest D B.val) :
    ((allowedForests D allowed).filter (fun T => activityCore D T=B.val)).filter
      (fun T => L⊆T \ B.val)=
    (forestLinkFaces D B.val (B.val∪L)).filter allowed := by
  classical
  ext T
  have hCore : activityCore D B.val=B.val := (Finset.mem_filter.mp B.property).2.1
  have hDis : Disjoint L B.val := (Finset.mem_filter.mp hL).2.1
  simp only [Finset.mem_filter,allowedForests,forestLinkFaces,Finset.mem_powerset,Finset.subset_univ,true_and]
  constructor
  · rintro ⟨⟨⟨hA,hT⟩,hB⟩,hSub⟩
    have ⟨hb,hK⟩ := (activityCore_fiber D B.val T hT hCore).mp hB
    exact ⟨⟨Finset.union_subset hb (hSub.trans Finset.sdiff_subset),hK⟩,hA⟩
  · rintro ⟨⟨hSub,hF,hAct⟩,hA⟩
    have hb : B.val⊆T := Finset.subset_union_left.trans hSub
    have hl : L⊆T := Finset.subset_union_right.trans hSub
    have hEq := (activityCore_fiber D B.val T hF hCore).mpr ⟨hb,hF,hAct⟩
    exact ⟨⟨⟨hA,hF⟩,hEq⟩,fun e he => Finset.mem_sdiff.mpr
      ⟨hl he,fun h => Finset.disjoint_left.mp hDis he h⟩⟩

private theorem rest_of_coreFace (D : GainDigraph V E G) (B T L : Finset E)
    (hF : SpanningForest D T) (hCore : activityCore D T=B) (hL : L⊆T \ B) :
    L∈coreRest D B := by
  have hb : B⊆T := hCore ▸ activityCore_subset D T
  have hU : B∪L⊆T := Finset.union_subset hb (hL.trans Finset.sdiff_subset)
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),?_,hF.mono hU,?_⟩
  · exact Finset.disjoint_left.mpr (fun e he hb => (Finset.mem_sdiff.mp (hL he)).2 hb)
  · exact (hCore ▸ activityCore_same_activity D T hF).symm ▸ externalActivity_mono D hU

private theorem shifted_fiber_sum (D : GainDigraph V E G) (allowed : Finset E → Prop)
    (B : coreForests D) (hAnti : ∀ x y : Q, x≤y → x=y) :
    (∑ T∈(allowedForests D allowed).filter (fun T => activityCore D T=B.val),
      C (forestWeight A D T)*(Polynomial.X-1)^(Fintype.card V-1-T.card))=
      ∑ L∈coreRest D B.val, C (I.coreEdgeWeight D B L)*
        linkWithRestriction D allowed B.val (B.val∪L) := by
  classical
  let fiber := (allowedForests D allowed).filter (fun T => activityCore D T=B.val)
  let weight (L : Finset E) : ℝ[X] := C (I.coreEdgeWeight D B L)
  let power (T : Finset E) : ℝ[X] := (Polynomial.X-1)^(Fintype.card V-1-T.card)
  have hFace (T : Finset E) (hT : T∈fiber) : SpanningForest D T ∧ activityCore D T=B.val :=
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2.2,(Finset.mem_filter.mp hT).2⟩
  have hSets (T : Finset E) (hT : T∈fiber) :
      (T \ B.val).powerset=(coreRest D B.val).filter (fun L => L⊆T \ B.val) := by
    ext L
    simp only [Finset.mem_powerset,Finset.mem_filter]
    exact ⟨fun h => ⟨rest_of_coreFace D B.val T L (hFace T hT).1 (hFace T hT).2 h,h⟩,And.right⟩
  change (∑ T∈fiber, C (forestWeight A D T)*power T)=_
  calc
    _ = ∑ T∈fiber, ∑ L∈(coreRest D B.val).filter (fun L => L⊆T \ B.val), weight L*power T := by
      refine Finset.sum_congr rfl (fun T hT => ?_)
      rw [forestWeight_sum_coreEdge I D B T (hFace T hT).1 (hFace T hT).2 hAnti,hSets T hT,map_sum,Finset.sum_mul]
      rfl
    _ = ∑ L∈coreRest D B.val, ∑ T∈fiber.filter (fun T => L⊆T \ B.val), weight L*power T := by
      simp only [Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun L hL => ?_)
      rw [extend_filter_core D allowed B L hL,← Finset.mul_sum]
      rfl

/-- Exact shifted expansion into core links. For all forests
the links are the explicit positive tree-interval polynomials.
The same rearrangement applies to the dijoin restriction. -/
theorem shifted_core_link_expansion (D : GainDigraph V E G) (allowed : Finset E → Prop)
    (hAllowed : ∀ J e, activeEdge D J e → allowed (toggleEdge J e) ↔ allowed J)
    (hAnti : ∀ x y : Q, x≤y → x=y) :
    shiftedForestPolynomial D A allowed=
      ∑ B : coreForests D, ∑ L∈coreRest D B.val,
        C (I.coreEdgeWeight D B L)*linkWithRestriction D allowed B.val (B.val∪L) := by
  classical
  rw [shiftedForestPolynomial_eq D A allowed hAllowed]
  rw [sum_by_finite_fibers (allowedForests D allowed) (coreForests D) (activityCore D) _ (by
    intro x hx
    have hF := (Finset.mem_filter.mp hx).2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      activityCore_idempotent D x hF,hF.mono (activityCore_subset D x)⟩)]
  rw [← Finset.sum_attach]
  exact Finset.sum_congr rfl fun B _ => shifted_fiber_sum I D allowed B hAnti

theorem C_shift_one_nonnegative (D : GainDigraph V E G) (hD : Connected D)
    (hAnti : ∀ x y : Q, x≤y → x=y)
    (hMass : ∀ j : Fin r, 0<j.val → levelPrefix I.probability j.val≤I.probability j) (i : ℕ) :
    0≤(((negativeC A D).map (Rat.castHom ℝ)).comp (Polynomial.X-1)).coeff i := by
  change 0≤(shiftedForestPolynomial D A (fun _ => True)).coeff i
  rw [shifted_core_link_expansion I D (fun _ => True) (fun _ _ _ => Iff.rfl) hAnti,
    finset_sum_coeff]
  apply Finset.sum_nonneg
  intro B _
  rw [finset_sum_coeff]
  apply Finset.sum_nonneg
  intro L _
  rw [coeff_C_mul]
  apply mul_nonneg (I.coreEdgeWeight_nonneg D B L hMass)
  have hCore := (Finset.mem_filter.mp B.property).2.1
  simpa [linkWithRestriction,allForestLink] using
    allForestLink_coeff_nonnegative D hD B.val (B.val∪L) Finset.subset_union_left hCore i

end Saf
