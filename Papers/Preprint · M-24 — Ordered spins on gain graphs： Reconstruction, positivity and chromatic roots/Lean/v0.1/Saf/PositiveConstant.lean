import Saf.DijoinBoundaryGeometry

open Polynomial
open scoped BigOperators

namespace Saf

variable {V E G Q : Type*} [Fintype V] [Nonempty V] [DecidableEq V] [Fintype E] [LinearOrder E]
  [Group G] [Fintype Q] [Nonempty Q] [PartialOrder Q]

theorem spanningTree_is_dijoin (D : GainDigraph V E G) (J : Finset E) (hJ : SpanningTree D J) :
    Dijoin D (↑J) := by
  classical
  intro U hU
  by_contra hn
  have hSide := (cut_missed_iff_components D (↑J) U hU).mp hn
  obtain ⟨e,ht,hh⟩ := hU.1
  exact hh ((hSide _ _ (hJ.2 _ _)).mp ht)

theorem activityFree_spanningTree (D : GainDigraph V E G) (hConnected : Connected D)
    (hLoop : ∀ e, D.tail e≠D.head e) :
    ∃ R : Finset E, SpanningTree D R ∧ externalActivity D R=∅ := by
  classical
  have hEmpty : SpanningForest D (∅ : Finset E) := by simp [SpanningForest]
  let R := firstExtendingTree D hConnected ∅ hEmpty
  have hR := (firstExtendingTree_spec D hConnected ∅ hEmpty).2.1
  have hI := ((firstExtendingTree_iff D hConnected ∅ R hEmpty hR).mp rfl).2
  have hCore : activityCore D R=∅ :=
    (interval_core_constant D hR.1 (Finset.empty_subset _) hI).symm.trans (activityCore_empty D)
  exact ⟨R,hR,(activityCore_same_activity D R hR.1).symm.trans (hCore ▸ externalActivity_empty D hLoop)⟩

theorem activityFree_forestAssignments (A : RightAction G Q) (D : GainDigraph V E G)
    (J : Finset E) (h : externalActivity D J=∅) :
    forestAssignments D (successOn A D) J=successfulSubsets (successOn A D) J := by
  classical
  ext f
  have hNo : ¬ (activeEdges D (successOn A D f) J).Nonempty := by
    rintro ⟨e,he⟩
    have ha := (externalActivity_mem D J e).mpr (Finset.mem_filter.mp he).2
    rw [h] at ha
    exact Finset.notMem_empty _ ha
  simp [forestAssignments,successfulSubsets,hNo]

/-- This is the strict constant term required to turn a negative
sample into a positive root. It applies to any spin order. -/
theorem normalized_positive_constant (A : RightAction G Q) (D : GainDigraph V E G)
    (hD : Connected D) (hLoop : ∀ e, D.tail e≠D.head e) (allowed : Finset E → Prop)
    (hAllTrees : ∀ R, SpanningTree D R → allowed R)
    (hToggle : ∀ J e, activeEdge D J e → allowed (toggleEdge J e) ↔ allowed J) :
    0<(normalizedNegative D allowed (successOn A D)).coeff 0 := by
  classical
  obtain ⟨R,hR,hExt⟩ := activityFree_spanningTree D hD hLoop
  have hCard := forest_card_rank D R hR.1
  have hRC := spanningTree_card D R hR
  have hc : componentsCard D R=1 := by omega
  have hCount := forest_success_count A D R hR.1
  have hPositive : 0<(forestAssignments D (successOn A D) R).card := by
    rw [activityFree_forestAssignments A D R hExt]
    exact (pow_pos (Fintype.card_pos : 0<Fintype.card Q) _).trans_le hCount
  rw [normalized_coefficient D allowed (successOn A D) hToggle]
  apply div_pos _ (by positivity)
  have hMem : R∈(Finset.univ : Finset E).powerset.filter
      (fun J => allowed J ∧ SpanningForest D J ∧ componentsCard D J=0+1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hAllTrees R hR,hR.1,hc⟩
  exact (show 0<((forestAssignments D (successOn A D) R).card:ℚ) by exact_mod_cast hPositive).trans_le
    (Finset.single_le_sum (fun J _ => by positivity) hMem)

noncomputable def realNormalized (useDijoins : Bool) (A : RightAction G Q) (D : GainDigraph V E G) : ℝ[X] :=
  (if useDijoins then negativeF A D else negativeC A D).map (Rat.castHom ℝ)

theorem realNormalized_constant_pos (useDijoins : Bool) (A : RightAction G Q) (D : GainDigraph V E G)
    (hD : Connected D) (hLoop : ∀ e, D.tail e≠D.head e) :
    0<(realNormalized useDijoins A D).coeff 0 := by
  cases useDijoins <;> unfold realNormalized
  · simp only [if_false,coeff_map,negativeC]
    exact_mod_cast normalized_positive_constant A D hD hLoop _ (fun _ _ => trivial) (fun _ _ _ => Iff.rfl)
  · simp only [if_true,coeff_map,negativeF]
    exact_mod_cast normalized_positive_constant A D hD hLoop _ (spanningTree_is_dijoin D)
      (fun J e h => toggle_dijoin D J e h)

theorem realNormalized_coeff_nonneg (useDijoins : Bool) (A : RightAction G Q) (D : GainDigraph V E G)
    (i : ℕ) : 0<(realNormalized useDijoins A D).coeff i ∨ (realNormalized useDijoins A D).coeff i=0 := by
  apply lt_or_eq_of_le
  cases useDijoins <;> unfold realNormalized
  · simp only [if_false,coeff_map,negativeC,normalized_coefficient D _ _ (fun _ _ _ => Iff.rfl)]
    positivity
  · simp only [if_true,coeff_map,negativeF,normalized_coefficient D _ _ (fun J e h => toggle_dijoin D J e h)]
    positivity

def admissibleRealShift (P : ℝ[X]) (a : ℝ) : Prop :=
  ∀ i, 0≤(P.comp (Polynomial.X-C a)).coeff i

theorem zero_shift_admissible (useDijoins : Bool) (A : RightAction G Q) (D : GainDigraph V E G) :
    admissibleRealShift (realNormalized useDijoins A D) 0 := by
  intro i
  simpa using (realNormalized_coeff_nonneg useDijoins A D i).elim le_of_lt (fun h => h.symm.le)

theorem admissibleShift_nonnegative_eval (P : ℝ[X]) (a z : ℝ)
    (h : admissibleRealShift P a) (hz : z≤a) : 0≤P.eval (-z) := by
  have hp : 0≤(P.comp (Polynomial.X-C a)).eval (a-z) :=
    Polynomial.eval_nonneg_of_coeff_nonneg h (sub_nonneg.mpr hz)
  rw [eval_comp,show (Polynomial.X-C a : ℝ[X]).eval (a-z)= -z by simp; ring] at hp
  exact hp

theorem negative_sample_yields_root (P : ℝ[X]) (h₀ : 0<P.coeff 0) (z : ℝ) (hz : 0<z)
    (hNeg : P.eval (-z)<0) : ∃ x, 0<x ∧ x<z ∧ P.eval (-x)=0 := by
  have hCont : Continuous (fun x : ℝ => P.eval (-x)) := P.continuous.comp continuous_neg
  have hZero : 0<P.eval (-(0:ℝ)) := by simpa using h₀
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hz.le hCont.continuousOn ⟨hNeg.le,hZero.le⟩
  have hx₀ : x≠0 := fun h => (ne_of_gt hZero) (h ▸ he)
  have hxZ : x≠z := fun h => (ne_of_lt hNeg) (h ▸ he)
  exact ⟨x,lt_of_le_of_ne hx.1 hx₀.symm,lt_of_le_of_ne hx.2 hxZ,he⟩

end Saf
