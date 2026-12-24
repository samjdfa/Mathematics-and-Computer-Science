import Saf.ComponentCoordinates

open scoped BigOperators
open Polynomial

namespace Saf.Scalar

variable {G V E : Type*} [Group G] [Fintype G] [Fintype V] [Fintype E]
  {p d S : ℕ} [Fact p.Prime]

def sampledWeights (coord : RowType (p-1) G ≃ Fin d) {r : ℕ} (w : Fin r → Fin d → Fin S)
    (j : Option (Fin r)) (a : RowType (p-1) G) : ℕ :=
  match j with
  | none => 0
  | some k => (r+k.val)*S+(w k (coord a)).val

noncomputable def IsolateCount (D : GainDigraph V E G) : ℕ :=
  Nat.card {c : Components D Set.univ // IsEmpty (ComponentArc D c)}

private theorem isolated_scalar_polynomial {A : Type*} [Fintype A] [PartialOrder A] [DecidableLE A]
    (D : GainDigraph V E G) [IsEmpty E] (hV : Fintype.card V=1)
    (B : RightAction G A) (a : Anchors A → ℕ) :
    scalarPolynomial D B (ZMod p) a=Polynomial.C (Fintype.card A : ZMod p) := by
  unfold scalarPolynomial
  simp [Fintype.card_fun,hV]

private theorem row_specialization_invariant {U F : Type*} [Fintype U] [Fintype F]
    {D : GainDigraph V E G} {D' : GainDigraph U F G}
    (he : SwitchingIso D D') (a : RowType (p-1) G → ℕ) :
    rowSpecialization D (ZMod p) a=rowSpecialization D' (ZMod p) a := by
  rw [← row_specialization_eval,← row_specialization_eval,he.componentPolynomial_eq]

private theorem trialSeries_fin_sum {I : Type*} (r : ℕ) (f : I → ℕ → (ZMod p)[X]) (i : I) :
    trialSeries r f i = ∑ j : Fin r, f i j.val := by
  unfold trialSeries
  rw [Fin.sum_univ_eq_sum_range]

theorem component_normalized_sample_factor
    (D : RankedDigraph V E G) (N : ℕ) (hSize : Fintype.card V≤N)
    (hSimple : SimpleArcs D.digraph) (hN : N<p) (hG : Fintype.card G<p)
    (coord : RowType (p-1) G ≃ Fin d) (r : ℕ) (hS : 0<S) (w : Fin r → Fin d → Fin S)
    (c : NontrivialComponent D.digraph) :
    letI : Fintype (ComponentArc D.digraph c.val) := Fintype.ofFinite _
    letI : Fintype (ComponentVertex D.digraph c.val) := Fintype.ofFinite _
    letI : DecidableLE (TrialBase (Option (Fin r)) (p-1) G) := Classical.decRel _
    let i := classOfComponent D N hSize hSimple c
    let term := normalizedTrialTerm (renumberedRep coord) repDegree repUnit r (extendTrials S hS w)
    scalarPolynomial (componentDigraph D.digraph c.val) trialAction (ZMod p)
      (trialWeight (sampledWeights coord w)) =
      Polynomial.C (repUnit (p := p) i)*(1+trialSeries r term i) := by
  classical
  letI : Fintype (ComponentArc D.digraph c.val) := Fintype.ofFinite _
  letI : Fintype (ComponentVertex D.digraph c.val) := Fintype.ofFinite _
  letI : DecidableLE (TrialBase (Option (Fin r)) (p-1) G) := Classical.decRel _
  letI : Nonempty (ComponentVertex D.digraph c.val) := component_vertex_nonempty D.digraph c.val
  let i := classOfComponent D N hSize hSimple c
  have hV : Fintype.card (ComponentVertex D.digraph c.val)<p :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_lt (hSize.trans_lt hN)
  obtain ⟨he⟩ := component_to_representative D N hSize hSimple c
  let v (j : Fin r) (a : RowType (p-1) G) := (w j (coord a)).val
  have hFact := connected_normalized_factor (componentRanked D c.val) p hV hG
    (component_connected D.digraph c.val) r S v
  have hVCard : Fintype.card (ComponentVertex D.digraph c.val) =
      Fintype.card (RepresentativeVertices i) := Fintype.card_congr he.vertices
  have hECard : Fintype.card (ComponentArc D.digraph c.val) = repDegree i :=
    Fintype.card_congr he.arcs
  have hRow (j : Fin r) :
      rowSpecialization (componentDigraph D.digraph c.val) (ZMod p) (v j) =
        rowEval (w j) (renumberedRep coord i) :=
    (row_specialization_invariant he (v j)).trans (renumberedRep_eval coord (w j) i).symm
  change scalarPolynomial (componentDigraph D.digraph c.val) trialAction (ZMod p)
      (trialWeight (sampledWeights coord w)) = _
  rw [trialSeries_fin_sum]
  have hC (j : Fin r) :
      extendTrials S hS w j.val=w j := by simp [extendTrials,j.isLt]
  simpa only [componentRanked,sampledWeights,v,hVCard,hECard,← repUnit,hRow,
    normalizedTrialTerm,normalizedRow,hC] using hFact

theorem prod_over_partition {R A : Type*} [CommMonoid R] [Fintype A]
    (f : A → R) (P : A → Prop) [DecidablePred P] :
    letI : Fintype {a : A // P a} := Fintype.ofFinite _
    letI : Fintype {a : A // ¬ P a} := Fintype.ofFinite _
    (∏ a, f a) = (∏ a : {a // P a}, f a.val)*(∏ a : {a // ¬ P a},f a.val) := by
  classical
  letI : Fintype {a : A // P a} := Fintype.ofFinite _
  letI : Fintype {a : A // ¬ P a} := Fintype.ofFinite _
  have h (p : A → Prop) [DecidablePred p] [Fintype {a : A // p a}] :
      (∏ a : {a : A // p a}, f a.val)=∏ a ∈ (Finset.univ : Finset A).filter p, f a := by
    rw [Finset.prod_subtype]
    simp
  rw [h P,h (fun a => ¬ P a),Finset.prod_filter_mul_prod_filter_not]

theorem scalar_sample_product_formula
    (D : RankedDigraph V E G) (N : ℕ) (hSize : Fintype.card V≤N)
    (hSimple : SimpleArcs D.digraph) (hN : N<p) (hG : Fintype.card G<p)
    (coord : RowType (p-1) G ≃ Fin d) (r : ℕ) (hS : 0<S) (w : Fin r → Fin d → Fin S) :
    letI : Fintype (NontrivialComponent D.digraph) := Fintype.ofFinite _
    letI : DecidableLE (TrialBase (Option (Fin r)) (p-1) G) := Classical.decRel _
    let term := normalizedTrialTerm (renumberedRep coord) repDegree repUnit r (extendTrials S hS w)
    let c : ZMod p := (Fintype.card (TrialBase (Option (Fin r)) (p-1) G) : ZMod p)^IsolateCount D.digraph *
      ∏ b : NontrivialComponent D.digraph, repUnit (classOfComponent D N hSize hSimple b)
    scalarPolynomial D.digraph trialAction (ZMod p) (trialWeight (sampledWeights coord w)) =
      Polynomial.C c * trialProduct r term (componentPresentation D N hSize hSimple) := by
  classical
  let A := TrialBase (Option (Fin r)) (p-1) G
  letI : DecidableLE A := Classical.decRel _
  letI : Fintype (NontrivialComponent D.digraph) := Fintype.ofFinite _
  letI : ∀ c : Components D.digraph Set.univ, Fintype (ComponentArc D.digraph c) := fun _ => Fintype.ofFinite _
  letI : ∀ c : Components D.digraph Set.univ, Fintype (ComponentVertex D.digraph c) := fun _ => Fintype.ofFinite _
  let a := trialWeight (sampledWeights coord w)
  let term := normalizedTrialTerm (renumberedRep coord) repDegree repUnit r (extendTrials S hS w)
  let f (c : Components D.digraph Set.univ) :=
    scalarPolynomial (componentDigraph D.digraph c) trialAction (ZMod p) a
  let P (c : Components D.digraph Set.univ) := Nonempty (ComponentArc D.digraph c)
  rw [scalarPolynomial_component_product D.digraph trialAction (ZMod p) a,prod_over_partition f P]
  have hI : (∏ c : {c // ¬ P c}, f c.val) =
      Polynomial.C ((Fintype.card A:ZMod p)^IsolateCount D.digraph) := by
    have hConst (c : {c // ¬ P c}) : f c.val = Polynomial.C (Fintype.card A:ZMod p) := by
      letI : IsEmpty (ComponentArc D.digraph c.val) := ⟨fun x => c.property ⟨x⟩⟩
      apply isolated_scalar_polynomial
      rw [← Nat.card_eq_fintype_card,isolated_component_vertex_card D.digraph c.val inferInstance]
    simp_rw [hConst]
    rw [Finset.prod_const,Finset.card_univ,← map_pow]
    have he : Fintype.card {c // ¬ P c}=IsolateCount D.digraph := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_congr
        ⟨fun c => ⟨c.val,⟨fun a => c.property ⟨a⟩⟩⟩,
         fun c => ⟨c.val,fun ⟨a⟩ => c.property.false a⟩,
         fun _ => rfl,fun _ => rfl⟩
    rw [he]
  have hComp (c : NontrivialComponent D.digraph) :
      f c.val = Polynomial.C (repUnit (p := p) (classOfComponent D N hSize hSimple c)) *
        (1+trialSeries r term (classOfComponent D N hSize hSimple c)) :=
    component_normalized_sample_factor D N hSize hSimple hN hG coord r hS w c
  let F (i : ComponentClass N G) := 1+trialSeries r term i
  have hList : (∏ c : NontrivialComponent D.digraph, F (classOfComponent D N hSize hSimple c)) =
      trialProduct r term (componentPresentation D N hSize hSimple) := by
    simp [trialProduct,componentPresentation,List.map_map,Function.comp_def,F,Finset.prod_toList]
  rw [hI]
  change (∏ b : NontrivialComponent D.digraph, f b.val)*_ = _
  simp_rw [hComp,Finset.prod_mul_distrib,← map_prod,← hList]
  rw [map_mul]
  ring

end Saf.Scalar
