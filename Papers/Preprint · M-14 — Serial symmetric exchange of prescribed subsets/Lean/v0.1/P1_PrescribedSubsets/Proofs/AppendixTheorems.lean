import P1_PrescribedSubsets.Proofs.SuccessfulCover
import P1_PrescribedSubsets.Proofs.BinaryCorollaries
import P1_PrescribedSubsets.Proofs.Threshold

namespace BasisExchange.P1.BinaryTypes.FiveTrades

open Set Matroid Submodule Represented Coordinates Serial Cut Appendix
open scoped Classical

noncomputable section

variable {E V : Type} [Fintype E] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] {v : E → V} {A B X : Set E}

theorem binary_four_classification
    (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hx : X ⊆ A \ B) (h4 : X.ncard = 4) :
    (¬ OrderedExchange (VM F v) A B X) ↔
      ∃ (f g : E → V →ₗ[F] F) (a : Fin 4 ≃ X),
        Coord F v A f ∧ Coord F v B g ∧
        ∀ p ∈ readSupport v f g (fun i => (a i).val) A B, p ∈ template :=
  classification_from_canonical canonical_successful_cover ha hb hx h4

theorem binary_four_five_exchanges (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hx : X ⊆ A \ B) (h4 : X.ncard = 4) :
    ∃ n ≤ 5, ∃ Y ⊆ B \ A, Walk (VM F v) A B n ((A \ X) ∪ Y) ((B \ Y) ∪ X) :=
  canonical_five_exchanges canonical_successful_cover ha hb hx h4

theorem binary_four_minimum_partners (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hx : X ⊆ A \ B) (h4 : X.ncard = 4)
    (hno : ¬ OrderedExchange (VM F v) A B X) : 8 ≤ (B \ A).ncard :=
  eight_partners_of_failure canonical_successful_cover ha hb hx h4 hno

theorem actual_maximal_cliques :
    maximalCliques (survivorsIn (manuscriptFamily 8)) (manuscriptFamily 8) = recordedCliques := by
  obtain ⟨hv,he⟩ := manuscript_graph_of_check 8 concrete_graph_projection
  let U := survivorsIn (manuscriptFamily 8)
  let R := manuscriptFamily 8
  have hrel (a b : CanonicalType) (ha : a ∈ U) (hb : b ∈ U) :
      insert a {b} ∈ R ↔ insert a {b} ∈ recordedGraph := by
    constructor
    · intro h
      by_cases hab : a = b
      · subst b
        have hm : ({a} : Finset CanonicalType) ∈ recordedVertices.image (fun p => {p}) :=
          Finset.mem_image.mpr ⟨a,hv ▸ ha,rfl⟩
        simpa using (Finset.mem_union.mpr (Or.inr hm) : ({a} : Finset CanonicalType) ∈ recordedGraph)
      · have hp : (insert a {b} : Finset CanonicalType) ∈ R.filter (fun S => S.card = 2) :=
          Finset.mem_filter.mpr ⟨h,by simp [hab]⟩
        exact Finset.mem_union.mpr (Or.inl (he ▸ hp))
    · exact fun h => recordedGraph_survives_replay 8 h
  have hcl (C : Finset CanonicalType) (hC : C ⊆ U) :
      cliqueFinite R C ↔ cliqueFinite recordedGraph C := by
    constructor <;> intro h a ha b hb
    · exact (hrel a b (hC ha) (hC hb)).mp (h a ha b hb)
    · exact (hrel a b (hC ha) (hC hb)).mpr (h a ha b hb)
  ext C
  rw [mem_maximalCliques,mem_recordedCliques]
  constructor
  · rintro ⟨hC,h,hmax⟩
    refine ⟨hv ▸ hC,(hcl C hC).mp h,?_⟩
    intro T hT ht hCT
    have htU : T ⊆ U := hv.symm ▸ hT
    exact hmax T htU ((hcl T htU).mpr ht) hCT
  · rintro ⟨hC,h,hmax⟩
    have hCU : C ⊆ U := hv.symm ▸ hC
    refine ⟨hCU,(hcl C hCU).mpr h,?_⟩
    intro T hT ht hCT
    exact hmax T (hv ▸ hT) ((hcl T hT).mp ht) hCT

theorem actual_maximal_clique_counts (k : ℕ) :
    cliqueSizeCount (survivorsIn (manuscriptFamily 8)) (manuscriptFamily 8) k =
      if k = 4 then 2 else if k = 7 then 8 else if k = 17 then 6 else 0 := by
  unfold cliqueSizeCount
  rw [actual_maximal_cliques,recorded_clique_size_counts]

theorem actual_spanning_cliques :
    ((maximalCliques (survivorsIn (manuscriptFamily 8)) (manuscriptFamily 8)).filter
      (fun C => poolSpanTest replayCoordinates C = true)) =
      ((templatePlacements canonicalCoordinates).map templateSet).toFinset := by
  rw [actual_maximal_cliques]
  exact recorded_spanning_are_templates


/-- Every four-set that fails the four-step test separates its first
and final partners. -/
theorem binary_failure_separates (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B) :
    FailureSeparates (VM F v) A B :=
  canonical_failureSeparates canonical_successful_cover ha hb

theorem binary_four_other_characteristic {K W : Type} [Field K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (w : E → W)
    (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hx : X ⊆ A \ B) (h4 : X.ncard = 4) (hK : ringChar K ≠ 2)
    (hrep : VM F v = VM K w) : OrderedExchange (VM F v) A B X :=
  four_of_two_representations canonical_successful_cover ha hb hx h4 hK hrep

theorem binary_triple_extends (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hx : X ⊆ A \ B) (h3 : X.ncard = 3) (hr : 4 ≤ (A \ B).ncard) :
    ∃ Z ⊆ A \ B, X ⊆ Z ∧ Z.ncard = 4 ∧ OrderedExchange (VM F v) A B Z :=
  extend_triple_from_canonical canonical_successful_cover ha hb hx h3 hr

theorem binary_failing_four_exact_length (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hx : X ⊆ A \ B) (h4 : X.ncard = 4) (hno : ¬ OrderedExchange (VM F v) A B X) :
    (∃ Y ⊆ B \ A, Walk (VM F v) A B 5 ((A \ X) ∪ Y) ((B \ Y) ∪ X)) ∧
      ∀ n < 5, ∀ Y ⊆ B \ A, ¬ Walk (VM F v) A B n ((A \ X) ∪ Y) ((B \ Y) ∪ X) := by
  have hLower (n : ℕ) (hn : n < 5) (Y : Set E) (hY : Y ⊆ B \ A)
      (hw : Walk (VM F v) A B n ((A \ X) ∪ Y) ((B \ Y) ∪ X)) : False :=
    hno ((serial_iff_ordered ha hb).mp (short_walk (toFinite A) hx hY hw (by omega)))
  obtain ⟨n,hn,Y,hY,hw⟩ := binary_four_five_exchanges ha hb hx h4
  have he : n = 5 := by
    by_contra h
    exact hLower n (by omega) Y hY hw
  exact ⟨⟨Y,hY,he ▸ hw⟩,hLower⟩

/-- Sharpness in the manuscript's rank-eight binary example. -/
theorem binary_four_bound_sharp :
    let A := Obstruction.Aext 0
    let B := Obstruction.Bext 0
    let X := Obstruction.Xext 0
    let M := Obstruction.expanded 0
    M.IsBase A ∧ M.IsBase B ∧ Disjoint A B ∧ X ⊆ A \ B ∧ X.ncard = 4 ∧
    (∃ Y ⊆ B \ A, Walk M A B 5 ((A \ X) ∪ Y) ((B \ Y) ∪ X)) ∧
      ∀ n < 5, ∀ Y ⊆ B \ A, ¬ Walk M A B n ((A \ X) ∪ Y) ((B \ Y) ∪ X) := by
  dsimp only
  let A := Obstruction.Aext 0
  let B := Obstruction.Bext 0
  let X := Obstruction.Xext 0
  let v := Obstruction.expandedColumn 0
  have hRep : Obstruction.expanded 0 = VM F v := Obstruction.expanded_binary 0
  have ha := (Obstruction.expanded_bases 0).1
  have hb := (Obstruction.expanded_bases 0).2
  have hx : X ⊆ A \ B := Obstruction.expanded_prescribed 0
  have hc : X.ncard = 4 := by simpa [X] using Obstruction.expanded_marked_card 0
  have hno : ¬ OrderedExchange (Obstruction.expanded 0) A B X :=
    fun h => Obstruction.expanded_no_serial 0 ((serial_iff_ordered ha hb).mpr h)
  have h := binary_failing_four_exact_length (hRep ▸ ha) (hRep ▸ hb) hx hc (hRep ▸ hno)
  exact ⟨ha,hb,Obstruction.expanded_disjoint 0,hx,hc,hRep.symm ▸ h⟩

end
end BasisExchange.P1.BinaryTypes.FiveTrades
