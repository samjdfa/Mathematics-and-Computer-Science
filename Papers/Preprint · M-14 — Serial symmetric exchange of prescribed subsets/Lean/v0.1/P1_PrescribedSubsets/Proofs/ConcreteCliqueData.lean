import P1_PrescribedSubsets.Proofs.PivotCliques
import P1_PrescribedSubsets.Proofs.TemplateEnumeration

/-! The compact graph certificate is a list of maximal-clique labels.
Graph invariants below are recomputed from those labels. Identifying
this graph with the deletion fixed point is a separate obligation. -/
namespace BasisExchange.P1.BinaryTypes.FiveTrades

open Set Submodule

abbrev Labels := Fin 225
abbrev CoordinateSet := (univ : Set (Fin 4))
abbrev CanonicalType := Pair CoordinateSet

def word4 (a : Fin 15) (j : Fin 4) : F :=
  if (a.val+1).testBit j.val then 1 else 0

theorem word4_injective : Function.Injective word4 := by decide +kernel
private theorem word4_nonzero (a : Fin 15) : word4 a ≠ 0 := by fin_cases a <;> decide

def labelLeft (a : Labels) : Fin 15 := ⟨a.val/15, by have := a.isLt; omega⟩
def labelRight (a : Labels) : Fin 15 := ⟨a.val%15, by omega⟩

def decodeLabel : Labels ↪ CanonicalType where
  toFun a := (word4 (labelLeft a) ∘ canonicalCoordinates.symm,
    word4 (labelRight a) ∘ canonicalCoordinates.symm)
  inj' a b h := by
    have h₁ : labelLeft a = labelLeft b := word4_injective
      (funext fun j => congrFun (congrArg Prod.fst h) (canonicalCoordinates j))
    have h₂ : labelRight a = labelRight b := word4_injective
      (funext fun j => congrFun (congrArg Prod.snd h) (canonicalCoordinates j))
    apply Fin.ext
    have h₁' := congrArg Fin.val h₁
    have h₂' := congrArg Fin.val h₂
    change a.val/15 = b.val/15 at h₁'
    change a.val%15 = b.val%15 at h₂'
    omega

theorem decodeLabel_nonzero (a : Labels) : decodeLabel a ∈ nonzero CoordinateSet := by
  change (decodeLabel a).1 ∈ univ \ {0} ∧ (decodeLabel a).2 ∈ univ \ {0}
  simp only [mem_diff,mem_univ,mem_singleton_iff,true_and]
  refine ⟨fun h => word4_nonzero (labelLeft a) ?_,fun h => word4_nonzero (labelRight a) ?_⟩
  · funext j
    exact congrFun h (canonicalCoordinates j)
  · funext j
    exact congrFun h (canonicalCoordinates j)

def cliqueLabels : List (List Labels) :=
  [[13,27,55,111], [97,153,181,195],
   [13,27,55,97,100,102,103], [13,27,111,153,156,162,163],
   [13,97,103,153,163,181,193], [13,55,111,181,186,190,193],
   [111,153,156,181,186,195,201], [55,97,100,181,190,195,205],
   [27,97,102,153,162,195,207], [27,55,111,195,201,205,207],
   [13,27,47,92,97,102,103,107,152,153,162,163,165,166,167,177,178],
   [13,23,53,75,81,82,83,88,111,153,156,158,163,181,186,188,193],
   [13,19,55,94,97,100,103,109,135,138,139,145,148,181,184,190,193],
   [11,26,33,36,37,40,41,55,111,181,186,190,191,195,201,205,206],
   [9,27,54,61,66,67,69,72,111,153,156,159,162,195,201,204,207],
   [5,27,55,95,97,100,102,110,121,123,125,130,132,195,200,205,207]]

def labelCliques : Finset (Finset Labels) := (cliqueLabels.map List.toFinset).toFinset

def labelVertices : Finset Labels := labelCliques.biUnion id

def labelEdges : Finset (Finset Labels) := labelCliques.biUnion fun C => C.powersetCard 2

def recordedVertices : Finset CanonicalType := labelVertices.map decodeLabel

def recordedEdges : Finset (Finset CanonicalType) :=
  labelEdges.image (Finset.map decodeLabel)

def recordedGraph : FiniteFamily CoordinateSet :=
  recordedEdges ∪ recordedVertices.image (fun p => {p})

def recordedCliques : Finset (Finset CanonicalType) :=
  labelCliques.image (Finset.map decodeLabel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recorded_vertex_edge_counts : recordedVertices.card = 74 ∧ recordedEdges.card = 780 := by
  rw [recordedVertices,Finset.card_map,recordedEdges,
    Finset.card_image_of_injective _ (Finset.map_injective decodeLabel)]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recorded_clique_size_counts (k : ℕ) :
    (recordedCliques.filter (fun C => C.card = k)).card =
      if k = 4 then 2 else if k = 7 then 8 else if k = 17 then 6 else 0 := by
  have h (C : Finset CanonicalType) (hC : C ∈ recordedCliques) :
      C.card = 4 ∨ C.card = 7 ∨ C.card = 17 := by
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    rw [Finset.card_map]
    exact (show ∀ U ∈ labelCliques, U.card = 4 ∨ U.card = 7 ∨ U.card = 17 from by
      decide +kernel) _ hD
  by_cases h4 : k = 4
  · subst k; decide +kernel
  by_cases h7 : k = 7
  · subst k; decide +kernel
  by_cases h17 : k = 17
  · subst k; decide +kernel
  simp only [h4,h7,h17,if_false]
  suffices he : recordedCliques.filter (fun C => C.card = k) = ∅ by rw [he,Finset.card_empty]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro C hC
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hC
  rcases h C h₁ with e | e | e <;> omega

private def coordinateEntries : Fin 16 ≃ CoordinateSet × CoordinateSet :=
  fourSquare.trans (canonicalCoordinates.prodCongr canonicalCoordinates)

def recordedSpanning : Finset (Finset CanonicalType) :=
  recordedCliques.filter fun C => poolSpanTest coordinateEntries C = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recorded_spanning_are_templates :
    recordedSpanning = ((templatePlacements canonicalCoordinates).map templateSet).toFinset := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recorded_spanning_counts :
    (recordedSpanning.filter (fun C => C.card = 4)).card = 0 ∧
      (recordedSpanning.filter (fun C => C.card = 7)).card = 0 ∧
      (recordedSpanning.filter (fun C => C.card = 17)).card = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recorded_pivot_enumeration :
    pivotCliques recordedVertices recordedGraph recordedVertices.card ∅ recordedVertices =
      recordedCliques := by
  decide +kernel

theorem mem_recordedCliques (C : Finset CanonicalType) :
    C ∈ recordedCliques ↔ IsMaximalClique recordedVertices recordedGraph C := by
  rw [← recorded_pivot_enumeration]
  constructor
  · exact pivotCliques_sound _ _ _ _ _ (Finset.empty_subset _)
      (fun a ha => (Finset.notMem_empty a ha).elim) (Finset.Subset.rfl)
  · intro h
    apply pivotCliques_complete _ _ _ _ _ le_rfl (Finset.Subset.rfl)
      h (Finset.empty_subset _) (by simpa using h.1)
    intro a ha
    refine ⟨Finset.notMem_empty _,?_⟩
    have hm : ({a} : Finset CanonicalType) ∈ recordedGraph :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨a,ha,rfl⟩))
    simp [canInsert,adjacent,hm]

theorem recorded_cover (C : Finset CanonicalType)
    (hC : C ⊆ recordedVertices) (hclique : cliqueFinite recordedGraph C)
    (hSpan : delta CoordinateSet ∈ span F (outer '' (↑C : Set CanonicalType))) :
    ∃ b ∈ templatePlacements canonicalCoordinates, C ⊆ templateSet b := by
  obtain ⟨D,hCD,hD⟩ := maximalClique_extension recordedVertices recordedGraph C hC hclique
  have hs := (poolSpanTest_iff coordinateEntries D).mpr
    (span_mono (image_mono (Finset.coe_subset.mpr hCD)) hSpan)
  have hD' : D ∈ recordedSpanning :=
    Finset.mem_filter.mpr ⟨(mem_recordedCliques D).mpr hD,hs⟩
  rw [recorded_spanning_are_templates] at hD'
  obtain ⟨b,hb,hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hD')
  exact ⟨b,hb,hCD.trans (hEq ▸ Finset.Subset.rfl)⟩

/-- Only graph containment is needed to transfer the successful cover
from the recorded graph to a sound deletion run. -/
theorem cover_from_recorded_graph {R : FiniteFamily CoordinateSet}
    (run : Run CoordinateSet (asFamily R))
    (hgraph : ∀ S ∈ R, S.card ≤ 2 → S.Nonempty → S ∈ recordedGraph)
    (hvertices : survivorsIn R ⊆ recordedVertices)
    {H : Set CanonicalType} (hH : candidate H) :
    ∃ b ∈ templatePlacements canonicalCoordinates, H ⊆ (↑(templateSet b) : Set CanonicalType) := by
  classical
  let C := H.toFinset
  have hC : (↑C : Set CanonicalType) = H := Set.coe_toFinset _
  have hs := deletion_sound hH run
  have hac (a b : CanonicalType) (ha : a ∈ C) (hb : b ∈ C) :
      insert a {b} ∈ R := by
    have hrel := clique_of_run hH run a (hC ▸ ha) b (hC ▸ hb)
    obtain ⟨T,hT,he⟩ := hrel
    have hEq : T = insert a {b} := Finset.coe_injective (by simpa using he)
    exact hEq ▸ hT
  have hverts : C ⊆ recordedVertices := by
    intro a ha
    apply hvertices
    apply Finset.mem_filter.mpr
    exact ⟨by rw [← nonzeroUniverse_coe]; exact hH.1 (hC ▸ ha),by simpa using hac a a ha ha⟩
  have hc : cliqueFinite recordedGraph C := by
    intro a ha b hb
    have hcard := Finset.card_insert_le a ({b} : Finset CanonicalType)
    exact hgraph _ (hac a b ha hb) (by simpa using hcard) (Finset.insert_nonempty _ _)
  obtain ⟨b,hb,he⟩ := recorded_cover C hverts hc (by simpa only [hC] using hH.2.1)
  exact ⟨b,hb,hC ▸ Finset.coe_subset.mpr he⟩

end BasisExchange.P1.BinaryTypes.FiveTrades
