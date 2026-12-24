import P1_PrescribedSubsets.Proofs.TemplateSurvival

namespace BasisExchange.P1.BinaryTypes

open Set Submodule
open scoped Classical

variable {E : Type} [Fintype E] {X : Set E} [DecidableEq X] [DecidableEq (Pair X)]

/-- The branch search is complete as well as sound. The lists consist
of candidate singleton survivors, compatible with the selected prefix. -/
theorem coverSearch_complete {n : ℕ} (e : Fin n ≃ X × X)
    (templates : List (Finset (Pair X))) (R : FiniteFamily X)
    (U : Finset (Pair X))
    (cover : ∀ C : Finset (Pair X), C ⊆ U → cliqueFinite R C →
      delta X ∈ span F (outer '' (↑C : Set (Pair X))) → ∃ T ∈ templates, C ⊆ T)
    (picked : Finset (Pair X)) (rest : List (Pair X))
    (hU : picked ∪ rest.toFinset ⊆ U)
    (hc : cliqueFinite R picked)
    (hrest : ∀ p ∈ rest, {p} ∈ R ∧ ∀ q ∈ picked, adjacent R p q = true) :
    coverSearch e templates R picked rest = true := by
  induction h : rest.length using Nat.strong_induction_on generalizing rest picked with
  | h l ih =>
    rw [coverSearch]
    split_ifs with hn hf
    · rfl
    · rfl
    · cases rest with
      | nil =>
        have hs : poolSpanTest e picked = true := by
          cases he : poolSpanTest e picked <;> simp_all
        obtain ⟨T,hT,hsub⟩ := cover picked (by simpa using hU) hc ((poolSpanTest_iff e _).mp hs)
        have he : fitsSome templates (picked ∪ ([] : List (Pair X)).toFinset) = true :=
          List.any_eq_true.mpr ⟨T,hT,by simpa using decide_eq_true_eq.mpr hsub⟩
        exact (hf he).elim
      | cons p more =>
        have hp := hrest p List.mem_cons_self
        have hle : more.length < l := by simp at h; omega
        apply Bool.and_eq_true.mpr
        constructor
        · apply ih more.length hle picked more ?_ hc ?_ rfl
          · exact (Finset.union_subset_union (Finset.Subset.rfl)
              (fun q hq => List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hq)))).trans hU
          · exact fun q hq => hrest q (List.mem_cons_of_mem _ hq)
        · let next := more.filter (adjacent R p)
          have hlen : next.length < l := (List.length_filter_le ..).trans_lt hle
          apply ih next.length hlen (insert p picked) next ?_ ?_ ?_ rfl
          · intro q hq
            rcases Finset.mem_union.mp hq with hq | hq
            · rcases Finset.mem_insert.mp hq with rfl | hm
              · exact hU (Finset.mem_union_right _
                  (List.mem_toFinset.mpr List.mem_cons_self))
              · exact hU (Finset.mem_union_left _ hm)
            · exact hU (Finset.mem_union_right _ (List.mem_toFinset.mpr
                (List.mem_cons_of_mem _ (List.mem_filter.mp (List.mem_toFinset.mp hq)).1)))
          · apply (cliqueFinite_insert_iff R picked p).mpr
            exact ⟨hc,Bool.and_eq_true.mpr ⟨by simpa [adjacent] using hp.1,
              List.all_eq_true.mpr fun q hq => hp.2 q (Finset.mem_toList.mp hq)⟩⟩
          · intro q hq
            obtain ⟨hm,ha⟩ := List.mem_filter.mp hq
            obtain ⟨hs,hc'⟩ := hrest q (List.mem_cons_of_mem _ hm)
            refine ⟨hs,fun a ha' => ?_⟩
            rcases Finset.mem_insert.mp ha' with rfl | hpa
            · unfold adjacent at ha ⊢
              rwa [Finset.pair_comm]
            · exact hc' a hpa

namespace FiveTrades

/-- The closed projection calculation on the manuscript's eight
deletion batches. It is expressed as kernel reduction of the
executable reflected test. -/
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem concrete_graph_projection : graphProjectionCheck 8 = true := by
  decide +kernel

theorem concrete_survivor_counts :
    (survivorsIn (manuscriptFamily 8)).card = 74 ∧
      ((manuscriptFamily 8).filter (fun S => S.card = 2)).card = 780 :=
  canonical_counts_of_projection 8 concrete_graph_projection

private theorem saturate_below_manuscript (k : ℕ) :
    saturatedFamily replayCoordinates completesTest nonzeroUniverse ⊆ manuscriptFamily k := by
  let U : Finset CanonicalType := nonzeroUniverse
  let T := saturatedFamily replayCoordinates completesTest U
  induction k with
  | zero => exact saturatedFamily_subset_initial _ _ _
  | succ k ih =>
    rw [manuscriptFamily,Function.iterate_succ_apply']
    apply fixed_subset_after_deletions replayCoordinates completesTest U
      (⟨canonicalCoordinates 0⟩ : Nonempty CoordinateSet) (saturatedFamily_fixed _ _ _) ih
    intro S hS hGone
    have hBad : ¬ ∀ D ∈ smallNonempty S,
        poolSpanTest replayCoordinates (manuscriptPool U (manuscriptFamily k) D) = true := fun h =>
      hGone (Finset.mem_filter.mpr ⟨hS,h⟩)
    push_neg at hBad
    obtain ⟨D,hD,hf⟩ := hBad
    obtain ⟨hsub,hn,hc⟩ := Finset.mem_filter.mp hD
    refine ⟨D,Finset.mem_powerset.mp hsub,hn,hc,?_⟩
    cases hp : poolSpanTest replayCoordinates (finitePool completesTest U (manuscriptFamily k) D)
    · rfl
    · exfalso
      apply hf
      apply (poolSpanTest_iff _ _).mpr
      apply span_mono (image_mono (abstract_pool_subset_manuscript U _ nonzeroUniverse_coe D))
      rw [← finitePool_coe completesTest completesTest_iff U nonzeroUniverse_coe]
      exact (poolSpanTest_iff _ _).mp hp

/-- This is the successful canonical-cover assertion used by the
classification and exchange corollaries. The original checker may
use the stronger any-order completion test. -/
theorem canonical_successful_cover :
    canonicalCertificate ((initialFinite (nonzeroUniverse : Finset CanonicalType)).card) = true := by
  let k := (initialFinite (nonzeroUniverse : Finset CanonicalType)).card
  let R := classificationRounds canonicalCoordinates k
  let U := survivorsIn R
  have hr : R = saturatedFamily replayCoordinates completesTest nonzeroUniverse := by
    simp [R,k,classificationRounds,saturatedFamily,untilStable_eq_iterate,replayCoordinates]
  have hsub : R ⊆ manuscriptFamily 8 := hr.symm ▸ saturate_below_manuscript 8
  obtain ⟨hv,he⟩ := manuscript_graph_of_check 8 concrete_graph_projection
  have hU : U ⊆ recordedVertices := by
    intro p hp
    apply hv ▸ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hp).1,hsub (Finset.mem_filter.mp hp).2⟩
  apply coverSearch_complete (U := U)
  · intro C hC hc hs
    have h' : cliqueFinite recordedGraph C := by
      intro a ha b hb
      by_cases h : a = b
      · subst b
        simpa using (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
          ⟨a,hU (hC ha),rfl⟩)) : ({a} : Finset CanonicalType) ∈ recordedGraph)
      · have hcard : (insert a {b} : Finset CanonicalType).card = 2 := by simp [h]
        have hE : (insert a {b} : Finset CanonicalType) ∈ recordedEdges := he ▸
          Finset.mem_filter.mpr ⟨hsub (hc a ha b hb),hcard⟩
        exact Finset.mem_union.mpr (Or.inl hE)
    obtain ⟨b,hb,h⟩ := recorded_cover C (hC.trans hU) h' hs
    exact ⟨templateSet b,List.mem_map.mpr ⟨b,hb,rfl⟩,h⟩
  · simp
  · intro a ha
    simp at ha
  · intro p hp
    exact ⟨(Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2,by simp⟩

end FiveTrades
end BasisExchange.P1.BinaryTypes
