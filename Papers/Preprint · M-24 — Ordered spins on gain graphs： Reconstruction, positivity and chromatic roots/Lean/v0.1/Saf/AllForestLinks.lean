import Saf.ForestIntervals

open Polynomial
open scoped BigOperators

namespace Saf

variable {V E G : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
  [Fintype E] [LinearOrder E] [Group G]

noncomputable def forestLinkFaces (D : GainDigraph V E G) (B U : Finset E) : Finset (Finset E) := by
  classical
  exact (Finset.univ : Finset E).powerset.filter (fun T => U⊆T ∧ allowedCoreForest D B T)

noncomputable def forestLinkTrees (D : GainDigraph V E G) (B U : Finset E) : Finset (Finset E) := by
  classical
  exact (Finset.univ : Finset E).powerset.filter (fun R => U⊆R ∧ SpanningTree D R ∧ activityCore D R=B)

noncomputable def intervalOptional (D : GainDigraph V E G) (U R : Finset E) : Finset E :=
  internalActivity D R \ U

noncomputable def facesInTreeInterval (D : GainDigraph V E G) (U R : Finset E) : Finset (Finset E) :=
  (intervalOptional D U R).powerset.image (fun L => R \ L)

private theorem optional_subtree (D : GainDigraph V E G) (U R : Finset E) :
    intervalOptional D U R⊆R := fun _ h => (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1

private theorem interval_inverse_difference {R L : Finset E} (hL : L⊆R) : R \ (R \ L)=L := by
  ext e
  simp only [Finset.mem_sdiff]
  exact ⟨fun h => by by_contra hn; exact h.2 ⟨h.1,hn⟩,
    fun h => ⟨hL h,fun hn => hn.2 h⟩⟩

theorem facesInTreeInterval_iff (D : GainDigraph V E G) (U R T : Finset E) (hU : U⊆R) :
    T∈facesInTreeInterval D U R ↔ U⊆T ∧ T⊆R ∧ R \ T⊆internalActivity D R := by
  constructor
  · intro h
    obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp h
    have hL' := Finset.mem_powerset.mp hL
    rw [interval_inverse_difference (hL'.trans (optional_subtree D U R))]
    exact ⟨fun e he => Finset.mem_sdiff.mpr
      ⟨hU he,fun hm => (Finset.mem_sdiff.mp (hL' hm)).2 he⟩,Finset.sdiff_subset,
      hL'.trans Finset.sdiff_subset⟩
  · rintro ⟨hUT,hTR,hI⟩
    refine Finset.mem_image.mpr ⟨R \ T,Finset.mem_powerset.mpr ?_,interval_inverse_difference hTR⟩
    intro e he
    exact Finset.mem_sdiff.mpr ⟨hI he,fun h => (Finset.mem_sdiff.mp he).2 (hUT h)⟩

theorem forestLink_partition (D : GainDigraph V E G) (hD : Connected D) (B U : Finset E)
    (hBU : B⊆U) (hCore : activityCore D B=B) :
    forestLinkFaces D B U=(forestLinkTrees D B U).biUnion (facesInTreeInterval D U) := by
  classical
  ext T
  constructor
  · intro hT
    obtain ⟨hUT,hF,hK⟩ := (Finset.mem_filter.mp hT).2
    let R := firstExtendingTree D hD T hF
    obtain ⟨hTR,hR,_⟩ := firstExtendingTree_spec D hD T hF
    have hI := ((firstExtendingTree_iff D hD T R hF hR).mp rfl).2
    have hc : activityCore D T=B :=
      (activityCore_fiber D B T hF hCore).mpr ⟨hBU.trans hUT,hF,hK⟩
    have hCR := (interval_core_constant D hR.1 hTR hI).symm.trans hc
    exact Finset.mem_biUnion.mpr ⟨R,Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hUT.trans hTR,hR,hCR⟩,
      (facesInTreeInterval_iff D U R T (hUT.trans hTR)).mpr ⟨hUT,hTR,hI⟩⟩
  · intro hT
    obtain ⟨R,hR,hT⟩ := Finset.mem_biUnion.mp hT
    obtain ⟨hUR,hR,hCoreR⟩ := (Finset.mem_filter.mp hR).2
    obtain ⟨hUT,hTR,hI⟩ := (facesInTreeInterval_iff D U R T hUR).mp hT
    have hF := hR.1.mono hTR
    have hEq := (interval_core_constant D hR.1 hTR hI).trans hCoreR
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      hUT,((activityCore_fiber D B T hF hCore).mp hEq).2⟩

theorem forestLink_partition_disjoint (D : GainDigraph V E G) (hD : Connected D) (B U : Finset E) :
    (↑(forestLinkTrees D B U) : Set (Finset E)).PairwiseDisjoint (facesInTreeInterval D U) := by
  classical
  intro R hR S hS hNe
  apply Finset.disjoint_left.mpr
  intro T ht ht'
  obtain ⟨hUR,hRT,_⟩ := (Finset.mem_filter.mp hR).2
  obtain ⟨hUS,hST,_⟩ := (Finset.mem_filter.mp hS).2
  have hR' := (facesInTreeInterval_iff D U R T hUR).mp ht
  have hS' := (facesInTreeInterval_iff D U S T hUS).mp ht'
  let hF := hRT.1.mono hR'.2.1
  have he := (firstExtendingTree_iff D hD T R hF hRT).mpr hR'.2
  have he' := (firstExtendingTree_iff D hD T S hF hST).mpr hS'.2
  exact hNe (he.symm.trans he')

noncomputable def allForestLink (D : GainDigraph V E G) (B U : Finset E) : ℝ[X] :=
  ∑ T∈forestLinkFaces D B U, (Polynomial.X-1)^(Fintype.card V-1-T.card)

private theorem tree_interval_polynomial (D : GainDigraph V E G) (U R : Finset E)
    (hR : SpanningTree D R) :
    (∑ T∈facesInTreeInterval D U R, (Polynomial.X-1 : ℝ[X])^(Fintype.card V-1-T.card)) =
      Polynomial.X^(intervalOptional D U R).card := by
  classical
  let O := intervalOptional D U R
  have hRcard : Fintype.card V-1=R.card := by have := spanningTree_card D R hR; omega
  have hinj : Set.InjOn (fun L : Finset E => R \ L) (↑O.powerset : Set (Finset E)) := by
    intro L hL K hK he
    have hL' := (Finset.mem_powerset.mp hL).trans (optional_subtree D U R)
    have hK' := (Finset.mem_powerset.mp hK).trans (optional_subtree D U R)
    have h := congrArg (fun M => R \ M) he
    rwa [interval_inverse_difference hL',interval_inverse_difference hK'] at h
  rw [facesInTreeInterval,Finset.sum_image (fun L hL K hK he => hinj hL hK he)]
  have hw (L : Finset E) (hL : L∈O.powerset) :
      Fintype.card V-1-(R \ L).card=L.card := by
    have h := Finset.card_sdiff_add_card_eq_card
      ((Finset.mem_powerset.mp hL).trans (optional_subtree D U R))
    omega
  simp_rw [hRcard]
  calc
    _ = ∑ L∈O.powerset, (Polynomial.X-1 : ℝ[X])^L.card := by
      refine Finset.sum_congr rfl (fun L hL => ?_)
      rw [← hRcard,hw L hL]
    _ = ∑ L∈O.powerset, ∏ _e∈L, (Polynomial.X-1 : ℝ[X]) := by simp
    _ = ∏ _e∈O, ((1:ℝ[X])+(Polynomial.X-1)) :=
      (DualityTests.powerset_product_expansion O (fun _ => Polynomial.X-1)).symm
    _ = _ := by simp [show (1:ℝ[X])+(Polynomial.X-1)=Polynomial.X by ring,O]

/-- Exact all-forest link polynomial and coefficientwise positivity. -/
theorem allForestLink_formula (D : GainDigraph V E G) (hD : Connected D) (B U : Finset E)
    (hBU : B⊆U) (hCore : activityCore D B=B) :
    allForestLink D B U=∑ R∈forestLinkTrees D B U, Polynomial.X^(internalActivity D R \ U).card := by
  classical
  unfold allForestLink
  rw [forestLink_partition D hD B U hBU hCore,
    Finset.sum_biUnion (forestLink_partition_disjoint D hD B U)]
  refine Finset.sum_congr rfl (fun R hR => ?_)
  exact tree_interval_polynomial D U R ((Finset.mem_filter.mp hR).2.2.1)

theorem allForestLink_coeff_nonnegative (D : GainDigraph V E G) (hD : Connected D)
    (B U : Finset E) (hBU : B⊆U) (hCore : activityCore D B=B) (i : ℕ) :
    0≤(allForestLink D B U).coeff i := by
  classical
  rw [allForestLink_formula D hD B U hBU hCore,finset_sum_coeff]
  exact Finset.sum_nonneg (fun R _ => by rw [coeff_X_pow]; split <;> norm_num)

end Saf
