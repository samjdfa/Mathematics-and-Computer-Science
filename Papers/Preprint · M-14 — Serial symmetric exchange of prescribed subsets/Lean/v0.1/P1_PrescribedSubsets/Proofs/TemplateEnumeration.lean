import P1_PrescribedSubsets.Proofs.BinaryElimination
import P1_PrescribedSubsets.Proofs.TemplateAffine

/-! The labeled parity-subset counts of Appendix A. -/
namespace BasisExchange.P1.BinaryTypes.FiveTrades

open Set Submodule
open scoped BigOperators

abbrev Positions := Fin 4 × Fin 4

def baseTemplate : Finset Type4 := template.toFinset

def reindexType (σ : Equiv.Perm (Fin 4)) : Type4 ≃ Type4 where
  toFun p := (p.1 ∘ σ.symm,p.2 ∘ σ.symm)
  invFun p := (p.1 ∘ σ,p.2 ∘ σ)
  left_inv p := Prod.ext (funext fun i => congrArg p.1 (σ.symm_apply_apply i))
    (funext fun i => congrArg p.2 (σ.symm_apply_apply i))
  right_inv p := Prod.ext (funext fun i => congrArg p.1 (σ.apply_symm_apply i))
    (funext fun i => congrArg p.2 (σ.apply_symm_apply i))

def placedTemplate (σ : Equiv.Perm (Fin 4)) : Finset Type4 :=
  baseTemplate.map (reindexType σ).toEmbedding

def placements : Fin 6 → Equiv.Perm (Fin 4) :=
  ![Equiv.refl _,Equiv.swap 2 0,Equiv.swap 2 1,Equiv.swap 3 0,Equiv.swap 3 1,
    (Equiv.swap 2 0).trans (Equiv.swap 3 1)]

def identitySubsets (T : Finset Type4) (k : ℕ) : Finset (Finset Type4) :=
  (T.powersetCard k).filter fun S => (∑ p ∈ S, entry p) = identity

theorem mem_identitySubsets (T : Finset Type4) (k : ℕ) (S : Finset Type4) :
    S ∈ identitySubsets T k ↔ S ⊆ T ∧ S.card = k ∧ (∑ p ∈ S, entry p) = identity := by
  simp only [identitySubsets,Finset.mem_filter,Finset.mem_powersetCard,and_assoc]

private def reindexMatrix (σ : Equiv.Perm (Fin 4)) : Entries ≃ₗ[F] Entries where
  toFun A ij := A (σ.symm ij.1,σ.symm ij.2)
  invFun A ij := A (σ ij.1,σ ij.2)
  left_inv A := by funext ij; simp
  right_inv A := by funext ij; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem reindexMatrix_identity (σ : Equiv.Perm (Fin 4)) :
    reindexMatrix σ identity = identity := by
  funext ij
  change (if σ.symm ij.1 = σ.symm ij.2 then (1 : F) else 0) = _
  simp [identity,σ.symm.injective.eq_iff]

theorem reindex_sum (σ : Equiv.Perm (Fin 4)) (S : Finset Type4) :
    (∑ p ∈ S.map (reindexType σ).toEmbedding, entry p) = reindexMatrix σ (∑ p ∈ S, entry p) := by
  rw [Finset.sum_map,map_sum]
  rfl

/-- Coordinate permutations give a cardinality-preserving bijection of
the identity-summing subsets of the same size. -/
theorem placed_count (σ : Equiv.Perm (Fin 4)) (k : ℕ) :
    (identitySubsets (placedTemplate σ) k).card = (identitySubsets baseTemplate k).card := by
  let e := reindexType σ
  let g : Finset Type4 ↪ Finset Type4 :=
    ⟨Finset.map e.toEmbedding,Finset.map_injective _⟩
  have hsum (S : Finset Type4) :
      (∑ p ∈ g S, entry p) = identity ↔ (∑ p ∈ S, entry p) = identity := by
    change (∑ p ∈ S.map e.toEmbedding, entry p) = identity ↔ _
    rw [reindex_sum,← reindexMatrix_identity σ]
    exact (reindexMatrix σ).injective.eq_iff
  have hs : (identitySubsets baseTemplate k).map g = identitySubsets (placedTemplate σ) k := by
    ext S
    constructor
    · intro hm
      obtain ⟨D,hD,rfl⟩ := Finset.mem_map.mp hm
      obtain ⟨hsub,hcard,hsumD⟩ := (mem_identitySubsets _ _ _).mp hD
      refine (mem_identitySubsets _ _ _).mpr ⟨?_,?_,(hsum D).mpr hsumD⟩
      · exact Finset.map_subset_map.mpr hsub
      · simpa [g] using hcard
    · intro hm
      let D := S.map e.symm.toEmbedding
      have hD : g D = S := by
        ext p
        simp [g,D]
      refine Finset.mem_map.mpr ⟨D,?_,hD⟩
      obtain ⟨hsub,hcard,hS⟩ := (mem_identitySubsets _ _ _).mp hm
      refine (mem_identitySubsets _ _ _).mpr ⟨?_,?_,(hsum D).mp (hD.symm ▸ hS)⟩
      · apply Finset.map_subset_map.mp (f := e.toEmbedding)
        change g D ⊆ placedTemplate σ
        rwa [hD]
      · simpa [D] using hcard
  rw [← hs,Finset.card_map]

/-- The coefficient table for a single labeled placement. -/
def baseCount (k : ℕ) : ℕ :=
  if k = 8 then 12 else if k = 9 then 28 else if k = 10 then 24
  else if k = 11 then 24 else if k = 12 then 28 else if k = 13 then 12 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem base_counts (k : ℕ) : (identitySubsets baseTemplate k).card = baseCount k := by
  by_cases h : k ≤ 17
  · change ((template.toFinset.powersetCard k).filter _).card = baseCount k
    rw [← affineSupports_eq,affineSupports_card]
    interval_cases k <;> decide +kernel
  · have hcard : baseTemplate.card = 17 := by decide
    have he : identitySubsets baseTemplate k = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨hsub,hS',_⟩ := (mem_identitySubsets _ _ _).mp hS
      have hh := Finset.card_le_card hsub
      omega
    rw [he,Finset.card_empty]
    simp [baseCount,show k ≠ 8 by omega,show k ≠ 9 by omega,
      show k ≠ 10 by omega,show k ≠ 11 by omega,show k ≠ 12 by omega,show k ≠ 13 by omega]

private def flatten (A : Entries) : BitRow 16 := fun i => A (fourSquare i)

private def noIntersectionSpan (i j : Fin 6) : Bool :=
  spanTest 16
    ((placedTemplate (placements i) ∩ placedTemplate (placements j)).toList.map
      (fun p => flatten (entry p))) (flatten identity)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem distinct_placement_nonspanning (i j : Fin 6) (h : i ≠ j) :
    noIntersectionSpan i j = false := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide +kernel

theorem identitySubsets_placement_disjoint (k : ℕ) (i j : Fin 6) (hij : i ≠ j) :
    Disjoint (identitySubsets (placedTemplate (placements i)) k)
      (identitySubsets (placedTemplate (placements j)) k) := by
  refine Finset.disjoint_left.mpr ?_
  intro S hi hj
  obtain ⟨hi,_,hS⟩ := (mem_identitySubsets _ _ _).mp hi
  obtain ⟨hj,_,_⟩ := (mem_identitySubsets _ _ _).mp hj
  have hT : S ⊆ placedTemplate (placements i) ∩ placedTemplate (placements j) :=
    fun p hp => Finset.mem_inter.mpr ⟨hi hp,hj hp⟩
  have htest : noIntersectionSpan i j = true := by
    unfold noIntersectionSpan
    apply (spanTest_iff _ _ _).mpr
    let L : Entries →ₗ[F] BitRow 16 := LinearMap.pi fun a => LinearMap.proj (fourSquare a)
    change L identity ∈ _
    rw [← hS,map_sum]
    apply Submodule.sum_mem
    intro p hp
    apply subset_span
    change L (entry p) ∈ _
    exact List.mem_map.mpr ⟨p,Finset.mem_toList.mpr (hT hp),rfl⟩
  rw [distinct_placement_nonspanning i j hij] at htest
  contradiction

def allIdentitySubsets (k : ℕ) : Finset (Finset Type4) :=
  Finset.univ.biUnion fun i : Fin 6 => identitySubsets (placedTemplate (placements i)) k

/-- The six labeled placements have disjoint identity-summing support
families. Their common coefficient table therefore contributes six times. -/
theorem all_identity_counts (k : ℕ) : (allIdentitySubsets k).card = 6 * baseCount k := by
  unfold allIdentitySubsets
  rw [Finset.card_biUnion]
  · simp [placed_count,base_counts]
  · intro i _ j _ hij
    exact identitySubsets_placement_disjoint k i j hij

theorem appendix_rank_counts :
    (List.range 18).map (fun k => (allIdentitySubsets k).card) =
      [0,0,0,0,0,0,0,0,72,168,144,144,168,72,0,0,0,0] := by
  simp_rw [all_identity_counts]
  decide

end BasisExchange.P1.BinaryTypes.FiveTrades
