import P1_PrescribedSubsets.Proofs.DeletionFixedPoint

namespace BasisExchange.P1.BinaryTypes

open Set Submodule
open scoped BigOperators Classical

variable {E : Type} {X : Set E} [Fintype X]

noncomputable def entryFunctional (x y : X → F) : (X × X → F) →ₗ[F] F :=
  ∑ i : X, ∑ j : X, (x i*y j) • LinearMap.proj (i,j)

theorem entryFunctional_apply (x y : X → F) (A : X × X → F) :
    entryFunctional x y A = ∑ i : X, ∑ j : X, x i*y j*A (i,j) := by
  simp [entryFunctional,LinearMap.sum_apply,smul_eq_mul]

theorem entryFunctional_delta (x y : X → F) :
    entryFunctional x y (delta X) = ∑ i, x i*y i := by
  rw [entryFunctional_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [delta,mul_ite,eq_comm]

theorem entryFunctional_outer (x y : X → F) (p : Pair X) :
    entryFunctional x y (outer p) = (∑ i, x i*p.1 i)*(∑ j, y j*p.2 j) := by
  rw [entryFunctional_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [outer]
  ring

/-- When the two normals have nonzero dot product, removing all
completions of a reachable triple already excludes the identity.
This certificate is independent of the other pool deletions. -/
theorem bad_of_normal_pair (R : Family X) (S : Set (Pair X))
    (x y : X → F) (hxy : (∑ i, x i*y i) ≠ 0)
    (complete : ∀ d : Pair X, (∑ i, x i*d.1 i) ≠ 0 → (∑ j, y j*d.2 j) ≠ 0 →
      Chain X 4 X (insert d S)) : bad R S := by
  have hle : span F (outer '' pool R S) ≤ LinearMap.ker (entryFunctional x y) := by
    apply span_le.mpr
    rintro _ ⟨d,hd,rfl⟩
    rw [LinearMap.mem_ker,entryFunctional_outer,mul_eq_zero]
    by_contra! h
    exact hd.2.2 (complete d h.1 h.2)
  intro h
  have hz := hle h
  rw [LinearMap.mem_ker,entryFunctional_delta] at hz
  exact hxy hz

variable [DecidableEq X] [DecidableEq (Pair X)]

/-- Only tests containing the new type need to be accessed once
the old set's subsets have been checked. In particular, a triple
pool is the intersection of one singleton, three pair and three
triple lookup masks before completions are removed. -/
theorem smallNonempty_insert_subset (R : FiniteFamily X) (S : Finset (Pair X)) (d : Pair X) :
    smallNonempty (insert d S) ⊆ R ↔
      smallNonempty S ⊆ R ∧ ∀ T ⊆ S, T.card ≤ 2 → insert d T ∈ R := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro T hT
      obtain ⟨ht,hn,hc⟩ := Finset.mem_filter.mp hT
      exact h (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp ht).trans (Finset.subset_insert _ _)),hn,hc⟩)
    · intro T ht hc
      apply h
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,Finset.insert_nonempty _ _,?_⟩
      · exact Finset.insert_subset_insert _ ht
      · have h' := Finset.card_insert_le d T
        omega
  · rintro ⟨hS,hinsert⟩ T hT
    obtain ⟨ht,hn,hc⟩ := Finset.mem_filter.mp hT
    have hsub := Finset.mem_powerset.mp ht
    by_cases hd : d ∈ T
    · have he : T.erase d ⊆ S := by
        intro p hp
        exact (Finset.mem_insert.mp (hsub (Finset.mem_erase.mp hp).2)).resolve_left
          (Finset.mem_erase.mp hp).1
      have hc' := Finset.card_erase_of_mem hd
      rw [← Finset.insert_erase hd]
      exact hinsert _ he (by omega)
    · apply hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,hn,hc⟩
      intro p hp
      exact (Finset.mem_insert.mp (hsub hp)).resolve_left (fun h => hd (h ▸ hp))

def localizedPool (completes : Finset (Pair X) → Bool) (U : Finset (Pair X))
    (R : FiniteFamily X) (S : Finset (Pair X)) : Finset (Pair X) :=
  if smallNonempty S ⊆ R then
    let tests := S.powersetCard 0 ∪ S.powersetCard 1 ∪ S.powersetCard 2
    U.filter fun d => (∀ T ∈ tests, insert d T ∈ R) ∧ completes (insert d S) = false
  else ∅

theorem localizedPool_eq (completes : Finset (Pair X) → Bool) (U : Finset (Pair X))
    (R : FiniteFamily X) (S : Finset (Pair X)) :
    localizedPool completes U R S = finitePool completes U R S := by
  ext d
  rw [finitePool,Finset.mem_filter,smallNonempty_insert_subset]
  have hsmall (T : Finset (Pair X)) :
      T ∈ S.powersetCard 0 ∪ S.powersetCard 1 ∪ S.powersetCard 2 ↔ T ⊆ S ∧ T.card ≤ 2 := by
    simp only [Finset.mem_union,Finset.mem_powersetCard]
    omega
  by_cases hs : smallNonempty S ⊆ R
  · simp [localizedPool,hs,hsmall,and_imp]
  · simp [localizedPool,hs]

end BasisExchange.P1.BinaryTypes
