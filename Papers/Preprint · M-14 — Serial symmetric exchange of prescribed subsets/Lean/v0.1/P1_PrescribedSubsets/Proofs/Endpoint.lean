import P1_PrescribedSubsets.Proofs.RankPartition
import P1_PrescribedSubsets.Proofs.Replacement

/-! Classical endpoint existence, followed by the reduction from arbitrary
bases to the disjoint prescribed-triple theorem. -/
namespace BasisExchange.P1.Triples
open Set Matroid
open BasisExchange.P1.Partition
variable {E : Type}
set_option maxHeartbeats 4000000

theorem indep_card_le_base {M : Matroid E} {I A : Set E} (hI : M.Indep I)
    (hA : M.IsBase A) (hf : A.Finite) : I.ncard ≤ A.ncard := by
  obtain ⟨J,hJ,hIJ⟩ := hI.exists_isBase_superset
  have hJf := hA.finite_of_finite hf hJ
  exact (ncard_le_ncard hIJ hJf).trans_eq (hJ.ncard_eq_ncard_of_isBase hA)

theorem isBase_of_indep_card_eq {M : Matroid E} {I A : Set E} (hI : M.Indep I)
    (hA : M.IsBase A) (hf : A.Finite) (hc : I.ncard = A.ncard) : M.IsBase I := by
  obtain ⟨J,hJ,hIJ⟩ := hI.exists_isBase_superset
  have hJf := hA.finite_of_finite hf hJ
  have heq : I = J := eq_of_subset_of_ncard_le hIJ (by rw [hc,hJ.ncard_eq_ncard_of_isBase hA]) hJf
  rwa [heq]

/-- The submodular rank inequalities for the two contractions by the
prescribed and fixed parts of a basis. -/
theorem endpoint_feasible {M : Matroid E} {A B X : Set E}
    (hA : M.IsBase A) (hB : M.IsBase B) (hf : A.Finite)
    (hd : Disjoint A B) (hX : X ⊆ A) :
    Partition.Feasible (M ／ (A \ X)) (M ／ X) B := by
  intro U hU
  let C := A \ X
  have hC : C ⊆ A := diff_subset
  have hCf := hf.subset hC
  have hXf := hf.subset hX
  have hBf := hA.finite_of_finite hf hB
  have hUf := hBf.subset hU
  have hdC : Disjoint U C := hd.symm.mono hU hC
  have hdX : Disjoint U X := hd.symm.mono hU hX
  have hCX : Disjoint C X := disjoint_sdiff_left
  have hACX : C ∪ X = A := diff_union_of_subset hX
  have hcard := ncard_union_eq hCX hCf hXf
  rw [hACX] at hcard
  have hCUXU : (U ∪ C) ∩ (U ∪ X) = U := by
    have hh := disjoint_iff_inter_eq_empty.mp hCX
    rw [← union_inter_distrib_left,hh,union_empty]
  have hUCX : (U ∪ C) ∪ (U ∪ X) = U ∪ A := by
    rw [show (U ∪ C) ∪ (U ∪ X) = U ∪ (C ∪ X) by tauto_set,hACX]
  have hAU : M.IsBasis A (U ∪ A) := hA.isBasis_of_subset
    (union_subset (hU.trans hB.subset_ground) hA.subset_ground) subset_union_right
  have hsubmod := rank_submod M (hUf.union hCf) (hUf.union hXf)
  rw [hCUXU,hUCX,rank_basis hAU.isBasis',rank_indep (hB.indep.subset hU),
      ← rank_contract_add M hUf hCf hdC, ← rank_contract_add M hUf hXf hdX,
      rank_indep (hA.indep.subset hC),rank_indep (hA.indep.subset hX)] at hsubmod
  change U.ncard ≤ rank (M ／ C) U + rank (M ／ X) U
  omega

/-- Multiple symmetric exchange (disjoint finite bases). The exchanged
set X is arbitrary in size, and an endpoint is produced by a proved
two-matroid partition theorem. -/
theorem multiple_exchange_disjoint {M : Matroid E} {A B X : Set E}
    (hA : M.IsBase A) (hB : M.IsBase B) (hf : A.Finite)
    (hd : Disjoint A B) (hX : X ⊆ A) :
    ∃ Y : Set E, Y ⊆ B ∧ Y.ncard = X.ncard ∧
      M.IsBase ((A \ X) ∪ Y) ∧ M.IsBase ((B \ Y) ∪ X) := by
  let C := A \ X
  have hBf := hA.finite_of_finite hf hB
  obtain ⟨Y,Z,hYZ,hYZB,hY,hZ⟩ := partition_of_feasible hBf (endpoint_feasible hA hB hf hd hX)
  have hYB : Y ⊆ B := hYZB ▸ subset_union_left
  have hZB : Z ⊆ B := hYZB ▸ subset_union_right
  have hZeq : Z = B \ Y := by rw [← hYZB]; tauto_set
  have hC : C ⊆ A := diff_subset
  have hCf := hf.subset hC
  have hXf := hf.subset hX
  have hYf := hBf.subset hYB
  have hZf := hBf.subset hZB
  have hCY : Disjoint C Y := hd.mono hC hYB
  have hXZ : Disjoint X Z := hd.mono hX hZB
  have hi₁ : M.Indep (Y ∪ C) := ((hA.indep.subset hC).isBasis_self.contract_indep_iff.mp hY).1
  have hi₂ : M.Indep (Z ∪ X) := ((hA.indep.subset hX).isBasis_self.contract_indep_iff.mp hZ).1
  have hn₁ := indep_card_le_base hi₁ hA hf
  have hn₂ := indep_card_le_base hi₂ hA hf
  have hBn := hB.ncard_eq_ncard_of_isBase hA
  have hBC := ncard_union_eq hYZ hYf hZf
  rw [hYZB] at hBC
  have hAC := ncard_union_eq (disjoint_sdiff_left : Disjoint C X) hCf hXf
  rw [show C ∪ X = A from diff_union_of_subset hX] at hAC
  change A.ncard = C.ncard + X.ncard at hAC
  have hnCY := ncard_union_eq hCY.symm hYf hCf
  have hnXZ := ncard_union_eq hXZ.symm hZf hXf
  have heq : Y.ncard = X.ncard := by omega
  have hb₁ := isBase_of_indep_card_eq hi₁ hA hf (by omega)
  have hb₂ := isBase_of_indep_card_eq hi₂ hA hf (by omega)
  exact ⟨Y,hYB,heq,by simpa only [union_comm] using hb₁,hZeq ▸ hb₂⟩

end BasisExchange.P1.Triples
