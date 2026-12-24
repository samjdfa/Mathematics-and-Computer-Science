import P1_PrescribedSubsets.Proofs.Representation
import Mathlib.Data.Matroid.IndepAxioms
import Mathlib.Data.Matroid.Rank.ENat
import Mathlib.Data.Matroid.Sum
import Mathlib.Data.Finite.Sum

/-! A finite labelled vector matroid. Dependence is dependence of the
indexed vectors, so equal columns are allowed and remain distinct labels. -/
namespace BasisExchange.P1.Represented
open Set Matroid Submodule
variable {E K V : Type} [Field K] [AddCommGroup V] [Module K V]
  [Finite E] [FiniteDimensional K V]
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

theorem indep_span_dim {v : E → V} {I : Set E} (h : LinearIndepOn K v I) :
    Module.finrank K (span K (v '' I)) = I.ncard := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  have he : Set.range (fun i : I => v i.val) = v '' I := by
    ext x; constructor
    · rintro ⟨i,rfl⟩; exact ⟨i.val,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,hi⟩,rfl⟩
  rw [← he,finrank_span_eq_card h,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]

theorem vector_augment {v : E → V} {I J : Set E}
    (hi : LinearIndepOn K v I) (hj : LinearIndepOn K v J)
    (hlt : I.ncard < J.ncard) : ∃ e ∈ J, e ∉ I ∧ LinearIndepOn K v (insert e I) := by
  classical
  by_contra hn
  have hspan : span K (v '' J) ≤ span K (v '' I) := by
    apply span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    by_contra hout
    have hex := (hi.not_mem_span_iff (a := e)).mp hout
    exact hn ⟨e,he,hex.2,hex.1⟩
  have hle := Submodule.finrank_mono hspan
  rw [indep_span_dim hi,indep_span_dim hj] at hle
  omega

noncomputable def vectorMatroid (v : E → V) : Matroid E :=
  (IndepMatroid.ofFinite (finite_univ : (univ : Set E).Finite)
    (LinearIndepOn K v)
    (linearIndepOn_empty K v)
    (by intro I J h hsub; exact h.mono hsub)
    (by intro I J hI hJ hc; exact vector_augment hI hJ hc)
    (by intro I _; exact subset_univ _)).matroid

@[simp] theorem vector_ground (v : E → V) : (vectorMatroid (K := K) v).E = univ := rfl

theorem vector_indep_iff (v : E → V) (I : Set E) :
    (vectorMatroid (K := K) v).Indep I ↔ LinearIndepOn K v I := by
  rw [vectorMatroid,IndepMatroid.matroid_indep_iff,IndepMatroid.ofFinite_indep]

/-- An independent family as large as the dimension is a matroid base. -/
theorem vector_base_of_card {v : E → V} {I : Set E}
    (h : LinearIndepOn K v I) (hc : I.ncard = Module.finrank K V) :
    (vectorMatroid (K := K) v).IsBase I := by
  apply isBase_iff_maximal_indep.mpr
  refine ⟨(vector_indep_iff v I).mpr h,?_⟩
  intro J hJ hIJ
  have hi := (vector_indep_iff v J).mp hJ
  have hle : J.ncard ≤ Module.finrank K V := by
    rw [← indep_span_dim hi]
    exact Submodule.finrank_le _
  have hn := ncard_le_ncard hIJ
  exact (eq_of_subset_of_ncard_le hIJ (by omega)).symm.subset

end BasisExchange.P1.Represented

namespace BasisExchange.P1.Represented
set_option linter.unusedSectionVars false
open Set Matroid
variable {E D K V W : Type} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [Finite E] [Finite D]

/-- Put the two represented matroids in complementary coordinate spaces. -/
def sumColumn (v : E → V) (w : D → W) : E ⊕ D → V × W :=
  Sum.elim (fun a => (v a,0)) (fun b => (0,w b))

theorem sum_column_indep (v : E → V) (w : D → W) (I : Set (E ⊕ D)) :
    LinearIndepOn K (sumColumn v w) I ↔
      LinearIndepOn K v (Sum.inl ⁻¹' I) ∧ LinearIndepOn K w (Sum.inr ⁻¹' I) := by
  let e := (Equiv.subtypeSum (p := fun j => j ∈ I)).symm
  let vl : (Sum.inl ⁻¹' I : Set E) → V := fun i => v i.val
  let wr : (Sum.inr ⁻¹' I : Set D) → W := fun i => w i.val
  let g := Sum.elim (LinearMap.inl K V W ∘ vl) (LinearMap.inr K V W ∘ wr)
  have he : (fun i : I => sumColumn v w i.val) ∘ e = g := by
    funext j; cases j <;> rfl
  change LinearIndependent K (fun i : I => sumColumn v w i.val) ↔
    LinearIndependent K vl ∧ LinearIndependent K wr
  rw [← linearIndependent_equiv' e he]
  constructor
  · intro h
    exact ⟨LinearIndependent.of_comp (LinearMap.inl K V W)
      (h.comp Sum.inl Sum.inl_injective),
      LinearIndependent.of_comp (LinearMap.inr K V W)
      (h.comp Sum.inr Sum.inr_injective)⟩
  · rintro ⟨hv,hw⟩
    exact linearIndependent_inl_union_inr' hv hw

theorem vector_sum (v : E → V) (w : D → W) :
    (vectorMatroid (K := K) v).sum (vectorMatroid (K := K) w) =
      vectorMatroid (K := K) (sumColumn v w) := by
  apply Matroid.ext_indep
  · simp only [sum_ground,vector_ground]
    ext x; cases x <;> simp
  · intro I _
    rw [sum_indep_iff,vector_indep_iff,vector_indep_iff,vector_indep_iff,sum_column_indep]

end BasisExchange.P1.Represented
