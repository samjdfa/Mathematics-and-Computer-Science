import P1_PrescribedSubsets.Proofs.Coordinates
/-! Compute the trace on a tight part without choosing a quotient basis.
Write P for the projection onto X along A minus X. For the tight part L,
the projected columns indexed by Y intersect L and their B-coordinates
give dual bases on the smaller image. -/
namespace BasisExchange.P1.Coordinates
open Set Matroid Submodule Represented Cut Serial
noncomputable section
open scoped Classical
variable {E K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype E]
  [FiniteDimensional K V] {v : E → V} {A B X Y L : Set E} {d : E}
  {f g : E → V →ₗ[K] K}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

theorem span_count (K : Type) [Field K] [Module K V] (w : E → V) (S : Set E) :
    Module.finrank K (span K (w '' S)) ≤ S.ncard ∧
    (Module.finrank K (span K (w '' S)) = S.ncard → LinearIndepOn K w S) := by
  letI : Fintype (w '' S) := (Set.toFinite _).fintype
  have hh := finrank_span_le_card (R := K) (w '' S)
  rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at hh
  refine ⟨hh.trans ncard_image_le,?_⟩
  intro he
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,← he]
  have eq : range (fun i : S => w i.val) = w '' S := by
    ext x; exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.property,h⟩,fun ⟨i,h,e⟩ => ⟨⟨i,h⟩,e⟩⟩
  rw [eq]; rfl

theorem project_kill {S T : Set E} {P : V →ₗ[K] V}
    (h : ∀ i ∈ T, P (v i) = 0) {w : V} (hw : w ∈ span K (v '' (S ∪ T))) :
    P w ∈ span K ((P ∘ v) '' S) := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i,hi,rfl⟩ := hw
    rcases hi with hi | hi
    · exact subset_span ⟨i,hi,rfl⟩
    · rw [h i hi]; exact zero_mem _
  | zero => simp
  | add _ _ _ _ h g => rw [map_add]; exact add_mem h g
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem invariant_span (hb : (VM K v).IsBase B) (hf : Coord K v A f)
    (hx : X ⊆ A \ B) (hl : L ⊆ B \ {d}) (hg : Good (VM K v) A B X Y)
    (hu : insert d L ⊆ (VM K v).closure ((Y ∩ L) ∪ (A \ X)))
    (hw : L ⊆ (VM K v).closure ((L \ Y) ∪ X)) :
    let P := proj v f X
    (∀ i ∈ insert d L, P (v i) ∈ span K ((P ∘ v) '' (Y ∩ L))) ∧
    span K ((P ∘ v) '' (Y ∩ L)) ≤ span K (v '' L) ∧
    LinearIndepOn K (P ∘ v) (Y ∩ L) := by
  let P := proj v f X
  let Q : V →ₗ[K] V := LinearMap.id - P
  let S := span K (v '' L)
  let U := span K ((P ∘ v) '' (Y ∩ L))
  let W := span K ((Q ∘ v) '' (L \ Y))
  have hxa := hx.trans (diff_subset : A \ B ⊆ A)
  have hlB := hl.trans (diff_subset : B \ {d} ⊆ B)
  have hp : ∀ i ∈ insert d L, P (v i) ∈ U := by
    intro i hi
    have hsub : (Y ∩ L) ∪ (A \ X) ⊆ (A \ X) ∪ Y :=
      union_subset (inter_subset_left.trans subset_union_right) subset_union_left
    apply project_kill _ (in_span (hg.1.indep.subset hsub) (hu hi))
    intro j hj
    exact (proj_col hf hxa hj.1).trans (if_neg hj.2)
  have hq : ∀ i ∈ L, Q (v i) ∈ W := by
    intro i hi
    have hsub : (L \ Y) ∪ X ⊆ (B \ Y) ∪ X := union_subset_union (fun _ h => ⟨hlB h.1,h.2⟩) Subset.rfl
    apply project_kill _ (in_span (hg.2.indep.subset hsub) (hw hi))
    intro j hj
    change v j - proj v f X (v j) = 0
    rw [proj_col hf hxa (hxa hj),if_pos hj,sub_self]
  have hle : S ≤ U ⊔ W := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact mem_sup.mpr ⟨P (v i),hp i (Or.inr hi),Q (v i),hq i hi,add_sub_cancel _ _⟩
  have he : Module.finrank K S = L.ncard :=
    indep_span_dim ((vector_indep_iff _ _).mp (hb.indep.subset hlB))
  have hdim := Submodule.finrank_mono hle
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
  have h1 : Module.finrank K U ≤ (Y ∩ L).ncard := (span_count K (P ∘ v) (Y ∩ L)).1
  have h2 : Module.finrank K W ≤ (L \ Y).ncard := (span_count K (Q ∘ v) (L \ Y)).1
  have hc := ncard_inter_add_ncard_diff_eq_ncard L Y
  rw [inter_comm] at hc
  have heq : S = U ⊔ W := Submodule.eq_of_le_of_finrank_le hle (by omega)
  refine ⟨hp,show U ≤ S by rw [heq]; exact le_sup_left,?_⟩
  apply (span_count K (P ∘ v) (Y ∩ L)).2
  change Module.finrank K U = _
  omega

theorem partial_trace (hb : (VM K v).IsBase B) (hf : Coord K v A f) (hg : Coord K v B g)
    (hx : X ⊆ A \ B) (hl : L ⊆ B \ {d}) (hy : Good (VM K v) A B X Y)
    (hu : insert d L ⊆ (VM K v).closure ((Y ∩ L) ∪ (A \ X)))
    (hw : L ⊆ (VM K v).closure ((L \ Y) ∪ X)) (hd : d ∈ B) :
    g d (proj v f X (v d)) = 0 ∧
    sumOn L (fun i => g i (proj v f X (v i))) = ((Y ∩ L).ncard : K) := by
  let P := proj v f X
  obtain ⟨hp,hsub,hi⟩ := invariant_span hb hf hx hl hy hu hw
  have hlB := hl.trans (diff_subset : B \ {d} ⊆ B)
  obtain ⟨D,hD,hZD⟩ := ((vector_indep_iff _ _).mpr hi).exists_isBase_superset
  obtain ⟨a,ha⟩ := coords hD
  constructor
  · exact span_zero (v := v) (S := L) (fun i hii => (hg d hd i (hlB hii)).trans
      (if_neg (Ne.symm (hl hii).2))) (hsub (hp d (mem_insert d L)))
  · apply trace_sum (u := P ∘ v) (g := fun j => (a j).comp P)
    · intro i hii
      exact (expand ha hZD (hp i (Or.inr hii))).symm
    · intro j hj
      exact expand hg hlB (hsub (hp j (Or.inr hj.2)))
    · intro j hj
      have hh : P (P (v j)) = P (v j) := by
        have hmem : P (v j) ∈ span K (v '' X) := by
          rw [show P = proj v f X from rfl,proj_apply,sumOn]
          apply Submodule.sum_mem
          intro i hi
          exact Submodule.smul_mem _ _ (subset_span ⟨i,mem_toFinset.mp hi,rfl⟩)
        rw [show P = proj v f X from rfl,proj_apply]
        exact expand hf (hx.trans diff_subset) hmem
      change a j (P (P (v j))) = 1
      rw [hh]
      exact (ha j (hZD hj) j (hZD hj)).trans (if_pos rfl)
end
end BasisExchange.P1.Coordinates
