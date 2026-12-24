import P1_PrescribedSubsets.Proofs.MinorTest
/-! Sufficiency in Theorem A.1. In fact complementarity of the two planes
is unnecessary here. Only the sum of their dimensions matters. -/
namespace BasisExchange.P1.Appendix
open Set Matroid Submodule Represented Cut Serial Coordinates Minors
noncomputable section
open scoped Classical
variable {E K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype E]
  [FiniteDimensional K V] {v : E → V} {A B X Y : Set E} {f g : E → V →ₗ[K] K}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

theorem in_plane_le {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (P : Submodule K W) {u : E → W} (h : LinearIndepOn K u Y) :
    (Y ∩ u ⁻¹' (P : Set W)).ncard ≤ Module.finrank K P := by
  rw [← indep_span_dim (h.mono (inter_subset_left : Y ∩ u ⁻¹' (P : Set W) ⊆ Y))]
  exact Submodule.finrank_mono (span_le.mpr (by rintro _ ⟨i,hi,rfl⟩; exact hi.2))

theorem endpoint_count (ha : (VM K v).IsBase A)
    (hx : X ⊆ A \ B) (hy : Y ⊆ B \ A) (hs : Good (VM K v) A B X Y) :
    X.ncard = Y.ncard := by
  have hd : Disjoint (A \ X) Y := disjoint_left.mpr fun _ h h' => (hy h').2 h.1
  have he := hs.1.ncard_eq_ncard_of_isBase ha
  rw [ncard_union_eq hd] at he
  have ht := ncard_diff_add_ncard_of_subset (hx.trans diff_subset)
  omega

theorem plane_separation (ha : (VM K v).IsBase A) (hb : (VM K v).IsBase B)
    (hf : Coord K v A f) (hg : Coord K v B g) (hx : X ⊆ A \ B)
    (P Q : Submodule K (X → K))
    (hd : Module.finrank K P + Module.finrank K Q ≤ X.ncard)
    (ht : ∀ i ∈ B \ A, out v f X i ≠ 0 → row v g X i ≠ 0 →
      (out v f X i ∈ P ∨ row v g X i ∈ Q) ∧
      (∀ j : X, out v f X i j ≠ 0 → row v g X i j ≠ 0 →
        out v f X i ∈ P ∧ row v g X i ∈ Q)) :
    Separated (VM K v) A B X := by
  intro Y hy hs x hxx b hby step
  have he := endpoint_count ha hx hy hs
  obtain ⟨h1,h2⟩ := (two_minors ha hb hf hg hx hy he).mp hs
  have hu := outputs_indep he h1
  have hv := rows_indep h2
  let L := Y ∩ out v f X ⁻¹' (P : Set (X → K))
  let R := Y ∩ row v g X ⁻¹' (Q : Set (X → K))
  have hi (i : E) (hiy : i ∈ Y) :=
    ht i (hy hiy) (hu.ne_zero hiy) (hv.ne_zero hiy)
  have heq : L ∪ R = Y := by
    refine Subset.antisymm (union_subset inter_subset_left inter_subset_left) ?_
    intro i hiy
    exact (hi i hiy).1.elim (fun h => Or.inl ⟨hiy,h⟩) (fun h => Or.inr ⟨hiy,h⟩)
  have hh := (hi b hby).2 ⟨x,hxx⟩ (first_support ha hf (hx hxx).1 (hy hby).2 step.1)
    (first_support hb hg (hy hby).1 (hx hxx).2 step.2)
  have hp : 0 < (L ∩ R).ncard := (ncard_pos (toFinite _)).mpr ⟨b,⟨hby,hh.1⟩,hby,hh.2⟩
  have hl : L.ncard ≤ Module.finrank K P := in_plane_le P hu
  have hr : R.ncard ≤ Module.finrank K Q := in_plane_le Q hv
  have hc := ncard_union_add_ncard_inter L R
  rw [heq] at hc
  omega

theorem template_failure (ha : (VM K v).IsBase A) (hb : (VM K v).IsBase B)
    (hf : Coord K v A f) (hg : Coord K v B g) (hx : X ⊆ A \ B) (h4 : X.ncard = 4)
    (P Q : Submodule K (X → K))
    (hp : Module.finrank K P = 2) (hq : Module.finrank K Q = 2)
    (ht : ∀ i ∈ B \ A, out v f X i ≠ 0 → row v g X i ≠ 0 →
      (out v f X i ∈ P ∨ row v g X i ∈ Q) ∧
      (∀ j : X, out v f X i j ≠ 0 → row v g X i j ≠ 0 →
        out v f X i ∈ P ∧ row v g X i ∈ Q)) :
    Separated (VM K v) A B X ∧ ¬ OrderedExchange (VM K v) A B X := by
  have hs := plane_separation ha hb hf hg hx P Q (by omega) ht
  exact ⟨hs,no_order ha hb ((ncard_pos (toFinite _)).mp (by omega)) hs⟩
end
end BasisExchange.P1.Appendix
