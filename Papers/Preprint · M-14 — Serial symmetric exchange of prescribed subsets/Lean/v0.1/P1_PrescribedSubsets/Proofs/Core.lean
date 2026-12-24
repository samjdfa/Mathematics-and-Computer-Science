import P1_PrescribedSubsets.Proofs.Endpoint

/-! Reduction from original matroid bases to a disjoint pair and back. -/
namespace BasisExchange.P1.Triples
open Set Matroid
variable {E : Type}
set_option maxHeartbeats 4000000

/-- Contract the common part of the bases, then restrict to the union
of the remaining labels. -/
def core (M : Matroid E) (A B : Set E) : Matroid E :=
  (M ／ (A ∩ B)) ↾ ((A \ B) ∪ (B \ A))

theorem core_ground (M : Matroid E) (A B : Set E) :
    (core M A B).E = (A \ B) ∪ (B \ A) := rfl

theorem contract_common_bases {M : Matroid E} {A B : Set E}
    (hA : M.IsBase A) (hB : M.IsBase B) :
    (M ／ (A ∩ B)).IsBase (A \ B) ∧ (M ／ (A ∩ B)).IsBase (B \ A) := by
  have hC : M.Indep (A ∩ B) := hA.indep.subset inter_subset_left
  rw [hC.contract_isBase_iff,hC.contract_isBase_iff]
  have heq₁ : (A \ B) ∪ (A ∩ B) = A := by tauto_set
  have heq₂ : (B \ A) ∪ (A ∩ B) = B := by tauto_set
  rw [heq₁,heq₂]
  exact ⟨⟨hA,by tauto_set⟩,hB,by tauto_set⟩

theorem core_base_iff {M : Matroid E} {A B T : Set E}
    (hA : M.IsBase A) (hB : M.IsBase B) :
    (core M A B).IsBase T ↔
      M.IsBase (T ∪ (A ∩ B)) ∧ T ⊆ (A \ B) ∪ (B \ A) := by
  obtain ⟨ha,hb⟩ := contract_common_bases hA hB
  have hC : M.Indep (A ∩ B) := hA.indep.subset inter_subset_left
  have hR := union_subset ha.subset_ground hb.subset_ground
  have hspan := ha.spanning_of_superset (subset_union_left : A \ B ⊆ (A \ B) ∪ (B \ A)) hR
  rw [core,hspan.isBase_restrict_iff,hC.contract_isBase_iff]
  constructor
  · rintro ⟨⟨h, _⟩,hs⟩; exact ⟨h,hs⟩
  · rintro ⟨h,hs⟩
    refine ⟨⟨h,?_⟩,hs⟩
    exact disjoint_of_subset_left hs (by tauto_set)

theorem core_bases {M : Matroid E} {A B : Set E}
    (hA : M.IsBase A) (hB : M.IsBase B) :
    (core M A B).IsBase (A \ B) ∧ (core M A B).IsBase (B \ A) := by
  constructor
  · apply (core_base_iff hA hB).2
    exact ⟨by simpa only [show (A \ B) ∪ (A ∩ B) = A by tauto_set] using hA,subset_union_left⟩
  · apply (core_base_iff hA hB).2
    exact ⟨by simpa only [show (B \ A) ∪ (A ∩ B) = B by tauto_set] using hB,subset_union_right⟩

/-- Lift an original prefix holding from the reduced ground back to M. -/
theorem lift_left {M : Matroid E} {A B P Q : Set E}
    (hA : M.IsBase A) (hB : M.IsBase B) (hP : P ⊆ A \ B)
    (h : (core M A B).IsBase (((A \ B) \ P) ∪ Q)) :
    M.IsBase ((A \ P) ∪ Q) := by
  have hh := (core_base_iff hA hB).1 h
  have eq : (((A \ B) \ P) ∪ Q) ∪ (A ∩ B) = (A \ P) ∪ Q := by tauto_set
  rw [eq] at hh; exact hh.1

theorem lift_right {M : Matroid E} {A B P Q : Set E}
    (hA : M.IsBase A) (hB : M.IsBase B) (hQ : Q ⊆ B \ A)
    (h : (core M A B).IsBase (((B \ A) \ Q) ∪ P)) :
    M.IsBase ((B \ Q) ∪ P) := by
  have hh := (core_base_iff hA hB).1 h
  have eq : (((B \ A) \ Q) ∪ P) ∪ (A ∩ B) = (B \ Q) ∪ P := by tauto_set
  rw [eq] at hh; exact hh.1

/-- Classical multiple symmetric exchange for arbitrary finite bases, with
no disjointness requirement. This proves existence of an endpoint for any
prescribed subset, not merely triples. -/
theorem multiple_exchange {M : Matroid E} {A B X : Set E}
    (hA : M.IsBase A) (hB : M.IsBase B) (hf : A.Finite) (hX : X ⊆ A \ B) :
    ∃ Y : Set E, Y ⊆ B \ A ∧ Y.ncard = X.ncard ∧
      M.IsBase ((A \ X) ∪ Y) ∧ M.IsBase ((B \ Y) ∪ X) := by
  obtain ⟨ha,hb⟩ := core_bases hA hB
  obtain ⟨Y,hY,hcard,h₁,h₂⟩ := multiple_exchange_disjoint ha hb hf.diff
    (by tauto_set : Disjoint (A \ B) (B \ A)) hX
  exact ⟨Y,hY,hcard,lift_left hA hB hX h₁,lift_right hA hB hY h₂⟩


end BasisExchange.P1.Triples
