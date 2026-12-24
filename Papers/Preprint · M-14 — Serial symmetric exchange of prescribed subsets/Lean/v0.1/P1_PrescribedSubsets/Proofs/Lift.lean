import P1_PrescribedSubsets.Proofs.CompressData
/-! Lift both basis tests, prefix by prefix. Instead of determinants use
functionals annihilating the proposed holding, so no orientation of a
minor or indexing of a determinant is required. -/
namespace BasisExchange.P1.Compress
open Set Matroid Submodule Represented Cut Serial Coordinates Realize Triples
noncomputable section
open scoped Classical
variable {E K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype E]
  [FiniteDimensional K V] {v : E → V} {A B X S : Set E} {f g : E → V →ₗ[K] K}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

def evalOn (v : E → V) (F : V →ₗ[K] K) (S : Set E) : (S → K) →ₗ[K] K :=
  ∑ j : S, (F (v j.val)) • (LinearMap.proj j)

theorem eval_eq (F : V →ₗ[K] K) (w : S → K) :
    evalOn v F S w = ∑ j : S, w j * F (v j.val) := by
  simp [evalOn,LinearMap.sum_apply,mul_comm]

theorem eval_unit (F : V →ₗ[K] K) (j : S) :
    evalOn v F S (unitVec K j) = F (v j.val) := by
  simp [eval_eq,unit_apply,ite_mul]

theorem left_lift (ha : (VM K v).IsBase A) (hf : Coord K v A f)
    (hx : X ⊆ A \ B) {c : S → K}
    (h : ∀ w, U v f X c (T v g X S w) = w)
    (P : Set X) (Q : Set S) (hc : ((A \ (Subtype.val '' P)) ∪ (Subtype.val '' Q)).ncard = A.ncard)
    (hs : (mat (U v f X c) (T v g X S)).IsBase
      ((Realize.A (U v f X c) \ mark (U v f X c) '' P) ∪ other (U v f X c) '' Q)) :
    (VM K v).IsBase ((A \ (Subtype.val '' P)) ∪ (Subtype.val '' Q)) := by
  let u := U v f X c
  let t := T v g X S
  apply span_test ha hc
  intro F hF a ha'
  have hz : ∀ i ∈ A \ X, F (v i) = 0 := by
    intro i hi
    apply hF i
    exact Or.inl ⟨hi.1,fun ⟨j,_,he⟩ => hi.2 (he ▸ j.property)⟩
  let ψ := (evalOn v F X).comp u
  have hall : ∀ e ∈ (Realize.A u \ mark u '' P) ∪ other u '' Q, ψ (col u t e) = 0 := by
    rintro e (⟨he,hne⟩ | ⟨i,hi,rfl⟩)
    · rcases he with ⟨j,_,rfl⟩|⟨k,_,rfl⟩
      · change evalOn v F X (U v f X c (T v g X S (unitVec K j))) = 0
        rw [h,eval_unit]
        apply hF
        refine Or.inl ⟨(hx j.property).1,?_⟩
        rintro ⟨m,hm,eq⟩
        exact hne ⟨m,hm,congrArg (mark u) (Subtype.ext eq)⟩
      · change evalOn v F X (u (Module.finBasis K (LinearMap.ker u) k).val) = 0
        rw [LinearMap.mem_ker.mp (Module.finBasis K (LinearMap.ker u) k).property,map_zero]
    · change evalOn v F X (U v f X c (unitVec K i)) = 0
      rw [eval_eq]
      simp only [U_entry,mul_assoc,← Finset.mul_sum]
      rw [expand_subset ha hf (hx.trans diff_subset) F hz,hF _ (Or.inr ⟨i,hi,rfl⟩),mul_zero]
  by_cases he : a ∈ X
  · have hh := base_zero u t hs ψ hall (t (unitVec K ⟨a,he⟩))
    change evalOn v F X (U v f X c (T v g X S (unitVec K ⟨a,he⟩))) = 0 at hh
    rwa [h,eval_unit] at hh
  · exact hz _ ⟨ha',he⟩

theorem right_lift (hb : (VM K v).IsBase B) (hg : Coord K v B g)
    (hsb : S ⊆ B \ A) {c : S → K}
    (P : Set X) (Q : Set S) (hc : ((B \ (Subtype.val '' Q)) ∪ (Subtype.val '' P)).ncard = B.ncard)
    (hs : (mat (U v f X c) (T v g X S)).IsBase
      ((Realize.B (U v f X c) \ other (U v f X c) '' Q) ∪ mark (U v f X c) '' P)) :
    (VM K v).IsBase ((B \ (Subtype.val '' Q)) ∪ (Subtype.val '' P)) := by
  let u := U v f X c
  let t := T v g X S
  apply span_test hb hc
  intro F hF b hb'
  have hz : ∀ i ∈ B \ S, F (v i) = 0 := by
    intro i hi
    exact hF i (Or.inl ⟨hi.1,fun ⟨j,_,he⟩ => hi.2 (he ▸ j.property)⟩)
  have hall : ∀ e ∈ (Realize.B u \ other u '' Q) ∪ mark u '' P,
      evalOn v F S (col u t e) = 0 := by
    rintro e (⟨⟨i,_,rfl⟩,hne⟩ | ⟨j,hj,rfl⟩)
    · rw [col_other,eval_unit]
      apply hF
      refine Or.inl ⟨(hsb i.property).1,?_⟩
      rintro ⟨m,hm,eq⟩
      exact hne ⟨m,hm,congrArg (other u) (Subtype.ext eq)⟩
    · change evalOn v F S (T v g X S (unitVec K j)) = 0
      rw [eval_eq]
      simp only [T_entry]
      rw [expand_subset hb hg (hsb.trans diff_subset) F hz,hF _ (Or.inr ⟨j,hj,rfl⟩)]
  by_cases he : b ∈ S
  · have hh := base_zero u t hs (evalOn v F S) hall (unitVec K ⟨b,he⟩)
    rwa [eval_unit] at hh
  · exact hz _ ⟨hb',he⟩

theorem held_card {C G : Set E}
    (hC : C ⊆ A \ B) (hG : G ⊆ B \ A) (P : Set C) (Q : Set G)
    (hc : P.ncard = Q.ncard) : ((A \ (Subtype.val '' P)) ∪ (Subtype.val '' Q)).ncard = A.ncard := by
  have hsub : Subtype.val '' P ⊆ A := by
    rintro _ ⟨i,_,rfl⟩; exact (hC i.property).1
  have hd : Disjoint (A \ (Subtype.val '' P)) (Subtype.val '' Q) := by
    rw [disjoint_left]; rintro _ h ⟨i,_,rfl⟩; exact (hG i.property).2 h.1
  rw [ncard_union_eq hd,ncard_image_of_injective _ Subtype.val_injective,← hc,
    ← ncard_image_of_injective P Subtype.val_injective,ncard_diff_add_ncard_of_subset hsub]
end
end BasisExchange.P1.Compress
