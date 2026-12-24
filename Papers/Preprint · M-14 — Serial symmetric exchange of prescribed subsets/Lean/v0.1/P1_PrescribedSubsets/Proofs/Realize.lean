import P1_PrescribedSubsets.Proofs.Characteristic
/-! Realizing a split identity U T = 1 with distinct labels.
The prescribed columns are T e_j. Complete them by a basis of ker U. -/
namespace BasisExchange.P1.Realize
open Set Matroid Submodule Represented Cut Serial Coordinates
noncomputable section
open scoped Classical
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

def unitVec (K : Type) [Field K] {I : Type} [Finite I] (i : I) := Pi.basisFun K I i

theorem unit_apply [DecidableEq I] (i j : I) :
    unitVec K i j = if j = i then 1 else 0 := by
  rw [unitVec,Pi.basisFun_apply,Pi.single_apply]

theorem units (w : I → K) : ∑ i, w i • unitVec K i = w := by
  simpa only [unitVec,Pi.basisFun_repr] using (Pi.basisFun K I).sum_repr w

variable (U : (I → K) →ₗ[K] (J → K)) (T : (J → K) →ₗ[K] (I → K))
abbrev Label := J ⊕ (Fin (Module.finrank K (LinearMap.ker U)) ⊕ I)
def mark (j : J) : Label U := Sum.inl j
def other (i : I) : Label U := Sum.inr (Sum.inr i)
def fixed (i : Fin (Module.finrank K (LinearMap.ker U))) : Label U := Sum.inr (Sum.inl i)
def X : Set (Label U) := mark U '' univ
def B : Set (Label U) := other U '' univ
def A : Set (Label U) := X U ∪ fixed U '' univ
def col : Label U → I → K
  | .inl j => T (unitVec K j)
  | .inr (.inl h) => (Module.finBasis K (LinearMap.ker U) h).val
  | .inr (.inr i) => unitVec K i

abbrev mat := vectorMatroid (K := K) (col U T)

@[simp] theorem col_mark (j : J) : col U T (mark U j) = T (unitVec K j) := rfl
@[simp] theorem col_other (i : I) : col U T (other U i) = unitVec K i := rfl
@[simp] theorem mark_in (j : J) : mark U j ∈ X U := ⟨j,mem_univ _,rfl⟩
@[simp] theorem other_in (i : I) : other U i ∈ B U := ⟨i,mem_univ _,rfl⟩
theorem injM : Function.Injective (mark U) := Sum.inl_injective
theorem injB : Function.Injective (other U) := Sum.inr_injective.comp Sum.inr_injective
theorem disj : Disjoint (A U) (B U) := by
  rw [disjoint_left]
  rintro _ (⟨j,_,rfl⟩|⟨h,_,rfl⟩) ⟨i,_,he⟩ <;> cases he

theorem marked : X U ⊆ A U \ B U :=
  fun _ h => ⟨Or.inl h,disjoint_left.mp (disj U) (Or.inl h)⟩

theorem cardX : (X U).ncard = Fintype.card J := by
  rw [X,ncard_image_of_injective _ (injM U),ncard_univ,Nat.card_eq_fintype_card]

theorem cardB : (B U).ncard = Fintype.card I := by
  rw [B,ncard_image_of_injective _ (injB U),ncard_univ,Nat.card_eq_fintype_card]

theorem right_base : (mat U T).IsBase (B U) := by
  apply vector_base_of_card
  · have eq : col U T '' B U = Set.range (unitVec K (I := I)) := by
      rw [B,image_image,image_univ]; rfl
    apply (span_count K (col U T) (B U)).2
    rw [eq,cardB]
    exact finrank_span_eq_card (Pi.basisFun K I).linearIndependent
  · rw [cardB,Module.finrank_pi]

theorem left_base (h : ∀ w, U (T w) = w) : (mat U T).IsBase (A U) := by
  have hr : LinearMap.range U = ⊤ := LinearMap.range_eq_top.mpr fun w => ⟨T w,h w⟩
  have hdim := U.finrank_range_add_finrank_ker
  rw [hr,finrank_top,Module.finrank_pi,Module.finrank_pi] at hdim
  have hd : Disjoint (X U) (fixed U '' univ) := by
    rw [disjoint_left]; rintro _ ⟨i,_,rfl⟩ ⟨j,_,he⟩; cases he
  have hc : (A U).ncard = Module.finrank K (I → K) := by
    rw [A,ncard_union_eq hd,cardX,ncard_image_of_injective _
      (show Function.Injective (fixed U) from Sum.inr_injective.comp Sum.inl_injective),
      ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin,Module.finrank_pi,hdim]
  let S := span K (col U T '' A U)
  have he : S = ⊤ := by
    apply top_unique
    intro w _
    have ht : T (U w) ∈ S := by
      have hh := congrArg T (units (U w))
      rw [map_sum] at hh
      rw [← hh]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul]
      exact S.smul_mem _ (subset_span ⟨mark U i,Or.inl (mark_in U i),rfl⟩)
    let k : LinearMap.ker U := ⟨w - T (U w),by rw [LinearMap.mem_ker,map_sub,h,sub_self]⟩
    have hk : k.val ∈ S := by
      let F := Module.finBasis K (LinearMap.ker U)
      have hh := congrArg (LinearMap.ker U).subtype (F.sum_repr k)
      rw [map_sum] at hh
      change (LinearMap.ker U).subtype k ∈ S
      rw [← hh]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul]
      exact S.smul_mem _ (subset_span ⟨fixed U i,Or.inr ⟨i,mem_univ _,rfl⟩,rfl⟩)
    exact (sub_add_cancel w (T (U w))) ▸ (S.add_mem hk ht : w - T (U w) + T (U w) ∈ S)
  apply vector_base_of_card _ hc
  apply (span_count K (col U T) (A U)).2
  change Module.finrank K S = _
  rw [he,finrank_top,hc]

theorem full_rank : (mat U T).eRank = (Fintype.card I : ℕ∞) := by
  rw [← (right_base U T).encard_eq_eRank,← (toFinite _).cast_ncard_eq,cardB]

/-- Every functional vanishing on a base vanishes identically. -/
theorem base_zero {S : Set (Label U)} (hs : (mat U T).IsBase S)
    (f : (I → K) →ₗ[K] K) (hz : ∀ a ∈ S, f (col U T a) = 0) (w : I → K) :
    f w = 0 := by
  have he := congrArg f (units w)
  rw [map_sum] at he
  rw [← he]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,show f (unitVec K i) = 0 from span_zero hz (base_span hs (other U i)),smul_zero]

theorem first_test (h : ∀ w, U (T w) = w) {j : J} {i : I}
    (hs : Good (mat U T) (A U) (B U) {mark U j} {other U i}) :
    U (unitVec K i) j ≠ 0 ∧ T (unitVec K j) i ≠ 0 := by
  constructor
  · intro hn
    let f : (I → K) →ₗ[K] K := (LinearMap.proj j).comp U
    have hz : ∀ a ∈ (A U \ {mark U j}) ∪ {other U i}, f (col U T a) = 0 := by
      rintro a (⟨ha,hne⟩|ha)
      · rcases ha with ⟨k,_,rfl⟩|⟨k,_,rfl⟩
        · have hk : j ≠ k := fun he => hne (by rw [he]; rfl)
          change U (T (unitVec K k)) j = 0
          rw [h,unit_apply,if_neg hk]
        · change U (Module.finBasis K (LinearMap.ker U) k).val j = 0
          rw [LinearMap.mem_ker.mp (Module.finBasis K (LinearMap.ker U) k).property]; rfl
      · rw [mem_singleton_iff] at ha; subst a; exact hn
    have he := base_zero U T hs.1 f hz (T (unitVec K j))
    change U (T (unitVec K j)) j = 0 at he
    rw [h,unit_apply,if_pos rfl] at he
    exact one_ne_zero he
  · intro hn
    let f : (I → K) →ₗ[K] K := LinearMap.proj i
    have hz : ∀ a ∈ (B U \ {other U i}) ∪ {mark U j}, f (col U T a) = 0 := by
      rintro a (⟨⟨k,_,rfl⟩,hne⟩|ha)
      · have hk : i ≠ k := fun he => hne (by rw [he]; rfl)
        exact (unit_apply k i).trans (if_neg hk)
      · rw [mem_singleton_iff] at ha; subst a; exact hn
    have he := base_zero U T hs.2 f hz (unitVec K i)
    change unitVec K i i = 0 at he
    rw [unit_apply,if_pos rfl] at he
    exact one_ne_zero he
end
end BasisExchange.P1.Realize
