import P1_PrescribedSubsets.Proofs.Realize
/-! An endpoint must fill both quotas. D indexes the p-dimensional
spaces in the application, G and H are the two disjoint groups. -/
namespace BasisExchange.P1.Realize
open Set Matroid Submodule Represented Cut Serial Coordinates
noncomputable section
open scoped Classical
variable {K I J D : Type} [Field K] [Fintype I] [Fintype J] [Fintype D]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {U : (I → K) →ₗ[K] (J → K)} {T : (J → K) →ₗ[K] (I → K)}
  {Y : Set (Label U)}

theorem left_quota (h : ∀ w, U (T w) = w) (hy : Y ⊆ B U \ A U)
    (hs : Good (mat U T) (A U) (B U) (X U) Y)
    (Q : (J → K) →ₗ[K] (D → K)) (hq : Function.Surjective Q)
    (G : Set I) (hout : ∀ i ∉ G, Q (U (unitVec K i)) = 0) :
    Fintype.card D ≤ (Y ∩ other U '' G).ncard := by
  let L := Q.comp U
  let W := Y ∩ other U '' G
  let R := span K ((L ∘ col U T) '' W)
  have he : R = ⊤ := by
    apply top_unique
    intro w _
    obtain ⟨z,rfl⟩ := hq w
    have hh : T z ∈ span K (col U T '' ((A U \ X U) ∪ Y)) := by
      rw [← units (T z)]
      apply Submodule.sum_mem
      intro i _
      exact Submodule.smul_mem _ _ (base_span hs.1 (other U i))
    have hh' : L (T z) ∈ R := by
      generalize T z = y at hh ⊢
      induction hh using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [map_add]; exact R.add_mem h1 h2
      | smul a _ _ h1 => rw [map_smul]; exact R.smul_mem a h1
      | mem w hw =>
        obtain ⟨a,ha,rfl⟩ := hw
        rcases ha with ⟨(hm|⟨k,_,rfl⟩),hne⟩|hay
        · exact (hne hm).elim
        · change Q (U (Module.finBasis K (LinearMap.ker U) k).val) ∈ R
          rw [LinearMap.mem_ker.mp (Module.finBasis K (LinearMap.ker U) k).property,map_zero]
          exact R.zero_mem
        · obtain ⟨i,_,rfl⟩ := (hy hay).1
          by_cases hi : i ∈ G
          · exact subset_span ⟨other U i,⟨hay,i,hi,rfl⟩,rfl⟩
          · change Q (U (unitVec K i)) ∈ R
            rw [hout i hi]; exact R.zero_mem
    change Q (U (T z)) ∈ R at hh'
    rwa [h] at hh'
  have hc : Module.finrank K R ≤ W.ncard := (span_count K (L ∘ col U T) W).1
  rwa [he,finrank_top,Module.finrank_pi] at hc

theorem right_detect (hs : Good (mat U T) (A U) (B U) (X U) Y)
    (w : J → K) (hw : ∀ i, other U i ∈ Y → T w i = 0) : w = 0 := by
  obtain ⟨g,hg⟩ := coords hs.2
  funext j
  have hj : mark U j ∈ (B U \ Y) ∪ X U := Or.inr (mark_in U j)
  have hz : g (mark U j) (T w) = 0 := by
    rw [← units (T w),map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul]
    by_cases hi : other U i ∈ Y
    · rw [hw i hi,zero_smul]
    · have hgi := hg _ hj (other U i) (Or.inl ⟨other_in U i,hi⟩)
      rw [if_neg (by intro h; cases h),col_other] at hgi
      rw [hgi,smul_zero]
  have hrep := congrArg (fun z => g (mark U j) (T z)) (units w)
  change g (mark U j) (T (∑ i, w i • unitVec K i)) = _ at hrep
  rw [map_sum,map_sum] at hrep
  have e : (∑ i, g (mark U j) (T (w i • unitVec K i))) = w j := by
    rw [Finset.sum_eq_single j]
    · rw [map_smul,map_smul,← col_mark U T, hg _ hj _ hj,if_pos rfl,smul_eq_mul,mul_one]
    · intro k _ hne
      have hh := hg _ hj (mark U k) (Or.inr (mark_in U k))
      rw [if_neg (fun h => hne (injM U h.symm)),col_mark] at hh
      rw [map_smul,map_smul,hh,smul_zero]
    · simp
  exact e.symm.trans (hrep.trans hz)

theorem right_quota (hs : Good (mat U T) (A U) (B U) (X U) Y)
    (P : (D → K) →ₗ[K] (J → K)) (hp : Function.Injective P)
    (H : Set I) (hout : ∀ w, ∀ i ∉ H, T (P w) i = 0) :
    Fintype.card D ≤ (Y ∩ other U '' H).ncard := by
  let S := {i | other U i ∈ Y ∧ i ∈ H}
  let f : (D → K) →ₗ[K] (S → K) := LinearMap.pi fun i =>
    (LinearMap.proj i.val).comp (T.comp P)
  have hi : Function.Injective f := by
    intro w z e
    apply hp
    apply sub_eq_zero.mp
    apply right_detect hs
    intro i hi
    rw [map_sub,Pi.sub_apply]
    by_cases h : i ∈ H
    · exact sub_eq_zero.mpr (congrFun e ⟨i,hi,h⟩)
    · rw [hout w i h,hout z i h,sub_zero]
  have hc := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi,Module.finrank_pi,← Nat.card_eq_fintype_card (α := ↥S),
    Nat.card_coe_set_eq] at hc
  have he : other U '' S = Y ∩ other U '' H := by
    ext x; constructor
    · rintro ⟨i,hi,rfl⟩; exact ⟨hi.1,i,hi.2,rfl⟩
    · rintro ⟨h,⟨i,hi,rfl⟩⟩; exact ⟨i,⟨h,hi⟩,rfl⟩
  rw [← he,ncard_image_of_injective _ (injB U)]
  exact hc

theorem separate (h : ∀ w, U (T w) = w) (hc : Fintype.card J = 2 * Fintype.card D)
    (Q : (J → K) →ₗ[K] (D → K)) (hq : Function.Surjective Q)
    (P : (D → K) →ₗ[K] (J → K)) (hp : Function.Injective P)
    (G H : Set I) (hd : Disjoint G H)
    (hG : ∀ i ∉ G, Q (U (unitVec K i)) = 0)
    (hH : ∀ w, ∀ i ∉ H, T (P w) i = 0)
    (hz : ∀ i ∈ G ∪ H, ∀ j, U (unitVec K i) j = 0 ∨ T (unitVec K j) i = 0) :
    Separated (mat U T) (A U) (B U) (X U) := by
  intro Y hy hs x hx b hb step
  obtain ⟨j,_,rfl⟩ := hx
  obtain ⟨i,_,rfl⟩ := (hy hb).1
  have h1 := left_quota h hy hs Q hq G hG
  have h2 := right_quota hs P hp H hH
  have he : Y.ncard = 2 * Fintype.card D := by
    have hdis : Disjoint (A U \ X U) Y := disjoint_left.mpr fun _ h g => (hy g).2 h.1
    have e := hs.1.ncard_eq_ncard_of_isBase (left_base U T h)
    rw [ncard_union_eq hdis] at e
    have hdiff := ncard_diff_add_ncard_of_subset (show X U ⊆ A U from subset_union_left)
    rw [cardX,hc] at hdiff
    omega
  have hdis : Disjoint (Y ∩ other U '' G) (Y ∩ other U '' H) := by
    rw [disjoint_left]
    rintro _ ⟨_,u,hu,rfl⟩ ⟨_,v,hv,eq⟩
    exact disjoint_left.mp hd hu ((injB U eq) ▸ hv)
  have eq := eq_of_subset_of_ncard_le (union_subset (inter_subset_left : Y ∩ other U '' G ⊆ Y)
    (inter_subset_left : Y ∩ other U '' H ⊆ Y)) (by rw [ncard_union_eq hdis]; omega)
  have hi : i ∈ G ∪ H := by
    rw [← eq] at hb
    rcases hb with ⟨_,k,hk,hki⟩ | ⟨_,k,hk,hki⟩
    · exact Or.inl (injB U hki ▸ hk)
    · exact Or.inr (injB U hki ▸ hk)
  exact (hz i hi j).elim (first_test U T h step).1 (first_test U T h step).2
end
end BasisExchange.P1.Realize
