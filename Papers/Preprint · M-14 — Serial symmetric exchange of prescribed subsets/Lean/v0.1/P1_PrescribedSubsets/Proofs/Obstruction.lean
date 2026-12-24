import P1_PrescribedSubsets.Proofs.Fresh
import P1_PrescribedSubsets.Proofs.VectorMatroid

namespace BasisExchange.P1.Obstruction
open Set Matroid
open Serial Represented
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

/-- The basis labels on either side are distinguished even when their
vectors are equal. -/
def leftLabels (n : ℕ) : Set (Fin n ⊕ Fin n) :=
  Sum.inl '' univ
def rightLabels (n : ℕ) : Set (Fin n ⊕ Fin n) :=
  Sum.inr '' univ

@[simp] theorem left_mem {n : ℕ} (a : Fin n) : Sum.inl a ∈ leftLabels n := by simp [leftLabels]
@[simp] theorem not_left_mem {n : ℕ} (a : Fin n) : Sum.inr a ∉ leftLabels n := by simp [leftLabels]
@[simp] theorem right_mem {n : ℕ} (a : Fin n) : Sum.inr a ∈ rightLabels n := by simp [rightLabels]
@[simp] theorem not_right_mem {n : ℕ} (a : Fin n) : Sum.inl a ∉ rightLabels n := by simp [rightLabels]

theorem labels_disjoint (n : ℕ) : Disjoint (leftLabels n) (rightLabels n) := by
  rw [disjoint_left]
  rintro (a | b) <;> simp

@[simp] theorem left_card (n : ℕ) : (leftLabels n).ncard = n := by
  rw [leftLabels,ncard_image_of_injective _ Sum.inl_injective,ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin]
@[simp] theorem right_card (n : ℕ) : (rightLabels n).ncard = n := by
  rw [rightLabels,ncard_image_of_injective _ Sum.inr_injective,ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin]

noncomputable def M₀ : Matroid Label := vectorMatroid (K := F) column

def X₀ : Set Label := {j | selected 15 0 j}

theorem X₀_subset : X₀ ⊆ leftLabels 8 \ rightLabels 8 := by
  rintro (a | b) h <;> simp_all [X₀,selected]

theorem X₀_card : X₀.ncard = 4 := by
  have he : X₀ = ↑(Finset.univ.filter (selected 15 0)) := by ext x; simp [X₀]
  rw [he,Set.ncard_coe_Finset]
  decide

/-- Turn linear independence on one full side into independence
of the labelled set rather than of just the column family. -/
theorem left_indep {n : ℕ} {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {v w : Fin n → V} (hv : LinearIndependent K v) :
    LinearIndepOn K (Sum.elim v w) (leftLabels n) := by
  let f : leftLabels n → Fin n := fun i =>
    (Classical.choose i.property)
  have he (i : leftLabels n) : Sum.inl (f i) = i.val :=
    (Classical.choose_spec i.property).2
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    rw [← he i,← he j,h]
  have h := hv.comp f hf
  have hh : (fun i : leftLabels n => Sum.elim v w i.val) = v ∘ f := by
    funext i; rw [← he i]; rfl
  change LinearIndependent K (fun i : leftLabels n => Sum.elim v w i.val)
  rw [hh]; exact h

theorem right_indep {n : ℕ} {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {v w : Fin n → V} (hw : LinearIndependent K w) :
    LinearIndepOn K (Sum.elim v w) (rightLabels n) := by
  let f : rightLabels n → Fin n := fun i =>
    (Classical.choose i.property)
  have he (i : rightLabels n) : Sum.inr (f i) = i.val :=
    (Classical.choose_spec i.property).2
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    rw [← he i,← he j,h]
  have h := hw.comp f hf
  have hh : (fun i : rightLabels n => Sum.elim v w i.val) = w ∘ f := by
    funext i; rw [← he i]; rfl
  change LinearIndependent K (fun i : rightLabels n => Sum.elim v w i.val)
  rw [hh]; exact h

theorem M₀_left : M₀.IsBase (leftLabels 8) :=
  vector_base_of_card (left_indep Acol_independent) (by simp [Module.finrank_fintype_fun_eq_card])
theorem M₀_right : M₀.IsBase (rightLabels 8) :=
  vector_base_of_card (right_indep Bcol_independent) (by simp [Module.finrank_fintype_fun_eq_card])

open Classical in
noncomputable def pack (S : Set (Fin 8)) : Mask :=
  Classical.choose (bits_surjective (fun i => if i ∈ S then 1 else 0))

theorem pack_bit (S : Set (Fin 8)) (i : Fin 8) :
    (pack S).getLsbD i.val = true ↔ i ∈ S := by
  classical
  have h := congrFun (Classical.choose_spec
    (bits_surjective (fun i => if i ∈ S then (1 : F) else 0))) i
  change bits (pack S) i = (if i ∈ S then 1 else 0) at h
  unfold bits at h
  by_cases hi : i ∈ S <;> cases hb : (pack S).getLsbD i.val <;> simp_all

theorem pack_mono {S T : Set (Fin 8)} (h : S ⊆ T) : sub (pack S) (pack T) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and]
  cases hS : (pack S).getLsbD i
  · simp
  · have hT := (pack_bit T ⟨i,hi⟩).2 (h ((pack_bit S ⟨i,hi⟩).1 hS))
    simp [hT,hS]

theorem pack_singleton (i : Fin 8) : pack {i} = unitMask i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := pack_bit {i} ⟨j,hj⟩
  have he : ∀ a b : Fin 8, (unitMask a).getLsbD b.val = true ↔ b = a := by decide
  have h' := (he i ⟨j,hj⟩)
  simp only [mem_singleton_iff] at h
  cases h1 : (pack {i}).getLsbD j <;> cases h2 : (unitMask i).getLsbD j <;> simp_all

theorem single_unit (i : Fin 8) : single (unitMask i) := by
  exact (by unfold single; decide : ∀ i : Fin 8, single (unitMask i)) i

theorem pack_X₀ : pack (Sum.inl ⁻¹' X₀) = 15 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := pack_bit (Sum.inl ⁻¹' X₀) ⟨j,hj⟩
  change _ = true ↔ (15 : Mask).getLsbD j = true at h
  cases h1 : (pack (Sum.inl ⁻¹' X₀)).getLsbD j <;> cases h2 : (15 : Mask).getLsbD j <;> simp_all

theorem holding_eq_left {P Q : Set Label} (_hP : P ⊆ leftLabels 8) (hQ : Q ⊆ rightLabels 8) :
    {j | selected (~~~(pack (Sum.inl ⁻¹' P))) (pack (Sum.inr ⁻¹' Q)) j} =
      (leftLabels 8 \ P) ∪ Q := by
  ext j
  cases j with
  | inl a =>
    have hn : Sum.inl a ∉ Q := fun h => not_right_mem a (hQ h)
    simp only [mem_setOf_eq,selected,BitVec.getLsbD_not,show a.val < 8 from a.isLt,
      decide_true,Bool.true_and,Bool.not_eq_true',mem_union,mem_diff,left_mem,true_and,hn,or_false]
    have h := pack_bit (Sum.inl ⁻¹' P) a
    cases hb : (pack (Sum.inl ⁻¹' P)).getLsbD a.val <;> simp_all
  | inr b =>
    simp [selected]
    exact pack_bit (Sum.inr ⁻¹' Q) b

theorem holding_eq_right {P Q : Set Label} (hP : P ⊆ leftLabels 8) (_hQ : Q ⊆ rightLabels 8) :
    {j | selected (pack (Sum.inl ⁻¹' P)) (~~~(pack (Sum.inr ⁻¹' Q))) j} =
      (rightLabels 8 \ Q) ∪ P := by
  ext j
  cases j with
  | inl a =>
    simp [selected]
    exact pack_bit (Sum.inl ⁻¹' P) a
  | inr b =>
    have hn : Sum.inr b ∉ P := fun h => not_left_mem b (hP h)
    simp only [mem_setOf_eq,selected,BitVec.getLsbD_not,show b.val < 8 from b.isLt,
      decide_true,Bool.true_and,Bool.not_eq_true',mem_union,mem_diff,right_mem,true_and,hn,or_false]
    have h := pack_bit (Sum.inr ⁻¹' Q) b
    cases hb : (pack (Sum.inr ⁻¹' Q)).getLsbD b.val <;> simp_all

/-- Every legal exchanged state in the actual matroid passes the
checked bit-mask test. -/
theorem valid_of_good {P Q : Set Label} (hP : P ⊆ leftLabels 8) (hQ : Q ⊆ rightLabels 8)
    (h : Good M₀ (leftLabels 8) (rightLabels 8) P Q) :
    valid (pack (Sum.inl ⁻¹' P)) (pack (Sum.inr ⁻¹' Q)) := by
  apply (valid_iff_linearIndependent _ _).mpr
  have hl := (vector_indep_iff column _).mp h.1.indep
  have hr := (vector_indep_iff column _).mp h.2.indep
  rw [← holding_eq_left hP hQ] at hl
  rw [← holding_eq_right hP hQ] at hr
  exact ⟨hl,hr⟩

/-- The first exchanged labels are still present in the two final
prefix sets, because the path never exchanges a label twice. -/
theorem first_prefix {E : Type} {M : Matroid E} {A B P Q : Set E} {n : ℕ}
    (h : Path M A B n P Q) :
    (P = ∅ ∧ Q = ∅) ∨
      ∃ a ∈ P, ∃ b ∈ Q, a ∈ A \ B ∧ b ∈ B \ A ∧ Good M A B {a} {b} := by
  induction h with
  | start => exact Or.inl ⟨rfl,rfl⟩
  | @step n P Q a b hp ha hfa hb hfb hg ih =>
    rcases ih with ⟨rfl,rfl⟩ | ⟨x,hx,y,hy,hxA,hyB,hgood⟩
    · exact Or.inr ⟨a,by simp,b,by simp,ha,hb,by simpa using hg⟩
    · exact Or.inr ⟨x,mem_insert_of_mem _ hx,y,mem_insert_of_mem _ hy,hxA,hyB,hgood⟩

theorem no_original_serial : ¬ SerialExchange M₀ (leftLabels 8) (rightLabels 8) X₀ := by
  rintro ⟨Y,hY⟩
  have subY := (path_subsets hY).2
  have hEnd := valid_of_good (X₀_subset.trans diff_subset) (subY.trans diff_subset)
    (path_good M₀_left M₀_right hY)
  rw [pack_X₀] at hEnd
  have hend := last _ hEnd
  rcases first_prefix hY with ⟨h0,_⟩ | ⟨a,ha,b,hb,haA,hbB,hgood⟩
  · have hc := X₀_card
    rw [h0,ncard_empty] at hc
    omega
  · cases a with
    | inr a => exact not_left_mem a haA.1
    | inl a =>
      cases b with
      | inl b => exact not_right_mem b hbB.1
      | inr b =>
        have hp : ({Sum.inl a} : Set Label) ⊆ leftLabels 8 := by simp
        have hq : ({Sum.inr b} : Set Label) ⊆ rightLabels 8 := by simp
        have hv := valid_of_good hp hq hgood
        have eq1 : Sum.inl ⁻¹' ({Sum.inl a} : Set Label) = {a} := by ext t; simp
        have eq2 : Sum.inr ⁻¹' ({Sum.inr b} : Set Label) = {b} := by ext t; simp
        rw [eq1,eq2,pack_singleton,pack_singleton] at hv
        have hpa : ({a} : Set (Fin 8)) ⊆ Sum.inl ⁻¹' X₀ := singleton_subset_iff.mpr ha
        have hpb : ({b} : Set (Fin 8)) ⊆ Sum.inr ⁻¹' Y := singleton_subset_iff.mpr hb
        have hma := pack_mono hpa
        have hmb := pack_mono hpb
        rw [pack_singleton,pack_X₀] at hma
        rw [pack_singleton] at hmb
        have hbad : ∀ y : Mask, y &&& 192 = 0 → ¬ sub 64 y ∧ ¬ sub 128 y := by unfold sub; decide
        rcases first _ _ (single_unit a) (single_unit b) hma hv with eq | eq
        · rw [eq] at hmb; exact (hbad _ hend).1 hmb
        · rw [eq] at hmb; exact (hbad _ hend).2 hmb

end BasisExchange.P1.Obstruction
