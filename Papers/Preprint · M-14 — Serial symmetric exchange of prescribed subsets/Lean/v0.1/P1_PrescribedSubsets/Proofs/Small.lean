import P1_PrescribedSubsets.Proofs.Fresh

namespace BasisExchange.P1.Serial
open Set Matroid
variable {E : Type}
set_option maxHeartbeats 1500000

/-- Two distinct parallel labels, both nonloops. -/
noncomputable def rankOne : Matroid Bool :=
  Matroid.ofIsBaseOfFinite (finite_univ : (univ : Set Bool).Finite)
    (fun B => ∃ a : Bool, B = {a}) ⟨{false},false,rfl⟩
    (by
      rintro X Y ⟨x,rfl⟩ ⟨y,rfl⟩ a ha
      have hax : a = x := ha.1
      subst a
      have hxy : x ≠ y := ha.2
      refine ⟨y,⟨by simp,by simpa using hxy.symm⟩,y,?_⟩
      simp)
    (by simp)

theorem rankOne_base (b : Bool) : rankOne.IsBase {b} :=
  ⟨b,rfl⟩

def pad (A : Set E) (b : Bool) : Set (E ⊕ Bool) :=
  Sum.inl '' A ∪ {Sum.inr b}

@[simp] theorem pad_left (A : Set E) (b : Bool) : Sum.inl ⁻¹' pad A b = A := by
  ext x; simp [pad]

@[simp] theorem pad_right (A : Set E) (b : Bool) : Sum.inr ⁻¹' pad A b = {b} := by
  ext x; simp [pad]

theorem pad_card {A : Set E} (hf : A.Finite) (b : Bool) : (pad A b).ncard = A.ncard + 1 := by
  have hd : Disjoint (Sum.inl '' A) ({Sum.inr b} : Set (E ⊕ Bool)) := by
    simp [disjoint_left]
  rw [pad,ncard_union_eq hd (hf.image _) (finite_singleton _),ncard_singleton,
    ncard_image_of_injective _ Sum.inl_injective]

theorem pad_base {M : Matroid E} {A : Set E} (hA : M.IsBase A) (b : Bool) :
    (M.sum rankOne).IsBase (pad A b) := by
  rw [sum_isBase_iff,pad_left,pad_right]
  exact ⟨hA,rankOne_base b⟩

/-- Pad a prescribed two-set with one independent pair and delete its
exchange from a prescribed-triple solution. -/
theorem serial_pair {M : Matroid E} {A B X : Set E}
    (hA : M.IsBase A) (hB : M.IsBase B) (hf : A.Finite)
    (hX : X ⊆ A \ B) (h2 : X.ncard = 2) :
    SerialExchange M A B X := by
  have hX' : pad X false ⊆ pad A false \ pad B true := by
    intro x hx
    cases x with
    | inl x =>
      have hx' : x ∈ X := by simpa [pad] using hx
      exact ⟨by simpa [pad] using (hX hx').1,by simpa [pad] using (hX hx').2⟩
    | inr x =>
      have hx' : x = false := by simpa [pad] using hx
      subst x
      simp [pad]
  have hA' := pad_base hA false
  have hB' := pad_base hB true
  have hf' : (pad A false).Finite := (hf.image _).union (finite_singleton _)
  have h3 : (pad X false).ncard = 3 := by rw [pad_card (hf.subset (hX.trans diff_subset)),h2]
  have h := serial_triple hX' h3 (Triples.prescribed_triple hA' hB' hf' hX' h3)
  simpa only [pad_left] using sum_serial_project hA' hB' h

/-- The entire positive half of Theorem 1.2. -/
theorem prescribed_at_most_three {M : Matroid E} {A B X : Set E}
    (hA : M.IsBase A) (hB : M.IsBase B) (hf : A.Finite)
    (hX : X ⊆ A \ B) (h3 : X.ncard ≤ 3) : SerialExchange M A B X := by
  have hfin := hf.subset (hX.trans diff_subset)
  have hcases : X.ncard = 0 ∨ X.ncard = 1 ∨ X.ncard = 2 ∨ X.ncard = 3 := by omega
  rcases hcases with h | h | h | h
  · have eq : X = ∅ := (ncard_eq_zero hfin).1 h
    subst X; exact serial_empty
  · obtain ⟨a,rfl⟩ := ncard_eq_one.mp h
    exact serial_single hA hB (hX (by simp))
  · exact serial_pair hA hB hf hX h
  · exact serial_triple hX h (Triples.prescribed_triple hA hB hf hX h)

theorem prescribed_at_most_three_finite {M : Matroid E} {A B X : Set E}
    (hfin : M.E.Finite) (hA : M.IsBase A) (hB : M.IsBase B)
    (hX : X ⊆ A \ B) (h3 : X.ncard ≤ 3) : SerialExchange M A B X :=
  prescribed_at_most_three hA hB (hfin.subset hA.subset_ground) hX h3

end BasisExchange.P1.Serial
