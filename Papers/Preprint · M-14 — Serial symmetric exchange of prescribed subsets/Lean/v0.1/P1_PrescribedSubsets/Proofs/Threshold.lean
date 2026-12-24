import P1_PrescribedSubsets.Proofs.Obstruction
import P1_PrescribedSubsets.Proofs.Small
import Mathlib.LinearAlgebra.StdBasis

/-! Theorem 1.2, both sides of the threshold. For the negative statement
take the rank-eight obstruction and d independent pairs of parallel labels. -/
namespace BasisExchange.P1.Obstruction
open Set Matroid
open Serial Represented
set_option maxHeartbeats 1500000
abbrev ExtraLabel (d : ℕ) := Fin d ⊕ Fin d
abbrev ExtendedLabel (d : ℕ) := Label ⊕ ExtraLabel d
abbrev ExtendedVec (d : ℕ) := Vec × (Fin d → F)

def extraColumn (d : ℕ) : ExtraLabel d → (Fin d → F) :=
  Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i 1)

noncomputable def extraMatroid (d : ℕ) : Matroid (ExtraLabel d) :=
  vectorMatroid (K := F) (extraColumn d)

theorem extra_left_base (d : ℕ) : (extraMatroid d).IsBase (leftLabels d) :=
  vector_base_of_card (left_indep (Pi.linearIndependent_single_one (Fin d) F))
    (by simp [Module.finrank_fintype_fun_eq_card])
theorem extra_right_base (d : ℕ) : (extraMatroid d).IsBase (rightLabels d) :=
  vector_base_of_card (right_indep (Pi.linearIndependent_single_one (Fin d) F))
    (by simp [Module.finrank_fintype_fun_eq_card])

noncomputable def expanded (d : ℕ) : Matroid (ExtendedLabel d) :=
  M₀.sum (extraMatroid d)

def expandedColumn (d : ℕ) : ExtendedLabel d → ExtendedVec d :=
  sumColumn column (extraColumn d)

theorem expanded_binary (d : ℕ) :
    expanded d = vectorMatroid (K := F) (expandedColumn d) :=
  vector_sum column (extraColumn d)

/-- Combine the labelled sets across two complementary summands. -/
def joinSets {E D : Type} (P : Set E) (Q : Set D) : Set (E ⊕ D) :=
  Sum.inl '' P ∪ Sum.inr '' Q

@[simp] theorem join_left {E D : Type} (P : Set E) (Q : Set D) :
    Sum.inl ⁻¹' joinSets P Q = P := by
  ext x; simp [joinSets]

@[simp] theorem join_right {E D : Type} (P : Set E) (Q : Set D) :
    Sum.inr ⁻¹' joinSets P Q = Q := by
  ext x; simp [joinSets]

theorem join_card {E D : Type} {P : Set E} {Q : Set D}
    (hP : P.Finite) (hQ : Q.Finite) : (joinSets P Q).ncard = P.ncard + Q.ncard := by
  have hd : Disjoint (Sum.inl '' P) (Sum.inr '' Q) := by
    simp [disjoint_left]
  rw [joinSets,ncard_union_eq hd (hP.image _) (hQ.image _),
    ncard_image_of_injective _ Sum.inl_injective,ncard_image_of_injective _ Sum.inr_injective]

def Aext (d : ℕ) : Set (ExtendedLabel d) := joinSets (leftLabels 8) (leftLabels d)
def Bext (d : ℕ) : Set (ExtendedLabel d) := joinSets (rightLabels 8) (rightLabels d)
def Xext (d : ℕ) : Set (ExtendedLabel d) := joinSets X₀ (leftLabels d)

theorem expanded_bases (d : ℕ) : (expanded d).IsBase (Aext d) ∧ (expanded d).IsBase (Bext d) := by
  simp only [expanded,Aext,Bext,sum_isBase_iff,join_left,join_right]
  exact ⟨⟨M₀_left,extra_left_base d⟩,⟨M₀_right,extra_right_base d⟩⟩

theorem expanded_disjoint (d : ℕ) : Disjoint (Aext d) (Bext d) := by
  rw [disjoint_left]
  rintro (a | b) <;> simp only [Aext,Bext,joinSets,mem_union,mem_image,Sum.inl.injEq,Sum.inr.injEq,
    Sum.inr_ne_inl,Sum.inl_ne_inr,and_false,exists_false,or_false,false_or,exists_eq_right]
  · exact fun ha hb => disjoint_left.mp (labels_disjoint 8) ha hb
  · exact fun ha hb => disjoint_left.mp (labels_disjoint d) ha hb

theorem expanded_prescribed (d : ℕ) : Xext d ⊆ Aext d \ Bext d := by
  rintro (a | b) <;> simp [Xext,Aext,Bext,joinSets]
  · exact fun h => X₀_subset h
  · intro h; exact ⟨h,fun h' => disjoint_left.mp (labels_disjoint d) h h'⟩

theorem expanded_marked_card (d : ℕ) : (Xext d).ncard = 4+d := by
  rw [Xext,join_card (toFinite _) (toFinite _),X₀_card,left_card]

theorem expanded_rank (d : ℕ) : (expanded d).eRank = (↑(8+d) : ℕ∞) := by
  rw [← (expanded_bases d).1.encard_eq_eRank,
    ← (toFinite (Aext d)).cast_ncard_eq,Aext,join_card (toFinite _) (toFinite _),left_card,left_card]

theorem expanded_no_serial (d : ℕ) :
    ¬ SerialExchange (expanded d) (Aext d) (Bext d) (Xext d) := by
  intro h
  have hp := sum_serial_project (expanded_bases d).1 (expanded_bases d).2 h
  exact no_original_serial (by simpa only [Aext,Bext,Xext,join_left] using hp)

/-- Negative half of Theorem 1.2. The ground type is explicit, the
matroid is represented over ZMod 2, the rank is k+4, and no sequence
of k fresh symmetric exchanges attains the prescribed set. -/
theorem prescribed_counterexample (k : ℕ) (hk : 4 ≤ k) :
    let d := k-4
    ∃ (M : Matroid (ExtendedLabel d)) (v : ExtendedLabel d → ExtendedVec d)
      (A B X : Set (ExtendedLabel d)),
      M = vectorMatroid (K := F) v ∧ M.E.Finite ∧
      M.eRank = (↑(k+4) : ℕ∞) ∧ M.IsBase A ∧ M.IsBase B ∧ Disjoint A B ∧
      X ⊆ A \ B ∧ X.ncard = k ∧ ¬ SerialExchange M A B X := by
  dsimp only
  let d := k-4
  have he : 8+d = k+4 := by dsimp [d]; omega
  have hx : 4+d = k := by dsimp [d]; omega
  refine ⟨expanded d,expandedColumn d,Aext d,Bext d,Xext d,
    expanded_binary d,toFinite _,?_,(expanded_bases d).1,(expanded_bases d).2,
    expanded_disjoint d,expanded_prescribed d,?_,expanded_no_serial d⟩
  · rw [expanded_rank,he]
  · rw [expanded_marked_card,hx]

end BasisExchange.P1.Obstruction
