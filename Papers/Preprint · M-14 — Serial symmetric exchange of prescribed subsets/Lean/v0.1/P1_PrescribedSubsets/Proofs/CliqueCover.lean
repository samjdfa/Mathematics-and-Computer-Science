import P1_PrescribedSubsets.Proofs.FiniteLegality

/-! Reduce the classification to spanning maximal cliques of a finite run. -/
namespace BasisExchange.P1.BinaryTypes

open Set Submodule
open scoped Classical

variable {E : Type} [Fintype E] {X : Set E}

def cliqueFinite (R : FiniteFamily X) (C : Finset (Pair X)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, insert a {b} ∈ R

theorem cliqueFinite_iff (R : FiniteFamily X) (C : Finset (Pair X)) :
    cliqueFinite R C ↔ clique (asFamily R) (↑C : Set (Pair X)) := by
  constructor
  · intro h a ha b hb
    exact ⟨{a,b},h a ha b hb,by simp⟩
  · intro h a ha b hb
    obtain ⟨T,hT,he⟩ := h a ha b hb
    have hEq : T = {a,b} := Finset.coe_injective (by simpa using he)
    exact hEq ▸ hT

def IsMaximalClique (U : Finset (Pair X)) (R : FiniteFamily X) (C : Finset (Pair X)) : Prop :=
  C ⊆ U ∧ cliqueFinite R C ∧
    ∀ D ⊆ U, cliqueFinite R D → C ⊆ D → D = C

theorem maximalClique_extension (U : Finset (Pair X)) (R : FiniteFamily X)
    (C : Finset (Pair X)) (hC : C ⊆ U) (hc : cliqueFinite R C) :
    ∃ D, C ⊆ D ∧ IsMaximalClique U R D := by
  induction h : U.card-C.card using Nat.strong_induction_on generalizing C with
  | h n ih =>
    by_cases hmax : ∀ D ⊆ U, cliqueFinite R D → C ⊆ D → D = C
    · exact ⟨C,subset_rfl,hC,hc,hmax⟩
    · push_neg at hmax
      obtain ⟨D,hD,hd,hCD,hne⟩ := hmax
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hCD,hne.symm⟩)
      have hle := Finset.card_le_card hD
      have hr : U.card-D.card < n := by omega
      obtain ⟨M,hDM,hM⟩ := ih _ hr D hD hd rfl
      exact ⟨M,hCD.trans hDM,hM⟩

/-- It suffices to check the spanning maximal cliques of the computed
graph. The kernels of the pool tests and the classification itself
remain separate proof obligations. -/
theorem cover_of_maximalClique (U : Finset (Pair X)) (R : FiniteFamily X)
    (hU : (↑U : Set (Pair X)) = nonzero X)
    (hcover : ∀ C, IsMaximalClique U R C →
      delta X ∈ span F (outer '' (↑C : Set (Pair X))) →
      ∃ P Q : Submodule F (X → F),
        Module.finrank F P = 2 ∧ Module.finrank F Q = 2 ∧ fits (↑C : Set (Pair X)) P Q) :
    cover (asFamily R) := by
  intro H hH hclq hspan
  let C := H.toFinset
  have hC : (↑C : Set (Pair X)) = H := Set.coe_toFinset _
  have hcU : C ⊆ U := Finset.coe_subset.mp (by simpa [hC,hU] using hH)
  have hclq' : cliqueFinite R C := (cliqueFinite_iff R C).mpr (hC.symm ▸ hclq)
  obtain ⟨D,hCD,hD⟩ := maximalClique_extension U R C hcU hclq'
  have hsub : H ⊆ (↑D : Set (Pair X)) := hC ▸ Finset.coe_subset.mpr hCD
  obtain ⟨P,Q,hP,hQ,hfits⟩ := hcover D hD (span_mono (image_mono hsub) hspan)
  exact ⟨P,Q,hP,hQ,fun p hp => hfits p (hsub hp)⟩

end BasisExchange.P1.BinaryTypes
