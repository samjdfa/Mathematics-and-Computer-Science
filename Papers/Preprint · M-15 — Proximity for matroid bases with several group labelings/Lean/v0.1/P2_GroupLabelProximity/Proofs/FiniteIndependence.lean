import Mathlib

namespace BasisExchange.P2

open Finset

variable {E : Type} [DecidableEq E]

def BasisExchangeTest (F : Finset (Finset E)) : Prop :=
  ∀ X ∈ F, ∀ Y ∈ F, ∀ x ∈ X \ Y, ∃ y ∈ Y \ X, insert y (X.erase x) ∈ F

instance [Fintype E] (F : Finset (Finset E)) : Decidable (BasisExchangeTest F) := by
  unfold BasisExchangeTest
  infer_instance

def FamilyAdmissible (r : ℕ) (A B : Finset E) (F : Finset (Finset E)) : Prop :=
  Disjoint A B ∧ A.card = r ∧ B.card = r ∧ A ∈ F ∧ B ∈ F ∧
  (∀ T ∈ F, T ⊆ A ∪ B ∧ T.card = r) ∧ BasisExchangeTest F

instance [Fintype E] (r : ℕ) (A B : Finset E) (F : Finset (Finset E)) :
    Decidable (FamilyAdmissible r A B F) := by unfold FamilyAdmissible; infer_instance

def PresentedIndependent (F : Finset (Finset E)) (X : Finset E) : Prop :=
  ∃ A ∈ F, X ⊆ A

theorem presented_hereditary {F : Finset (Finset E)} {X Y : Finset E}
    (sub : X ⊆ Y) (hY : PresentedIndependent F Y) : PresentedIndependent F X := by
  obtain ⟨A, hA, hY⟩ := hY
  exact ⟨A, hA, sub.trans hY⟩

private theorem equal_card_diffs {X Y : Finset E} (h : X.card = Y.card) :
    (X \ Y).card = (Y \ X).card := by
  rw [card_sdiff, card_sdiff, inter_comm X Y, h]

/-- The independent sets of a finite basis presentation satisfy
augmentation. Maximize overlap with a fixed base containing the
larger independent set, among all bases containing the smaller one. -/
theorem presented_augmentation {F : Finset (Finset E)} {r : ℕ}
    (rank : ∀ T ∈ F, T.card = r) (exchange : BasisExchangeTest F)
    {X Y : Finset E} (hX : PresentedIndependent F X) (hY : PresentedIndependent F Y)
    (strict : X.card < Y.card) :
    ∃ y ∈ Y \ X, PresentedIndependent F (insert y X) := by
  classical
  obtain ⟨B, hB, YB⟩ := hY
  let candidates := F.filter (fun T => X ⊆ T)
  have inhabited : candidates.Nonempty := by
    obtain ⟨A, hA, XA⟩ := hX
    exact ⟨A, mem_filter.mpr ⟨hA, XA⟩⟩
  obtain ⟨A, hA, best⟩ := exists_max_image candidates (fun T => (T ∩ B).card) inhabited
  obtain ⟨aF, XA⟩ := mem_filter.mp hA
  by_cases success : ∃ y ∈ Y \ X, PresentedIndependent F (insert y X)
  · exact success
  · have away : Y \ X ⊆ B \ A := by
      intro y hy
      have hy' := mem_sdiff.mp hy
      refine mem_sdiff.mpr ⟨YB hy'.1, ?_⟩
      intro also
      apply success
      refine ⟨y, hy, A, aF, ?_⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | original
      · exact also
      · exact XA original
    have forced : A \ B ⊆ X \ Y := by
      intro x hx
      have loc := mem_sdiff.mp hx
      have xX : x ∈ X := by
        by_contra missing
        obtain ⟨y, hy, valid⟩ := exchange A aF B hB x hx
        have yloc := mem_sdiff.mp hy
        let T := insert y (A.erase x)
        have XT : X ⊆ T := by
          intro j h
          exact mem_insert_of_mem (mem_erase.mpr ⟨fun eq => missing (eq ▸ h), XA h⟩)
        have current : T ∈ candidates := mem_filter.mpr ⟨valid, XT⟩
        have eq : T ∩ B = insert y (A ∩ B) := by
          ext j
          simp only [T, mem_inter, mem_insert, mem_erase]
          constructor
          · rintro ⟨rfl | ⟨_, inA⟩, inB⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨inA, inB⟩
          · rintro (rfl | ⟨inA, inB⟩)
            · exact ⟨Or.inl rfl, yloc.1⟩
            · exact ⟨Or.inr ⟨fun eq => loc.2 (eq ▸ inB), inA⟩, inB⟩
        have larger : (T ∩ B).card = (A ∩ B).card + 1 := by
          rw [eq, card_insert_of_notMem (fun hb => yloc.2 (mem_inter.mp hb).1)]
        have cap := best T current
        omega
      exact mem_sdiff.mpr ⟨xX, fun h => loc.2 (YB h)⟩
    have eq := equal_card_diffs ((rank A aF).trans (rank B hB).symm)
    have sizes := (card_le_card away).trans ((le_of_eq eq.symm).trans (card_le_card forced))
    have cy := card_sdiff Y X
    have cx := card_sdiff X Y
    rw [inter_comm Y X] at cy
    have hI := card_le_card (show X ∩ Y ⊆ Y from inter_subset_right)
    have hJ := card_le_card (show X ∩ Y ⊆ X from inter_subset_left)
    omega

theorem presented_maximal_iff {F : Finset (Finset E)} (rank : ∀ T ∈ F, T.card = r)
    (X : Finset E) :
    (PresentedIndependent F X ∧ ∀ Y, PresentedIndependent F Y → X ⊆ Y → Y = X) ↔ X ∈ F := by
  constructor
  · rintro ⟨⟨A, hA, XA⟩, maximal⟩
    have eq := maximal A ⟨A, hA, fun _ h => h⟩ XA
    exact eq ▸ hA
  · intro hX
    refine ⟨⟨X, hX, fun _ h => h⟩, ?_⟩
    rintro Y ⟨B, hB, YB⟩ XY
    have small := card_le_card YB
    rw [rank B hB, ← rank X hX] at small
    exact (eq_of_subset_of_card_le XY small).symm

/-- Every independent subset has a maximal independent extension
inside any prescribed finite interval of sets. This is the maximality
input for the set-based matroid constructors. -/
theorem presented_maximal_extension (F : Finset (Finset E)) (I X : Finset E)
    (inside : I ⊆ X) (ind : PresentedIndependent F I) :
    ∃ J, PresentedIndependent F J ∧ I ⊆ J ∧ J ⊆ X ∧
      ∀ T, PresentedIndependent F T → J ⊆ T → T ⊆ X → T = J := by
  classical
  let S := X.powerset.filter (fun Y => I ⊆ Y ∧ PresentedIndependent F Y)
  have good : I ∈ S := mem_filter.mpr ⟨mem_powerset.mpr inside, inside, ind⟩
  obtain ⟨J, hJ, max⟩ := exists_max_image S Finset.card ⟨I, good⟩
  obtain ⟨JX, IJ, hInd⟩ := (show J ⊆ X ∧ I ⊆ J ∧ PresentedIndependent F J from
    ⟨mem_powerset.mp (mem_filter.mp hJ).1, (mem_filter.mp hJ).2⟩)
  refine ⟨J, hInd, IJ, JX, ?_⟩
  intro T it JT TX
  have member : T ∈ S := mem_filter.mpr ⟨mem_powerset.mpr TX, IJ.trans JT, it⟩
  exact (eq_of_subset_of_card_le JT (max T member)).symm

theorem presented_set_maximal_extension (F : Finset (Finset E)) (I X : Set E)
    (inside : I ⊆ X) (ind : ∃ B ∈ F, I ⊆ (B : Set E)) :
    ∃ J : Set E, (∃ B ∈ F, J ⊆ (B : Set E)) ∧ I ⊆ J ∧ J ⊆ X ∧
      ∀ T : Set E, (∃ B ∈ F, T ⊆ (B : Set E)) → J ⊆ T → T ⊆ X → T = J := by
  classical
  let carrier := F.biUnion id
  let fs (S : Set E) : Finset E := carrier.filter S
  have located (S : Set E) (h : ∃ B ∈ F, S ⊆ (B : Set E)) : S ⊆ (carrier : Set E) := by
    obtain ⟨B,hB,hSB⟩ := h
    intro x hx
    exact mem_biUnion.mpr ⟨B,hB,hSB hx⟩
  have hfs (S : Set E) (hS : S ⊆ (carrier : Set E)) : (↑(fs S) : Set E) = S := by
    ext e
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hS h,h⟩⟩
  have convert_ind (S : Set E) (ind : ∃ B ∈ F, S ⊆ (B : Set E)) :
      PresentedIndependent F (fs S) := by
    obtain ⟨B, hB, hS⟩ := ind
    exact ⟨B, hB, fun x hx => hS ((mem_filter.mp hx).2)⟩
  have convert_sub {S T : Set E} (le : S ⊆ T) : fs S ⊆ fs T :=
    fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1, le ((mem_filter.mp he).2)⟩
  obtain ⟨J, hJ, ij, jx, maximal⟩ :=
    presented_maximal_extension F (fs I) (fs X) (convert_sub inside) (convert_ind I ind)
  have JI : I ⊆ (J : Set E) := fun x hx => ij (mem_filter.mpr ⟨located I ind hx,hx⟩)
  have JX : (J : Set E) ⊆ X := fun x hx => (mem_filter.mp (jx hx)).2
  obtain ⟨B, hB, JB⟩ := hJ
  refine ⟨J, ⟨B, hB, JB⟩, JI, JX, ?_⟩
  intro T hT jT tX
  have included : J ⊆ fs T := fun x hx => mem_filter.mpr ⟨located T hT (jT hx), jT hx⟩
  have eq := maximal (fs T) (convert_ind T hT) included (convert_sub tX)
  rw [← hfs T (located T hT), eq]

end BasisExchange.P2
