import P2_GroupLabelProximity.Proofs.FiniteIndependence

namespace BasisExchange.P2

open Finset

variable {E : Type} [DecidableEq E]

/-- Finite equal-rank base presentations satisfy the matroid base
axioms. Supplied with the ordinary finite base-axiom constructor,
the only set-side exchange obligation is handled by finsetification. -/
theorem matroid_of_family {r : ℕ} {A B : Finset E} {F : Finset (Finset E)}
    (data : FamilyAdmissible r A B F) :
    ∃ M : Matroid E, M.E = (↑(A ∪ B) : Set E) ∧
      ∀ T : Finset E, T ∈ F ↔ M.IsBase (T : Set E) := by
  classical
  obtain ⟨_, _, _, hA, _, contained, exchange⟩ := data
  let Base (X : Set E) := ∃ T ∈ F, (↑T : Set E) = X
  have inhabited : ∃ X, Base X := ⟨A, A, hA, rfl⟩
  have ground : ∀ X, Base X → X ⊆ (↑(A ∪ B) : Set E) := by
    rintro X ⟨T, hT, rfl⟩
    exact (contained T hT).1
  have exch : ∀ X Y, Base X → Base Y → ∀ x ∈ X \ Y,
      ∃ y ∈ Y \ X, Base (insert y (X \ {x})) := by
    rintro X Y ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩ x hx
    obtain ⟨y, hy, h⟩ := exchange S hS T hT x (by simpa using hx)
    exact ⟨y, by simpa using hy, insert y (S.erase x), h, by simp⟩
  have independent_iff (I : Set E) :
      (∃ T ∈ F, I ⊆ (T : Set E)) ↔ ∃ X, Base X ∧ I ⊆ X := by
    constructor
    · rintro ⟨T, hT, hI⟩
      exact ⟨T, ⟨T, hT, rfl⟩, hI⟩
    · rintro ⟨X, ⟨T, hT, rfl⟩, hI⟩
      exact ⟨T, hT, hI⟩
  have extension (I X : Set E) (IX : I ⊆ X) (ind : ∃ Y, Base Y ∧ I ⊆ Y) :
      ∃ J : Set E, (∃ Y, Base Y ∧ J ⊆ Y) ∧ I ⊆ J ∧ J ⊆ X ∧
        ∀ K : Set E, (∃ Y, Base Y ∧ K ⊆ Y) → J ⊆ K → K ⊆ X → K ⊆ J := by
    obtain ⟨J, hJ, IJ, JX, maximal⟩ :=
      presented_set_maximal_extension F I X IX ((independent_iff I).mpr ind)
    refine ⟨J, (independent_iff J).mp hJ, IJ, JX, ?_⟩
    intro K hK JK KX
    rw [maximal K ((independent_iff K).mpr hK) JK KX]
  have maximal_for (I X : Set E) (IX : I ⊆ X) (ind : ∃ Y, Base Y ∧ I ⊆ Y) :
      ∃ J : Set E, I ⊆ J ∧ Maximal (fun K => (∃ Y, Base Y ∧ K ⊆ Y) ∧ K ⊆ X) J := by
    obtain ⟨J, hJ, IJ, JX, maximal⟩ := extension I X IX ind
    exact ⟨J, IJ, ⟨hJ, JX⟩, fun K hK JK => maximal K hK.1 JK hK.2⟩
  have construction : ∃ M : Matroid E, M.E = (↑(A ∪ B) : Set E) ∧
      ∀ X, M.IsBase X ↔ Base X := by
    first
    | let M : Matroid E := by
        refine ⟨(↑(A ∪ B) : Set E), Base, ?_, ?_, ?_, ?_⟩
        all_goals first
          | exact inhabited
          | exact exch
          | exact ground
          | exact fun X _ I hI hIX => maximal_for I X hIX hI
          | exact fun X _ I hIX hI => maximal_for I X hIX hI
          | exact fun X I hI hIX => maximal_for I X hIX hI
          | exact fun X I hIX hI => maximal_for I X hIX hI
      exact ⟨M, rfl, fun _ => Iff.rfl⟩
    | let M := Matroid.ofBase (↑(A ∪ B) : Set E) Base inhabited exch ground
      exact ⟨M, rfl, fun _ => Iff.rfl⟩
    | let M := Matroid.ofBase (↑(A ∪ B) : Set E) Base inhabited ground exch
      exact ⟨M, rfl, fun _ => Iff.rfl⟩
    | exact?
  obtain ⟨M, actual, bases⟩ := construction
  refine ⟨M, actual, fun T => (show T ∈ F ↔ Base (T : Set E) from ?_).trans (bases _).symm⟩
  constructor
  · exact fun h => ⟨T, h, rfl⟩
  · rintro ⟨U, hU, h⟩
    exact (Finset.coe_injective h) ▸ hU

end BasisExchange.P2
