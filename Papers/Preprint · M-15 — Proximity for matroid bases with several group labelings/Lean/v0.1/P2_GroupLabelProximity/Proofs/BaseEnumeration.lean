import P2_GroupLabelProximity.Proofs.BoundedSpanDecision
import P2_GroupLabelProximity.Proofs.PresentedMatroid

namespace BasisExchange.P2

open Finset

variable {E : Type} [Fintype E] [DecidableEq E]

theorem exchange_of_family {M : Matroid E} {F : Finset (Finset E)}
    (base : ∀ T : Finset E, T ∈ F ↔ M.IsBase (T : Set E)) : BasisExchangeTest F := by
  intro X hX Y hY x hx
  have xx := mem_sdiff.mp hx
  obtain ⟨y, hy, after⟩ := ((base X).mp hX).exchange ((base Y).mp hY)
    (e := x) ⟨xx.1, xx.2⟩
  refine ⟨y, mem_sdiff.mpr ⟨hy.1, hy.2⟩, (base _).mpr ?_⟩
  simpa [coe_insert, coe_erase] using after

def presentationTest (k r : ℕ) : Bool :=
  decide (∃ A B : Finset (Fin (2 * r)), ∃ F : Finset (Finset (Fin (2 * r))),
    FamilyAdmissible r A B F ∧
      ∃ c : Finset (Fin (2 * r)) → Fin k, finiteColorTest r B (F.erase B) c = true)

theorem certified_of_presentation {k r : ℕ} (hr : 0 < r)
    (accepted : presentationTest k r = true) : Nonempty (SpanCertificate k r) := by
  rw [presentationTest, decide_eq_true_eq] at accepted
  obtain ⟨A, B, F, data, c, accepted⟩ := accepted
  obtain ⟨M, ground, bases⟩ := matroid_of_family data
  obtain ⟨disj, hA, hB, aF, bF, inside, _⟩ := data
  have size : (A ∪ B).card = 2 * r := by
    rw [card_union_of_disjoint disj, hA, hB]
    omega
  have outside := (finiteColorTest_correct (A ∪ B) B r hr hB subset_union_right size
    (F.erase B) (fun T hT => inside T (mem_erase.mp hT).2) c).mp accepted
  let color : OtherBasis M B → Fin k := fun T => c T.val
  have eq (i : Fin k) : colorFamily color i =
      {T : Finset (Fin (2 * r)) | T ∈ F.erase B ∧ c T = i} := by
    ext T
    constructor
    · rintro ⟨U, rfl, hU⟩
      exact ⟨mem_erase.mpr ⟨U.property.2, (bases _).mpr U.property.1⟩, hU⟩
    · rintro ⟨hT, hc⟩
      have ht := mem_erase.mp hT
      exact ⟨⟨T, (bases _).mp ht.2, ht.1⟩, rfl, hc⟩
  refine ⟨⟨Fin (2*r), inferInstance, inferInstance, M, A, B, disj, ground,
    (bases _).mp aF, (bases _).mp bF, hA, color, ?_⟩⟩
  intro i
  simpa only [colorSpan, eq i] using outside i

/-- Forward enumeration on a fixed 2r-element carrier. Transport
from a possibly larger carrier uses restriction to the actual ground. -/
theorem presentation_of_color {k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    {M : Matroid (Fin (2*r))} {A B : Finset (Fin (2*r))}
    (disj : Disjoint A B) (ground : M.E = (↑(A ∪ B) : Set (Fin (2*r))))
    (aBase : M.IsBase (A : Set (Fin (2*r)))) (bBase : M.IsBase (B : Set (Fin (2*r))))
    (hA : A.card = r) (color : OtherBasis M B → Fin k)
    (outside : ∀ i, incidence B ∉ colorSpan color i) :
    presentationTest k r = true := by
  classical
  let F := (univ : Finset (Finset (Fin (2*r)))).filter (fun T => M.IsBase (T : Set (Fin (2*r))))
  have bases (T : Finset (Fin (2*r))) : T ∈ F ↔ M.IsBase (T : Set (Fin (2*r))) := by simp [F]
  have hB := (bases_card_eq bBase aBase).trans hA
  have size : (A ∪ B).card = 2 * r := by rw [card_union_of_disjoint disj, hA, hB]; omega
  have family (T : Finset (Fin (2*r))) (hT : T ∈ F) : T ⊆ A ∪ B ∧ T.card = r := by
    have base := (bases _).mp hT
    exact ⟨fun e he => by have inside := base.subset_ground he; rwa [ground] at inside,
      (bases_card_eq base aBase).trans hA⟩
  let c (T : Finset (Fin (2*r))) : Fin k :=
    if h : M.IsBase (T : Set (Fin (2*r))) ∧ T ≠ B then color ⟨T, h⟩ else ⟨0, hk⟩
  rw [presentationTest, decide_eq_true_eq]
  refine ⟨A, B, F, ⟨disj, hA, hB, (bases _).mpr aBase, (bases _).mpr bBase,
    family, exchange_of_family bases⟩, c, ?_⟩
  apply (finiteColorTest_correct (A ∪ B) B r hr hB subset_union_right size
    (F.erase B) (fun T hT => family T (mem_erase.mp hT).2) c).mpr
  intro i
  have eq : {T : Finset (Fin (2*r)) | T ∈ F.erase B ∧ c T = i} = colorFamily color i := by
    ext T
    constructor
    · rintro ⟨hT, hc⟩
      have ht := mem_erase.mp hT
      let ct : OtherBasis M B := ⟨T, (bases _).mp ht.2, ht.1⟩
      exact ⟨ct, rfl, by simpa [c, ct.property] using hc⟩
    · rintro ⟨U, rfl, hc⟩
      exact ⟨mem_erase.mpr ⟨U.property.2, (bases _).mpr U.property.1⟩,
        by simpa [c, U.property] using hc⟩
  rw [eq]
  exact outside i

end BasisExchange.P2
