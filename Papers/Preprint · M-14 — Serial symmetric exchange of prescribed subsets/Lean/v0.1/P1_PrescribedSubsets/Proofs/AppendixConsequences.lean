import P1_PrescribedSubsets.Proofs.CanonicalCertificate

/-! The paper's conclusions from one canonical finite certificate. -/
namespace BasisExchange.P1.BinaryTypes.FiveTrades

open Set Matroid Submodule Represented Coordinates Serial Cut Appendix

noncomputable section
open scoped Classical

variable {E V : Type} [Fintype E] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] {v : E → V} {A B X : Set E}

private def enumerateFour (h4 : X.ncard = 4) : Fin 4 ≃ X := by
  have hcard : Fintype.card X = 4 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,h4]
  exact (Fintype.equivFinOfCardEq hcard).symm

/-- Exact Appendix A classification with the single canonical
finite calculation left as a Boolean assertion. -/
theorem classification_from_canonical {k : ℕ} (cert : canonicalCertificate k = true)
    (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hx : X ⊆ A \ B) (h4 : X.ncard = 4) :
    (¬ OrderedExchange (VM F v) A B X) ↔
      ∃ (f g : E → V →ₗ[F] F) (a : Fin 4 ≃ X),
        Coord F v A f ∧ Coord F v B g ∧
        ∀ p ∈ readSupport v f g (fun i => (a i).val) A B, p ∈ template := by
  constructor
  · intro hno
    obtain ⟨f,hf⟩ := coords ha
    obtain ⟨g,hg⟩ := coords hb
    have hc := failure_candidate ha hb hf hg hx h4 hno
    obtain ⟨a,hA⟩ := candidate_template_of_canonical cert (enumerateFour h4) hc
    exact ⟨f,g,a,hf,hg,readSupport_template_of_subset a hA⟩
  · rintro ⟨f,g,a,hf,hg,ht⟩
    exact (separated_of_template ha hb hf hg hx a ht).2

theorem canonical_failureSeparates {k : ℕ} (cert : canonicalCertificate k = true)
    (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B) :
    FailureSeparates (VM F v) A B := by
  intro X hx h4 hno
  obtain ⟨f,g,a,hf,hg,ht⟩ := (classification_from_canonical cert ha hb hx h4).mp hno
  exact (separated_of_template ha hb hf hg hx a ht).1

/-- The four-set conclusion, including the serial case and the
normalized nonserial case of the trade table. -/
theorem canonical_five_exchanges {k : ℕ} (cert : canonicalCertificate k = true)
    (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hx : X ⊆ A \ B) (h4 : X.ncard = 4) :
    ∃ n ≤ 5, ∃ Y ⊆ B \ A, Walk (VM F v) A B n ((A \ X) ∪ Y) ((B \ Y) ∪ X) := by
  by_cases he : OrderedExchange (VM F v) A B X
  · obtain ⟨Y,path⟩ := (serial_iff_ordered ha hb).mpr he
    exact ⟨X.ncard,by omega,Y,(path_subsets path).2,fresh_walk ha hb path⟩
  · obtain ⟨f,g,a,hf,hg,ht⟩ := (classification_from_canonical cert ha hb hx h4).mp he
    exact ⟨5,le_rfl,five_of_template ha hb hf hg hx a ht⟩

end
end BasisExchange.P1.BinaryTypes.FiveTrades
