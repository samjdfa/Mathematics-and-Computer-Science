import P1_PrescribedSubsets.Proofs.MinimumTemplate

/-! The other Appendix A consequences from the same canonical scan. -/
namespace BasisExchange.P1.BinaryTypes.FiveTrades

open Set Matroid Represented Coordinates Serial Appendix

noncomputable section
open scoped Classical

variable {E V W K : Type} [Fintype E] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Field K] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] {v : E → V} {w : E → W} {A B X : Set E}

theorem four_of_two_representations {k : ℕ} (cert : canonicalCertificate k = true)
    (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B) (hx : X ⊆ A \ B)
    (h4 : X.ncard = 4) (hfield : ringChar K ≠ 2)
    (hmatroid : VM F v = VM K w) :
    OrderedExchange (VM F v) A B X := by
  have hs := canonical_failureSeparates cert ha hb
  rw [hmatroid] at ha hb hs ⊢
  exact four_of_other_characteristic ha hb hx h4 hfield hs

theorem extend_triple_from_canonical {k : ℕ} (cert : canonicalCertificate k = true)
    (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hx : X ⊆ A \ B) (h3 : X.ncard = 3) (hr : 4 ≤ (A \ B).ncard) :
    ∃ Z ⊆ A \ B, X ⊆ Z ∧ Z.ncard = 4 ∧ OrderedExchange (VM F v) A B Z :=
  triple_of_classification ha hb hx h3 hr (canonical_failureSeparates cert ha hb)

theorem eight_partners_of_failure {k : ℕ} (cert : canonicalCertificate k = true)
    (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hx : X ⊆ A \ B) (h4 : X.ncard = 4)
    (hno : ¬ OrderedExchange (VM F v) A B X) : 8 ≤ (B \ A).ncard := by
  obtain ⟨f,g,a,hf,hg,ht⟩ := (classification_from_canonical cert ha hb hx h4).mp hno
  let u := readType v f g (fun i => (a i).val)
  let H := readSupport v f g (fun i => (a i).val) A B
  have hI := identity_readSupport hb hf hg hx a
  have h8 := template_support_card_ge_eight ht hI
  have hsub : H ⊆ u '' (B \ A) := by
    rintro _ ⟨b,hb',rfl,_,_⟩
    exact mem_image_of_mem _ hb'
  exact (h8.trans (ncard_le_ncard hsub)).trans ncard_image_le

end
end BasisExchange.P1.BinaryTypes.FiveTrades
