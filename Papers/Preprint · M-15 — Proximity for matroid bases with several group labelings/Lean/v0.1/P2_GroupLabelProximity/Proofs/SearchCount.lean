import P2_GroupLabelProximity.Proofs.Consequences

namespace BasisExchange.P2

open Finset

variable {E : Type} [DecidableEq E] [Fintype E]

def exchanges (A : Finset E) (j : ℕ) : Finset (Finset E) :=
  (A.powersetCard j ×ˢ ((univ : Finset E) \ A).powersetCard j).image
    fun xy => (A \ xy.1) ∪ xy.2

private theorem exchange_sdiff {A X Y : Finset E} (hX : X ⊆ A)
    (hY : Y ⊆ (univ : Finset E) \ A) :
    A \ ((A \ X) ∪ Y) = X ∧ ((A \ X) ∪ Y) \ A = Y := by
  constructor
  · ext e
    have xu : e ∈ X → e ∈ A := hX
    have yu : e ∈ Y → e ∉ A := fun h => (mem_sdiff.mp (hY h)).2
    simp only [mem_sdiff, mem_union]
    tauto
  · ext e
    have yu : e ∈ Y → e ∉ A := fun h => (mem_sdiff.mp (hY h)).2
    simp only [mem_sdiff, mem_union]
    tauto

theorem mem_exchanges_iff {A T : Finset E} {j : ℕ} :
    T ∈ exchanges A j ↔ (A \ T).card = j ∧ (T \ A).card = j := by
  constructor
  · intro ht
    obtain ⟨⟨X,Y⟩, hxy, rfl⟩ := mem_image.mp ht
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    obtain ⟨subX, sizeX⟩ := mem_powersetCard.mp hx
    obtain ⟨subY, sizeY⟩ := mem_powersetCard.mp hy
    obtain ⟨eqX, eqY⟩ := exchange_sdiff subX subY
    exact ⟨eqX ▸ sizeX, eqY ▸ sizeY⟩
  · rintro ⟨hx, hy⟩
    apply mem_image.mpr
    refine ⟨(A \ T, T \ A), mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨sdiff_subset, hx⟩, mem_powersetCard.mpr ⟨?_, hy⟩⟩, ?_⟩
    · exact fun e he => mem_sdiff.mpr ⟨mem_univ e, (mem_sdiff.mp he).2⟩
    · ext e
      simp only [mem_union, mem_sdiff]
      tauto

theorem card_exchanges (A : Finset E) (j : ℕ) :
    (exchanges A j).card = A.card.choose j * (Fintype.card E - A.card).choose j := by
  unfold exchanges
  rw [card_image_of_injOn, card_product, card_powersetCard, card_powersetCard,
    card_sdiff_of_subset (subset_univ A), card_univ]
  intro xy hx uv hu eq
  obtain ⟨hx₁, hx₂⟩ := mem_product.mp hx
  obtain ⟨hu₁, hu₂⟩ := mem_product.mp hu
  obtain ⟨eq₁, eq₂⟩ := exchange_sdiff (mem_powersetCard.mp hx₁).1 (mem_powersetCard.mp hx₂).1
  obtain ⟨eq₁', eq₂'⟩ := exchange_sdiff (mem_powersetCard.mp hu₁).1 (mem_powersetCard.mp hu₂).1
  exact Prod.ext (eq₁.symm.trans ((congrArg (A \ ·) eq).trans eq₁'))
    (eq₂.symm.trans ((congrArg (· \ A) eq).trans eq₂'))

/-- The exact candidate count per distance and the search bound in §5. -/
theorem card_exchange_search_le (A : Finset E) (D : ℕ) :
    ((range (min D (min A.card (Fintype.card E - A.card)) + 1)).biUnion (exchanges A)).card ≤
      ∑ j ∈ range (min D (min A.card (Fintype.card E - A.card)) + 1),
        A.card.choose j * (Fintype.card E - A.card).choose j := by
  classical
  simpa only [card_exchanges] using
    (show ((range (min D (min A.card (Fintype.card E - A.card)) + 1)).biUnion (exchanges A)).card ≤
      ∑ j ∈ range (min D (min A.card (Fintype.card E - A.card)) + 1), (exchanges A j).card
      from by first | exact card_biUnion_le | exact card_biUnion_le _ _)

end BasisExchange.P2
