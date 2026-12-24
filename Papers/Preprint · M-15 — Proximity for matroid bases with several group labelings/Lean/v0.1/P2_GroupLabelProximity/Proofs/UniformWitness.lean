import P2_GroupLabelProximity.Proofs.ComputableOptimal

namespace BasisExchange.P2

open Finset

theorem uniform_basis_matroid {E : Type} [DecidableEq E] [Fintype E]
    (r : ℕ) (A B : Finset E) (disj : Disjoint A B) (hA : A.card = r) (hB : B.card = r) :
    ∃ M : Matroid E, M.E = (↑(A ∪ B) : Set E) ∧
      ∀ T : Finset E, M.IsBase (T : Set E) ↔ T ⊆ A ∪ B ∧ T.card = r := by
  let F := (A ∪ B).powersetCard r
  have exchanged : BasisExchangeTest F := by
    intro X hX Y hY x hx
    have basisX := mem_powersetCard.mp hX
    have basisY := mem_powersetCard.mp hY
    have fromX := mem_sdiff.mp hx
    have existsY : ∃ y, y ∈ Y \ X := by
      by_contra! no
      have included : Y ⊆ X := fun y hy => by
        by_contra outside
        exact no y (mem_sdiff.mpr ⟨hy, outside⟩)
      have eq : Y = X := eq_of_subset_of_card_le included (by rw [basisY.2, basisX.2])
      exact fromX.2 (eq.symm ▸ fromX.1)
    obtain ⟨y, hy⟩ := existsY
    have fromY := mem_sdiff.mp hy
    refine ⟨y, hy, mem_powersetCard.mpr ⟨?_, ?_⟩⟩
    · intro e he
      rcases mem_insert.mp he with rfl | after
      · exact basisY.1 fromY.1
      · exact basisX.1 (mem_erase.mp after).2
    · rw [card_insert_of_notMem (fun h => fromY.2 (mem_erase.mp h).2),
        card_erase_of_mem fromX.1]
      have pos : 0 < X.card := card_pos.mpr ⟨x, fromX.1⟩
      omega
  have aF : A ∈ F := mem_powersetCard.mpr ⟨subset_union_left, hA⟩
  have bF : B ∈ F := mem_powersetCard.mpr ⟨subset_union_right, hB⟩
  obtain ⟨M, ground, bases⟩ :=
    matroid_of_family ⟨disj, hA, hB, aF, bF, fun _ => mem_powersetCard.mp, exchanged⟩
  exact ⟨M, ground, fun T => (bases T).symm.trans mem_powersetCard⟩

private def leftHalf (r : ℕ) : Finset (Fin r ⊕ Fin r) :=
  (univ : Finset (Fin r)).map ⟨Sum.inl, Sum.inl_injective⟩

private def rightHalf (r : ℕ) : Finset (Fin r ⊕ Fin r) :=
  (univ : Finset (Fin r)).map ⟨Sum.inr, Sum.inr_injective⟩

/-- The uniform example of Section 1 is an actual proximity instance
requiring the replacement of every element of the initial basis. -/
theorem uniform_lower_bound {k : ℕ} (hk : 0 < k) :
    2^k - 1 ≤ dStar k hk := by
  let r := 2^k - 1
  let E := Fin r ⊕ Fin r
  let A := leftHalf r
  let B := rightHalf r
  have hA : A.card = r := by simp [A, leftHalf]
  have hB : B.card = r := by simp [B, rightHalf]
  have disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e he hB
    obtain ⟨a, _, rfl⟩ := mem_map.mp he
    obtain ⟨b, _, eq⟩ := mem_map.mp hB
    cases eq
  obtain ⟨M, _, uniform⟩ := uniform_basis_matroid r A B disj hA hB
  obtain ⟨start, good, unique, distance⟩ := cyclic_uniform_feasibility k A B disj hA hB uniform
  let p : ProximityInstance k :=
    ⟨E, inferInstance, inferInstance, (fun i => ZMod (2 ^ (i.val+1))), inferInstance,
      M, cyclicLabels k A, cyclicForbidden k, A, start, ⟨B, good⟩⟩
  obtain ⟨T, feasible, near⟩ := universal_dStar k hk p
  change Feasible M univ (cyclicLabels k A) (cyclicForbidden k) T at feasible
  change (A \ T).card ≤ dStar k hk at near
  rwa [unique T feasible, distance] at near

end BasisExchange.P2
