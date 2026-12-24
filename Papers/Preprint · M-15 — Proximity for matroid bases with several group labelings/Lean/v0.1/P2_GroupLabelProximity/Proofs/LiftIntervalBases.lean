import P2_GroupLabelProximity.Proofs.PresentedMatroid
import P2_GroupLabelProximity.Proofs.Sparse

namespace BasisExchange.P2

open Finset

variable {E : Type} [DecidableEq E]

/-- Finite bases of the restricted lift interval, presented directly
by basis exchange. The common contracted set never participates in
the exchange. -/
theorem matroid_of_lift_interval (M : Matroid E) (A B C : Finset E)
    (separate : Disjoint A B) (common : Disjoint (A ∪ B) C)
    (hA : M.IsBase (↑(A ∪ C) : Set E)) (hB : M.IsBase (↑(B ∪ C) : Set E)) :
    ∃ M' : Matroid E, M'.E = (↑(A ∪ B) : Set E) ∧
      ∀ T : Finset E, M'.IsBase (T : Set E) ↔
        T ⊆ A ∪ B ∧ M.IsBase (↑(T ∪ C) : Set E) := by
  classical
  let F := (A ∪ B).powerset.filter (fun T => M.IsBase (↑(T ∪ C) : Set E))
  have member (T : Finset E) :
      T ∈ F ↔ T ⊆ A ∪ B ∧ M.IsBase (↑(T ∪ C) : Set E) := by simp [F]
  have hA0 : A ∈ F := (member A).mpr ⟨subset_union_left,hA⟩
  have hB0 : B ∈ F := (member B).mpr ⟨subset_union_right,hB⟩
  have card (T : Finset E) (hT : T ∈ F) : T.card = A.card := by
    obtain ⟨inside, base⟩ := (member T).mp hT
    have lift := bases_card_eq base hA
    rw [card_union_of_disjoint (common.mono_left inside),
      card_union_of_disjoint (common.mono_left subset_union_left)] at lift
    omega
  have exchange : BasisExchangeTest F := by
    intro X hX Y hY x hx
    obtain ⟨inX, baseX⟩ := (member X).mp hX
    obtain ⟨inY, baseY⟩ := (member Y).mp hY
    have xX := (mem_sdiff.mp hx).1
    have xnotY := (mem_sdiff.mp hx).2
    have xnotC : x ∉ C := fun h => disjoint_left.mp common (inX xX) h
    have xIn : x ∈ (↑(X ∪ C) : Set E) \ (↑(Y ∪ C) : Set E) :=
      ⟨mem_union.mpr (Or.inl xX), fun h => (mem_union.mp h).elim xnotY xnotC⟩
    obtain ⟨y, hy, switched⟩ := baseX.exchange baseY (e := x) xIn
    have yY : y ∈ Y := (mem_union.mp hy.1).resolve_right (fun h => hy.2 (mem_union.mpr (Or.inr h)))
    have ynotX : y ∉ X := fun h => hy.2 (mem_union.mpr (Or.inl h))
    refine ⟨y, mem_sdiff.mpr ⟨yY,ynotX⟩, (member _).mpr ⟨?_, ?_⟩⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact inY yY
      · exact inX (mem_erase.mp ht).2
    · have eq : insert y ((↑(X ∪ C) : Set E) \ {x}) =
        (↑(insert y (X.erase x) ∪ C) : Set E) := by
        ext j
        simp only [coe_union, coe_insert, coe_erase, Set.mem_insert_iff, Set.mem_union,
          Set.mem_diff, Set.mem_singleton_iff, mem_coe]
        by_cases at : j = x
        · subst j
          simp [xnotC]
        · simp [at]
          tauto
      exact eq ▸ switched
  obtain ⟨M', ground, bases⟩ := matroid_of_family
    ⟨separate, rfl, card B hB0, hA0, hB0,
      (fun T hT => ⟨((member T).mp hT).1, card T hT⟩), exchange⟩
  exact ⟨M', ground, fun T => (bases T).symm.trans (member T)⟩

end BasisExchange.P2
