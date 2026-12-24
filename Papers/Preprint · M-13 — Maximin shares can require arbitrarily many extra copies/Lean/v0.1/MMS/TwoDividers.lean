import MMS.RankedInput

open scoped BigOperators

namespace MMS.Rounding

/-- Cut and choose realizes both two-bundle shares on the original
goods. No comparison schedule or extra occurrence is required. -/
theorem two_dividers_no_copies
    (v : Fin 2 → Fin 6 → ℚ) (target : Fin 2 → ℚ)
    (h : TriplePartitions v target) :
    ∃ C : Ordered.Allocation (Fin 2) (Fin 6),
      (∀ a, target a ≤ ∑ g ∈ C a, v a g) ∧ Ordered.copies C = 0 ∧
        ∀ g, (Ordered.recipients C g).card ≤ 1 := by
  classical
  obtain ⟨B,_,hUnique,hB⟩ := h 0
  obtain ⟨P,_,hUnique',hP⟩ := h 1
  have sum_partition (Q : Fin 2 → Finset (Fin 6)) (h : ∀ g, ∃! i, g ∈ Q i) :
      (∑ i : Fin 2, ∑ g ∈ Q i, v 1 g) = ∑ g : Fin 6, v 1 g := by
    have hU : Finset.univ.biUnion Q = Finset.univ := by
      ext g
      obtain ⟨i,hi,_⟩ := h g
      exact ⟨fun _ => Finset.mem_univ _,fun _ => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩⟩
    have hd : (↑(Finset.univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint Q := by
      intro i _ j _ hne
      exact Finset.disjoint_left.mpr (fun g hi hj => by
        obtain ⟨k,_,hk⟩ := h g
        exact hne ((hk _ hi).trans (hk _ hj).symm))
    rw [← Finset.sum_biUnion hd,hU]
  have hsumB := sum_partition B hUnique
  have hsumP := sum_partition P hUnique'
  rw [Fin.sum_univ_two] at hsumB hsumP
  have hChoice : ∃ i : Fin 2, target 1 ≤ ∑ g ∈ B i, v 1 g := by
    by_contra! hn
    have h₀ := hn 0
    have h₁ := hn 1
    have hp₀ := hP 0
    have hp₁ := hP 1
    linarith
  obtain ⟨i,hi⟩ := hChoice
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 1 i
  let C := B ∘ σ
  have hSat (a : Fin 2) : target a ≤ ∑ g ∈ C a, v a g := by
    fin_cases a
    · exact hB (σ 0)
    · simpa [C,σ] using hi
  have hcap (g : Fin 6) : (Ordered.recipients C g).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨j,_,hj⟩ := hUnique g
    exact σ.injective ((hj _ (Finset.mem_filter.mp ha).2).trans
      (hj _ (Finset.mem_filter.mp hb).2).symm)
  have hZero : Ordered.copies C = 0 := by
    unfold Ordered.copies
    exact Finset.sum_eq_zero fun g _ => Nat.sub_eq_zero_of_le (hcap g)
  exact ⟨C,hSat,hZero,hcap⟩

end MMS.Rounding
