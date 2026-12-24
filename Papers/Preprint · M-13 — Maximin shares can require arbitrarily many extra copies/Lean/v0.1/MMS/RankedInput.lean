import MMS.RankAllocation

open scoped BigOperators

namespace MMS.Rounding

variable {n : ℕ}

def TriplePartitions (v : Fin n → Fin (3*n) → ℚ) (target : Fin n → ℚ) : Prop :=
  ∀ a, ∃ B : Fin n → Finset (Fin (3*n)), (∀ j, (B j).card = 3) ∧
    (∀ g, ∃! j, g ∈ B j) ∧ (∀ j, target a ≤ ∑ g ∈ B j, v a g)

private theorem rank_witness (v : Fin n → Fin (3*n) → ℚ) (target : Fin n → ℚ)
    (ht : TriplePartitions v target) :
    ∃ P : RankedPartitions n, ∀ a j, target a ≤ ∑ i : Fin 3, v a (P.rank a (j,i)) := by
  classical
  choose B hB hCover hValue using ht
  let slot (a j : Fin n) : Fin 3 ≃ B a j :=
    Fintype.equivOfCardEq (by simp [hB a j])
  let f (a : Fin n) (x : Fin n × Fin 3) := (slot a x.1 x.2).val
  have hbij (a : Fin n) : Function.Bijective (f a) := by
    constructor
    · rintro ⟨j,i⟩ ⟨j',i'⟩ he
      obtain ⟨k,_,hk⟩ := hCover a (slot a j i).val
      have hp := hk j (slot a j i).property
      have hp' := hk j' (he.symm ▸ (slot a j' i').property)
      obtain rfl := hp'.trans hp.symm
      exact Prod.ext rfl ((slot a j).injective (Subtype.ext he))
    · intro g
      obtain ⟨j,hj,_⟩ := hCover a g
      exact ⟨(j,(slot a j).symm ⟨g,hj⟩),congrArg Subtype.val ((slot a j).apply_symm_apply _)⟩
  refine ⟨⟨f,hbij⟩,fun a j => ?_⟩
  have hsum : (∑ i : Fin 3, v a (f a (j,i))) = ∑ g ∈ B a j, v a g := by
    calc
      _ = ∑ g : B a j, v a g.val := Fintype.sum_equiv (slot a j) _ _ (fun _ => rfl)
      _ = _ := Finset.sum_attach _ _
  rw [hsum]
  exact hValue a j

/-- Moving an original partition through the row permutation
preserves its bundle values, unique membership, and triple sizes. -/
theorem sorted_triple_partitions (v : Fin n → Fin (3*n) → ℚ) (target : Fin n → ℚ)
    (s : List (Fin (3*n) × Fin (3*n))) (hs : ∀ p ∈ s, p.1 ≠ p.2)
    (h : TriplePartitions v target) : TriplePartitions (Ordered.run v s) target := by
  classical
  intro a
  obtain ⟨e,he⟩ := Ordered.run_row_permutation v s hs a
  obtain ⟨B,hB,hUnique,hVal⟩ := h a
  let P (j : Fin n) := (B j).map e.symm.toEmbedding
  have hp (g : Fin (3*n)) (j : Fin n) : g ∈ P j ↔ e g ∈ B j := by
    constructor
    · intro hg
      obtain ⟨x,hx,he⟩ := Finset.mem_map.mp hg
      exact (by simpa using congrArg e he : x = e g) ▸ hx
    · intro hg
      exact Finset.mem_map.mpr ⟨e g,hg,e.symm_apply_apply _⟩
  refine ⟨P,fun j => by rw [Finset.card_map]; exact hB j,fun g => ?_,fun j => ?_⟩
  · simpa only [hp] using hUnique (e g)
  · rw [he,Finset.sum_map]
    simpa [Function.comp_def] using hVal j

/-- The large-instance bound applies directly to unsorted original
additive valuations and their original triple partitions. -/
theorem rounding_from_triples (hn : 0 < n) (hRoom : 18*roundBudget n ≤ n)
    (v : Fin n → Fin (3*n) → ℚ) (target : Fin n → ℚ) (h : TriplePartitions v target) :
    ∃ b : MMS.Ordered.Allocation (Fin n) (Fin (3*n)),
      (∀ a, target a ≤ ∑ g ∈ b a, v a g) ∧
      MMS.Ordered.copies b ≤ 18*roundBudget n ∧
      ∀ g, (MMS.Ordered.recipients b g).card ≤ 2 := by
  classical
  let cols := List.finRange (3*n)
  let s := Ordered.sortingSchedule cols
  have hnd : cols.Nodup := List.nodup_finRange _
  have hDistinct : ∀ p ∈ s, p.1 ≠ p.2 := Ordered.schedule_distinct cols hnd
  have hSort (a : Fin n) : Antitone (Ordered.run v s a) := by
    intro i j hij
    rcases lt_or_eq_of_le hij with he | rfl
    · have hPair := Ordered.schedule_sorted v cols hnd a
      have hi : i.val < cols.length := by simpa [cols] using i.isLt
      have hj : j.val < cols.length := by simpa [cols] using j.isLt
      have h' := List.pairwise_iff_getElem.mp hPair (i := i.val) (j := j.val) hi hj he
      simpa [cols,s] using h'
    · rfl
  obtain ⟨P,hGood⟩ := rank_witness (Ordered.run v s) target (sorted_triple_partitions v target s hDistinct h)
  exact rounded_original_allocation P hn hRoom v s hDistinct target hSort hGood

end MMS.Rounding
