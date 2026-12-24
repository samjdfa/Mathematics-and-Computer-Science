import P1_PrescribedSubsets.Proofs.Construction
import P1_PrescribedSubsets.Proofs.Ordered
/-! Final observation in Section 6. The extra labels extend the failure of
serial exchange. They need not preserve separation. -/
namespace BasisExchange.P1.Blocks
open Set Matroid Cut Serial Represented Obstruction
noncomputable section
set_option maxHeartbeats 1500000

def twins (K : Type) [Field K] (d : ℕ) : ExtraLabel d → (Fin d → K) :=
  Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i 1)

theorem padded (K : Type) [Field K] (p : ℕ) [CharP K p] (hp : 0 < p) (k : ℕ) (hk : 2*p ≤ k) :
    let n := p - 1
    let d := k - 2*p
    let E := Realize.Label (U K n) ⊕ ExtraLabel d
    ∃ (M : Matroid E) (w : E → (I n → K) × (Fin d → K)) (C D Z : Set E),
      M = vectorMatroid (K := K) w ∧ M.E.Finite ∧ M.eRank = (↑(k+4) : ℕ∞) ∧
      M.IsBase C ∧ M.IsBase D ∧ Disjoint C D ∧ Z ⊆ C \ D ∧ Z.ncard = k ∧
      ¬ OrderedExchange M C D Z := by
  let d := k - 2*p
  obtain ⟨M,v,A,B,X,hm,_,hr,ha,hb,hd,hx,hc,_,hn⟩ := construction K p hp
  let N := vectorMatroid (K := K) (twins K d)
  have hl : N.IsBase (leftLabels d) :=
    vector_base_of_card (left_indep (Pi.linearIndependent_single_one (Fin d) K))
      (by simp [Module.finrank_fintype_fun_eq_card])
  have ht : N.IsBase (rightLabels d) :=
    vector_base_of_card (right_indep (Pi.linearIndependent_single_one (Fin d) K))
      (by simp [Module.finrank_fintype_fun_eq_card])
  have hC : (M.sum N).IsBase (joinSets A (leftLabels d)) := by
    simpa only [sum_isBase_iff,join_left,join_right] using And.intro ha hl
  have hD : (M.sum N).IsBase (joinSets B (rightLabels d)) := by
    simpa only [sum_isBase_iff,join_left,join_right] using And.intro hb ht
  refine ⟨M.sum N,sumColumn v (twins K d),_,_,joinSets X (leftLabels d),?_,toFinite _,?_,hC,hD,?_,?_,?_,?_⟩
  · rw [hm]; exact vector_sum v (twins K d)
  · rw [← hC.encard_eq_eRank,← (toFinite _).cast_ncard_eq,join_card (toFinite _) (toFinite _),left_card]
    rw [← ha.encard_eq_eRank,← (toFinite _).cast_ncard_eq] at hr
    have he : A.ncard = 2*p+4 := by exact_mod_cast hr
    rw [show A.ncard + d = k + 4 by unfold d; omega]
  · rw [disjoint_left]
    rintro (a|b) <;> simp [joinSets]
    · exact fun h => disjoint_left.mp hd h
    · exact fun h => disjoint_left.mp (labels_disjoint d) h
  · rintro (a|b) <;> simp [joinSets]
    · exact fun h => hx h
    · exact fun h => ⟨h,disjoint_left.mp (labels_disjoint d) h⟩
  · rw [join_card (toFinite _) (toFinite _),hc,left_card]; unfold d; omega
  · intro h
    have hh := sum_serial_project hC hD ((serial_iff_ordered hC hD).mpr h)
    apply hn
    apply (serial_iff_ordered ha hb).mp
    simpa only [join_left] using hh
end
end BasisExchange.P1.Blocks
