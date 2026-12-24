import Saf.ForestCount

open scoped BigOperators
open Polynomial

namespace Saf

variable {V E G Q : Type*} [Fintype V] [Nonempty V] [Fintype E]
  [Group G] [LinearOrder E] [Fintype Q]

def SpanningForest (D : GainDigraph V E G) (J : Finset E) : Prop :=
  ∀ e ∈ J, ¬ (componentSetoid D (↑(J.erase e))).r (D.tail e) (D.head e)

noncomputable def successfulSubsets (success : (V → Q) → Finset E) (J : Finset E) :=
  Finset.univ.filter (fun a => J ⊆ success a)

noncomputable def forestAssignments (D : GainDigraph V E G)
    (success : (V → Q) → Finset E) (J : Finset E) : Finset (V → Q) := by
  classical
  exact Finset.univ.filter (fun a => J ⊆ success a ∧ ¬ (activeEdges D (success a) J).Nonempty)

noncomputable def normalizedNegative (D : GainDigraph V E G)
    (allowed : Finset E → Prop) (success : (V → Q) → Finset E) : ℚ[X] := by
  classical
  exact ∑ J ∈ (Finset.univ : Finset E).powerset.filter allowed,
    monomial (componentsCard D J-1)
      ((-1 : ℚ)^(Fintype.card V-1+J.card+(componentsCard D J-1)) *
        ((successfulSubsets success J).card : ℚ) / (Fintype.card Q : ℚ)^componentsCard D J)

private theorem component_pos (D : GainDigraph V E G) (J : Finset E) :
    0 < componentsCard D J := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact Fintype.card_pos_iff.mpr ⟨Quotient.mk _ v⟩

private theorem sum_successful_sets (success : (V → Q) → Finset E)
    (allowed : Finset E → Prop) (term : Finset E → ℚ) :
    (∑ J ∈ (Finset.univ : Finset E).powerset.filter allowed,
      term J * ((successfulSubsets success J).card : ℚ)) =
      ∑ a : V → Q, ∑ J ∈ (success a).powerset.filter allowed, term J := by
  classical
  calc
    _ = ∑ J ∈ (Finset.univ : Finset E).powerset.filter allowed,
        ∑ a : V → Q, if J ⊆ success a then term J else 0 := by
      refine Finset.sum_congr rfl (fun J _ => ?_)
      rw [← Finset.sum_filter]
      simp [successfulSubsets, mul_comm]
    _ = ∑ a : V → Q, ∑ J ∈ (Finset.univ : Finset E).powerset.filter allowed,
        if J ⊆ success a then term J else 0 := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.sum_filter]
      congr 1
      ext J
      simp [and_comm]

/-- The coefficients of the normalized polynomial at a negative argument
are the weighted broken-circuit survivor counts, with the same formula
for all subsets and for dijoins. -/
theorem normalized_coefficient (D : GainDigraph V E G)
    (allowed : Finset E → Prop) (success : (V → Q) → Finset E)
    (hallowed : ∀ J e, activeEdge D J e → allowed (toggleEdge J e) ↔ allowed J)
    (i : ℕ) :
    (normalizedNegative D allowed success).coeff i =
      (∑ J ∈ (Finset.univ : Finset E).powerset.filter
        (fun J => allowed J ∧ SpanningForest D J ∧ componentsCard D J = i+1),
          ((forestAssignments D success J).card : ℚ)) / (Fintype.card Q : ℚ)^(i+1) := by
  classical
  let d := Fintype.card V-1
  let w (J : Finset E) : ℚ :=
    if componentsCard D J = i+1 then (-1 : ℚ)^(d+i) / (Fintype.card Q : ℚ)^(i+1) else 0
  let term (J : Finset E) := (-1 : ℚ)^J.card * w J
  have hw (J : Finset E) (e : E) (h : activeEdge D J e) :
      w (toggleEdge J e) = w J := by
    simp only [w,componentsCard_congr D (toggle_components D J e h)]
  have hc :
      (normalizedNegative D allowed success).coeff i =
        ∑ J ∈ (Finset.univ : Finset E).powerset.filter allowed,
          term J * ((successfulSubsets success J).card : ℚ) := by
    unfold normalizedNegative
    simp only [finset_sum_coeff,coeff_monomial]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    have hp := component_pos D J
    by_cases hj : componentsCard D J = i+1
    · have hi : componentsCard D J-1 = i := by omega
      simp only [hj,hi,if_pos rfl,term,w]
      rw [← mul_div_assoc, ← pow_add]
      rw [show J.card+(d+i) = Fintype.card V-1+J.card+i by dsimp [d]; omega]
      ring
    · have hi : componentsCard D J-1 ≠ i := by omega
      simp [hi,hj,w,term,eq_comm]
  rw [hc,sum_successful_sets]
  let good (J : Finset E) := allowed J ∧ SpanningForest D J ∧ componentsCard D J = i+1
  have hsign (J : Finset E) (h : componentsCard D J = i+1)
      (hr : J.card + componentsCard D J = Fintype.card V) :
      term J = 1 / (Fintype.card Q : ℚ)^(i+1) := by
    simp only [term,w,h,if_pos rfl]
    rw [← mul_div_assoc, ← pow_add, show J.card+(d+i)=d*2 by dsimp [d]; omega,
      mul_comm d 2,pow_mul]
    norm_num
  have hsurvive (a : V → Q) :
      (∑ J ∈ (success a).powerset.filter allowed, term J) =
        ∑ J ∈ (Finset.univ : Finset E).powerset.filter good,
          if J ⊆ success a ∧ ¬ (activeEdges D (success a) J).Nonempty
          then 1 / (Fintype.card Q : ℚ)^(i+1) else 0 := by
    rw [surviving_subsets D (success a) allowed w hallowed hw, ← Finset.sum_filter]
    let S := (success a).powerset.filter
      (fun J => allowed J ∧ ¬ (activeEdges D (success a) J).Nonempty)
    let T := ((Finset.univ : Finset E).powerset.filter good).filter
      (fun J => J ⊆ success a ∧ ¬ (activeEdges D (success a) J).Nonempty)
    have hST : S.filter (fun J => componentsCard D J = i+1) = T := by
      ext J
      unfold S T good
      simp only [Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and]
      refine ⟨fun ⟨⟨hsub,hal,hn⟩,hi⟩ => ?_, fun ⟨⟨hal,_,hi⟩,hsub,hn⟩ =>
        ⟨⟨hsub,hal,hn⟩,hi⟩⟩
      exact ⟨⟨hal,active_free_forest D (success a) J hsub hn,hi⟩,hsub,hn⟩
    change (∑ J ∈ S, term J) = ∑ J ∈ T, _
    calc
      _ = ∑ J ∈ S, if componentsCard D J = i+1 then term J else 0 := by
        refine Finset.sum_congr rfl (fun J _ => ?_)
        by_cases hj : componentsCard D J = i+1 <;> simp [hj,term,w]
      _ = ∑ J ∈ T, term J := by rw [← Finset.sum_filter,hST]
      _ = _ := by
        refine Finset.sum_congr rfl (fun J hJ => ?_)
        have hs := Finset.mem_filter.mp hJ
        have hg : good J := (Finset.mem_filter.mp hs.1).2
        exact hsign J hg.2.2 (active_free_card D (success a) J hs.2.1 hs.2.2)
  simp_rw [hsurvive]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  rw [← Finset.sum_filter]
  simp [forestAssignments, div_eq_mul_inv]

end Saf
