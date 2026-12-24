import MMS.Ordinal
import MMS.FeigeGrinbergAllocation

open scoped BigOperators

namespace MMS.Paper

/-- The sum of marginal shortfall probabilities is the expected
number of recipients who fall short, with no independence premise. -/
theorem lottery_shortfall_average {O A : Type*} [Fintype O] [Fintype A] [Nonempty A]
    (w : O → ℚ) (hw : ∀ o, 0 ≤ w o) (hOne : ∑ o, w o = 1)
    (fails : O → A → Prop) [DecidableRel fails] (d : ℚ)
    (hCount : ∀ o, d ≤ (((Finset.univ : Finset A).filter (fails o)).card : ℚ)) :
    ∃ a : A, d/(Fintype.card A:ℚ) ≤
      ∑ o ∈ Finset.univ.filter (fun o => fails o a), w o := by
  classical
  let p (a : A) := ∑ o ∈ Finset.univ.filter (fun o => fails o a), w o
  have hE : (∑ a, p a) = ∑ o, w o * (((Finset.univ : Finset A).filter (fails o)).card : ℚ) := by
    unfold p
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    rw [Finset.card_eq_sum_ones]
    push_cast
    rw [Finset.sum_filter,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => by split <;> simp_all)
  have hLo : d ≤ ∑ a, p a := by
    rw [hE,← show (∑ o, w o*d) = d by rw [← Finset.sum_mul,hOne,one_mul]]
    exact Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left (hCount o) (hw o))
  by_contra! h
  have hA : (0:ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hHi := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset A).Nonempty)
    (fun a _ => h a)
  have hR : (∑ _a : A, d/(Fintype.card A:ℚ)) = d := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp
  rw [hR] at hHi
  exact (not_lt_of_ge hLo) hHi

/-- Every finite lottery over disjoint allocations of the constructed
profile has a recipient with the paper's exact marginal lower bound. -/
theorem profile_lottery_shortfall {O : Type*} [Fintype O]
    (ε : ℝ) (hε : 0 < ε) (n : ℕ) (hn : 0 < n) (hlog : 6 ≤ logStar n) :
    ∃ v w : Utility, Profile n ε v ∧ Profile n ε w ∧
      ∀ (P Q : O → Allocation)
        (hP : ∀ o, (P o).length = n/2) (hQ : ∀ o, (Q o).length = n-n/2),
        (∀ o, validAllocation (3*n) (P o ++ Q o) = true ∧ (flatten (P o ++ Q o)).Nodup) →
      ∀ weight : O → ℚ, (∀ o, 0 ≤ weight o) → (∑ o, weight o = 1) →
      let A := Fin (n/2) ⊕ Fin (n-n/2)
      let below (o : O) (a : A) := match a with
        | .inl i => total v ((P o).get (Fin.cast (hP o).symm i)) < 1
        | .inr i => total w ((Q o).get (Fin.cast (hQ o).symm i)) < 1
      ∃ a : A, ((logStar n-3 : ℕ):ℚ)/(1332*(n:ℚ)) ≤
        ∑ o ∈ Finset.univ.filter (fun o => below o a), weight o := by
  classical
  obtain ⟨v,w,hv,hw,hCost⟩ := theorem_one ε hε n hlog
  refine ⟨v,w,hv,hw,?_⟩
  intro P Q hP hQ hDis weight hWeight hSum
  let A := Fin (n/2) ⊕ Fin (n-n/2)
  let below (o : O) (a : A) := match a with
    | .inl i => total v ((P o).get (Fin.cast (hP o).symm i)) < 1
    | .inr i => total w ((Q o).get (Fin.cast (hQ o).symm i)) < 1
  have hA : Fintype.card A = n := by simp [A]; omega
  letI : Nonempty A := Fintype.card_pos_iff.mp (hA.symm ▸ hn)
  have hCount (o : O) : ((logStar n-3 : ℕ):ℚ)/1332 ≤
      (((Finset.univ : Finset A).filter (below o)).card:ℚ) := by
    have h := shortfall_of_disjoint hn hv hw hCost (P o) (Q o) (hP o) (hQ o) (hDis o).1 (hDis o).2
    have hc : ((Finset.univ : Finset A).filter (below o)).card =
        ((P o).filter (fun b => decide (total v b < 1))).length +
          ((Q o).filter (fun b => decide (total w b < 1))).length := by
      have he : {a : A // below o a} ≃
          {i : Fin (P o).length // total v ((P o).get i) < 1} ⊕
          {i : Fin (Q o).length // total w ((Q o).get i) < 1} :=
        { toFun := fun a => match a with
            | ⟨.inl i,h⟩ => .inl ⟨Fin.cast (hP o).symm i,h⟩
            | ⟨.inr i,h⟩ => .inr ⟨Fin.cast (hQ o).symm i,h⟩
          invFun := Sum.elim (fun i => ⟨.inl (Fin.cast (hP o) i.val),by simpa [below] using i.property⟩)
            (fun i => ⟨.inr (Fin.cast (hQ o) i.val),by simpa [below] using i.property⟩)
          left_inv := by rintro ⟨(i|i),h⟩ <;> apply Subtype.ext <;> simp
          right_inv := by rintro (i|i) <;> simp }
      rw [← Fintype.card_subtype, Fintype.card_congr he,Fintype.card_sum,
        Fintype.card_subtype,Fintype.card_subtype,FG.filtered_positions,FG.filtered_positions]
    rw [hc]
    apply (div_le_iff₀ (by norm_num : (0:ℚ)<1332)).mpr
    exact_mod_cast (show logStar n-3 ≤
      (((P o).filter (fun b => decide (total v b < 1))).length +
        ((Q o).filter (fun b => decide (total w b < 1))).length)*1332 by omega)
  obtain ⟨a,ha⟩ := lottery_shortfall_average weight hWeight hSum below _ hCount
  rw [hA,div_div] at ha
  exact ⟨a,ha⟩

end MMS.Paper
