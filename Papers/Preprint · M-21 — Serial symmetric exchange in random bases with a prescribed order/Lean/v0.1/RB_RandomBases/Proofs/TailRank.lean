import RB_RandomBases.Proofs.CopySearch
import RB_RandomBases.Proofs.RowPairLaw

/-! The deficient-tail term in the reserve-copy probability bound. -/
namespace BasisExchange.RB

open Fintype
open scoped BigOperators Classical

variable {I K : Type} [Fintype I] [Field K] [Fintype K]

theorem rowEval_surjective {z : Rows I K} (hz : z ≠ 0) :
    Function.Surjective (rowEval z) := by
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  intro a
  refine ⟨(a / z i) • unitRow i, ?_⟩
  rw [map_smul,smul_eq_mul]
  have he : rowEval z (unitRow i) = z i := by
    simp [rowEval_apply,unitRow,mul_ite]
  rw [he,div_mul_cancel₀ _ hi]

private theorem ker_count_mul {z : Rows I K} (hz : z ≠ 0) :
    card (Rows I K) = card K * card (LinearMap.ker (rowEval z)) := by
  let f : K → Prop := fun _ => True
  have h := card_congr (affineFibers (rowEval z) (rowEval_surjective hz) f)
  have ht (A : Type) [Fintype A] : card {a : A // True} = card A :=
    card_congr ⟨Subtype.val,fun x => ⟨x,trivial⟩,fun _ => Subtype.ext rfl,fun _ => rfl⟩
  change card {a : Rows I K // True} = _ at h
  simpa only [card_prod,ht] using h

private def columnKernelEquiv {L : ℕ} (z : Rows I K) :
    {A : Fin L → Rows I K // ∀ j, rowEval z (A j) = 0} ≃
      (Fin L → LinearMap.ker (rowEval z)) where
  toFun A j := ⟨A.val j,A.property j⟩
  invFun f := ⟨fun j => (f j).val, fun j => (f j).property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := by funext j; exact Subtype.ext rfl

theorem combination_zero_fraction {L : ℕ} {z : Rows I K} (hz : z ≠ 0) :
    (card {A : Fin L → Rows I K // ∀ j, rowEval z (A j) = 0} : ℝ) /
      card (Fin L → Rows I K) = ((card K : ℝ)⁻¹)^L := by
  have hker : (card (LinearMap.ker (rowEval z)) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (card_pos (α := LinearMap.ker (rowEval z))))
  have hq : (card K : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (card_pos (α := K)))
  have hnum := card_congr (columnKernelEquiv (L := L) z)
  rw [card_fun, card_fin] at hnum
  rw [hnum,card_fun,card_fin,ker_count_mul hz]
  simp only [Nat.cast_pow,Nat.cast_mul]
  rw [← div_pow]
  congr 1
  field_simp [hker,hq]

/-- For independent uniform columns, a nontrivial vanishing row
combination occurs with probability at most (q^k-1) q^(-L). -/
theorem deficient_tail_bound (L : ℕ) :
    (card {A : Fin L → Rows I K // ∃ z : {z : Rows I K // z ≠ 0},
        ∀ j, rowEval z.val (A j) = 0} : ℝ) /
      card (Fin L → Rows I K) ≤
        ((card K : ℝ)^card I - 1) * ((card K : ℝ)⁻¹)^L := by
  have hc : card {z : Rows I K // z ≠ 0} = card K ^ card I - 1 := by
    rw [card_subtype_compl (fun z : Rows I K => z = 0), card_fun]
    simp
  have hpos : 1 ≤ card K ^ card I := Nat.one_le_pow _ _ card_pos
  calc
    _ ≤ ∑ z : {z : Rows I K // z ≠ 0},
        (card {A : Fin L → Rows I K // ∀ j, rowEval z.val (A j) = 0} : ℝ) /
          card (Fin L → Rows I K) :=
      finite_union_probability (fun z A => ∀ j, rowEval z.val (A j) = 0)
    _ = _ := by
      simp only [combination_zero_fraction (L := L) (Subtype.property _),Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,hc,Nat.cast_sub hpos,Nat.cast_one,Nat.cast_pow]

end BasisExchange.RB
