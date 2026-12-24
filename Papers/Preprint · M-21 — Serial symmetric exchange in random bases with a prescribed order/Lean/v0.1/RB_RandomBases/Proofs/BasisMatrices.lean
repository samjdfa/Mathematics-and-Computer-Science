import RB_RandomBases.Proofs.ConditionalMiss
import RB_RandomBases.Proofs.MatrixExposure

/-! Paired coordinate matrices and their row-basis synthesis maps. -/
namespace BasisExchange.RB

open scoped BigOperators Classical

variable {I K : Type} [Fintype I] [Field K] [Fintype K] [DecidableEq I]

def rowSynthesis (P : Matrix I I K) : Rows I K →ₗ[K] Rows I K :=
  synthRows (fun i j => P i j)

theorem rowSynthesis_apply (P : Matrix I I K) (u : Rows I K) (j : I) :
    rowSynthesis P u j = ∑ i, u i * P i j := by
  rw [rowSynthesis,synthRows_apply,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul]

theorem rowSynthesis_unit (P : Matrix I I K) (i : I) : rowSynthesis P (unitRow i) = P i := by
  funext j
  simp [rowSynthesis_apply,unitRow,ite_mul]

theorem rowSynthesis_pairing (P Q : Matrix I I K) (hPQ : P * Q.transpose = 1)
    (u v : Rows I K) :
    rowEval (rowSynthesis P u) (rowSynthesis Q v) = ∑ i, u i*v i := by
  have hcross (i k : I) :
      (∑ j, P i j * Q k j) = if i = k then 1 else 0 := by
    have hh := congrFun (congrFun hPQ i) k
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hh
  simp only [rowEval_apply,rowSynthesis_apply]
  calc
    (∑ j, (∑ i, u i * P i j) * (∑ k, v k * Q k j)) =
        ∑ j, ∑ i, ∑ k, (u i*v k)*(P i j*Q k j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ i, ∑ k, ∑ j, (u i*v k)*(P i j*Q k j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [← Finset.mul_sum,hcross,mul_ite,mul_one,mul_zero]
      simp

theorem rowSynthesis_pair_injective (P Q : Matrix I I K) (hPQ : P * Q.transpose = 1) :
    Function.Injective (rowSynthesis P) ∧ Function.Injective (rowSynthesis Q) := by
  constructor
  · intro u u' h
    funext i
    have h₁ := rowSynthesis_pairing P Q hPQ u (unitRow i)
    have h₂ := rowSynthesis_pairing P Q hPQ u' (unitRow i)
    rw [h,h₂] at h₁
    simpa [unitRow,mul_ite] using h₁.symm
  · intro v v' h
    funext i
    have h₁ := rowSynthesis_pairing P Q hPQ (unitRow i) v
    have h₂ := rowSynthesis_pairing P Q hPQ (unitRow i) v'
    rw [h,h₂] at h₁
    simpa [unitRow,ite_mul] using h₁.symm

abbrev PairedMatrices (I K : Type) [Fintype I] [DecidableEq I] [Field K] :=
  {p : Matrix I I K × Matrix I I K // p.1*p.2.transpose = 1}

def matrixOfRows (T : Rows I K ≃ₗ[K] Rows I K) : Matrix I I K :=
  fun i j => T (unitRow i) j

theorem rowSynthesis_matrixOfRows (T : Rows I K ≃ₗ[K] Rows I K) :
    rowSynthesis (matrixOfRows T) = T.toLinearMap := by
  ext u j
  have h : (∑ i, u i • unitRow i) = u := by
    funext i
    simp [unitRow,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite,eq_comm]
  have hh := congrArg T h
  rw [map_sum] at hh
  simp only [map_smul] at hh
  rw [rowSynthesis_apply]
  simpa only [matrixOfRows,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hh j

theorem paired_matrixOfRows (T : Rows I K ≃ₗ[K] Rows I K) :
    matrixOfRows T * (matrixOfRows (dualRowChange T)).transpose = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  have h := dualRowChange_eval T (unitRow i) (unitRow j)
  rw [rowFunctional_apply,rowFunctional_unit] at h
  simpa only [Matrix.transpose_apply,matrixOfRows,unitRow,eq_comm,mul_comm] using h

/-- The concrete pair (P,Q) with P Qᵀ=I is equivalent to a single
invertible coordinate matrix, in row-synthesis form. -/
noncomputable def pairedMatricesEquiv : PairedMatrices I K ≃ (Rows I K ≃ₗ[K] Rows I K) := by
  let assemble (T : Rows I K ≃ₗ[K] Rows I K) : PairedMatrices I K :=
    ⟨(matrixOfRows T,matrixOfRows (dualRowChange T)),paired_matrixOfRows T⟩
  let read (p : PairedMatrices I K) : Rows I K ≃ₗ[K] Rows I K :=
    LinearEquiv.ofBijective (rowSynthesis p.val.1)
      ⟨(rowSynthesis_pair_injective _ _ p.property).1,
        Finite.injective_iff_surjective.mp (rowSynthesis_pair_injective _ _ p.property).1⟩
  refine ⟨read,assemble,?_,?_⟩
  · intro p
    let T := read p
    have he : matrixOfRows T = p.val.1 := by
      ext i j
      exact congrFun (rowSynthesis_unit p.val.1 i) j
    have hq : matrixOfRows (dualRowChange T) = p.val.2 := by
      ext i j
      have hh : dualRowChange T (unitRow i) = rowSynthesis p.val.2 (unitRow i) := by
        apply rowFunctionalEquiv.injective
        ext a
        obtain ⟨u,rfl⟩ := T.surjective a
        change rowFunctional (dualRowChange T (unitRow i)) (T u) =
          rowFunctional (rowSynthesis p.val.2 (unitRow i)) (T u)
        rw [dualRowChange_eval]
        have hp := rowSynthesis_pairing p.val.1 p.val.2 p.property u (unitRow i)
        simpa only [rowFunctional_apply,mul_comm] using hp.symm
      exact (congrFun hh j).trans (congrFun (rowSynthesis_unit p.val.2 i) j)
    exact Subtype.ext (Prod.ext he hq)
  · intro T
    ext u j
    exact congrFun (congrArg (fun L : Rows I K →ₗ[K] Rows I K => L u)
      (rowSynthesis_matrixOfRows T)) j

end BasisExchange.RB
