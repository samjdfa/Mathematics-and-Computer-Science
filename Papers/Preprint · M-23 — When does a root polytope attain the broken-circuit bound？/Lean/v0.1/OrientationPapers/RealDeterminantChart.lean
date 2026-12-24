import OrientationPapers.RealConeIndicator

namespace Papers.RealRadon

open scoped BigOperators

variable {E : Type} [DecidableEq E]

def deleteIndex : (L : List E) → Fin L.length → List E
  | [],i => Fin.elim0 i
  | a::s,i => Fin.cases s (fun j => a::deleteIndex s j) i

private theorem realContract_index (r : E → ℝ) (L : List E) (f : List E → ℝ) :
    realContract r L f=
      ∑ j : Fin L.length, (-1 : ℝ)^j.val*r (L.get j)*f (deleteIndex L j) := by
  induction L generalizing f with
  | nil => simp [realContract]
  | cons a L ih =>
    rw [realContract,ih,Fin.sum_univ_succ]
    simp only [deleteIndex,Fin.cases_zero,Fin.cases_succ,List.get_cons_zero,List.get_cons_succ,
      Fin.val_zero,Fin.val_succ,pow_zero,one_mul,pow_succ,neg_one_mul,mul_neg,neg_mul,
      Finset.sum_neg_distrib,sub_eq_add_neg]

private theorem ofFn_deleteIndex {d : ℕ} (col : Fin (d+1) → E) (j : Fin (d+1)) :
    deleteIndex (List.ofFn col) ⟨j.val,by simp [j.isLt]⟩=List.ofFn (col ∘ j.succAbove) := by
  induction d with
  | zero =>
    have eq : j=0 := Fin.eq_zero j
    subst j
    simp [List.ofFn_succ,deleteIndex]
  | succ d ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [List.ofFn_succ,deleteIndex,Fin.succAbove_zero,Function.comp_def]
    · rw [List.ofFn_succ,deleteIndex,Fin.cases_succ,ih (col ∘ Fin.succ) i,List.ofFn_succ]
      simp [Function.comp_def,Fin.succAbove_succ_zero,Fin.succAbove_succ_succ]

/-- The recursive real signed minors are exactly the usual
finite-matrix determinants in a coordinate chart. -/
theorem realListDet_matrix {d : ℕ} (rows : Fin d → E → ℝ) (cols : Fin d → E) :
    realListDet (List.ofFn rows) (List.ofFn cols)=
      (fun i j => rows i (cols j) : Matrix (Fin d) (Fin d) ℝ).det := by
  induction d with
  | zero => simp [realListDet]
  | succ d ih =>
    rw [List.ofFn_succ rows,realListDet,realContract_index,Matrix.det_succ_row_zero]
      apply Finset.sum_congr rfl
    intro j _
    rw [List.get_ofFn,ofFn_deleteIndex,ih]
    rfl

variable {n d : ℕ}

theorem realListDet_basisMatrix (C : Fin n → Fin d → ℝ) (B : List (Fin n)) (l : B.length=d) :
    realListDet (coordinateRows C) B=(basisMatrix C B l).det := by
  let cols : Fin d → Fin n := fun j => B.get ⟨j.val,by rw [l]; exact j.isLt⟩
  have listed : List.ofFn cols=B := by
    apply List.ext_getElem
    · simpa using l.symm
    · intro i h₁ h₂
      simp [cols]
  have rows : List.ofFn (fun i e => C e i)=coordinateRows C := by
    apply List.ext_getElem
    · simp [coordinateRows]
    · intro i h₁ h₂
      simp [coordinateRows]
  rw [← rows,← listed,realListDet_matrix]
  rfl

noncomputable def basisEval (A : Matrix (Fin d) (Fin d) ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun := A.mulVec
  map_add' := by
    intro v w
    funext i
    simp [Matrix.mulVec,dotProduct,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro a v
    funext i
    simp [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

theorem basisEval_embedding (C : Fin n → Fin d → ℝ) (B : List (Fin n))
    (l : B.length=d) (nd : B.Nodup) (ind : FaceIndependent C B.toFinset) :
    Function.Injective (basisEval (basisMatrix C B l)) := by
  classical
  let col (j : Fin d) := B.get ⟨j.val,by rw [l]; exact j.isLt⟩
  have inject : Function.Injective col := fun i j h => Fin.ext
    (congrArg Fin.val ((List.get_inj_iff nd).mp h))
  have zero (v : Fin d → ℝ) (h : basisEval (basisMatrix C B l) v=0) : v=0 := by
    let w (e : Fin n) := if he : ∃ i, col i=e then v he.choose else 0
    have values (j : Fin d) : w (col j)=v j := by
      have e : ∃ i, col i=col j := ⟨j,rfl⟩
      rw [w,dif_pos e,inject e.choose_spec]
    have support : weightSupport w⊆B.toFinset := by
      intro j h
      by_contra no
      have none : ¬∃ i, col i=j := fun ⟨i,eq⟩ =>
        no (eq ▸ List.mem_toFinset.mpr (List.get_mem _ _))
      exact (mem_weightSupport w j).mp h (by simp [w,none])
    have sumEq : combination C w=basisEval (basisMatrix C B l) v := by
      funext k
      change (∑ e, w e • C e) k=(∑ j, C (col j) k*v j)
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [← Finset.sum_subset (Finset.subset_univ B.toFinset) ?_]
      · symm
        apply Finset.sum_bij (fun i _ => col i)
        · intro i _
          exact List.mem_toFinset.mpr (List.get_mem _ _)
        · intro a _ b _ eq
          exact inject eq
        · intro e he
          obtain ⟨j,hit⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp he)
          exact ⟨⟨j.val,by rw [← l]; exact j.isLt⟩,Finset.mem_univ _,hit⟩
        · intro i _
          rw [values]
          ring
      · intro e _ no
        have w0 : w e=0 := by by_contra ne; exact no (support ((mem_weightSupport _ _).mpr ne))
        simp [w0]
    rw [h] at sumEq
    have all := ind w support sumEq
    funext j
    rw [← values,all]
    rfl
  intro v w eq
  apply sub_eq_zero.mp
  apply zero
  rw [map_sub,eq,sub_self]

/-- A real d-face has a nonzero oriented determinant in the
ambient chart. A linear inverse supplies the matrix identity
used in the determinant calculation. -/
theorem real_face_nonzero_det (C : Fin n → Fin d → ℝ) (B : List (Fin n))
    (l : B.length=d) (nd : B.Nodup) (ind : FaceIndependent C B.toFinset) :
    realListDet (coordinateRows C) B≠0 := by
  classical
  let A := basisMatrix C B l
  let M := basisEval A
  have inject : Function.Injective M := basisEval_embedding C B l nd ind
  have onto : Function.Surjective M := (LinearMap.injective_iff_surjective M).mp inject
  choose pre pe using onto
  let N : Matrix (Fin d) (Fin d) ℝ := fun i j => pre (fun k => if k=j then 1 else 0) i
  have identity : A*N=1 := by
    ext i j
    have e := congrFun (pe (fun k => if k=j then 1 else 0)) i
    change (A.mulVec (fun k => N k j)) i=(if i=j then 1 else 0) at e
    simpa [Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.one_apply] using e
  have determinant := congrArg Matrix.det identity
  rw [Matrix.det_mul,Matrix.det_one] at determinant
  rw [realListDet_basisMatrix C B l]
  change A.det≠0
  intro z
  rw [z,zero_mul] at determinant
  norm_num at determinant

end Papers.RealRadon
