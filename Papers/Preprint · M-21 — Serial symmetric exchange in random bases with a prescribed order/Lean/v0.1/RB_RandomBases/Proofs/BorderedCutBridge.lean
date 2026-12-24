import RB_RandomBases.Proofs.PaddedCutBridge

namespace BasisExchange.RB

open scoped BigOperators Classical

noncomputable section

variable {K : Type} [Field K] [Fintype K] {n : ℕ}

private def lastCoordinate (t : ℕ) : Rows (Fin (t+1)) K ≃ₗ[K] Rows (Fin t) K × K where
  toFun u := (fun i => u i.castSucc,u (Fin.last t))
  invFun u := Fin.lastCases u.2 u.1
  left_inv u := by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv u := by apply Prod.ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def stepRow (chosen : List (Fin n)) (ht : chosen.length+1 ≤ n) : Fin n :=
  ⟨chosen.length,by omega⟩

def selectedBorder (P : Matrix (Fin n) (Fin n) K) (chosen : List (Fin n))
    (ht : chosen.length+1 ≤ n) (j : Fin n)
    (A : Rows (Fin chosen.length) K ≃ₗ[K] Rows (Fin chosen.length) K) :
    Rows (Fin chosen.length) K × K →ₗ[K] Rows (Fin chosen.length) K × K :=
  enlarge A (fun i => P (stepRow chosen ht) (chosen.get i))
    (∑ i : Fin chosen.length, P (rowPrefixEquiv (by omega : chosen.length ≤ n) (.inl i)) j •
      LinearMap.proj i)
    (P (stepRow chosen ht) j)

theorem selected_append_is_border (P : Matrix (Fin n) (Fin n) K)
    (chosen : List (Fin n)) (ht : chosen.length+1 ≤ n) (j : Fin n)
    (A : Rows (Fin chosen.length) K ≃ₗ[K] Rows (Fin chosen.length) K)
    (hA : A.toLinearMap = selectedRowMap P chosen (by omega)) :
    Function.Bijective (selectedRowMap P (chosen ++ [j]) (by simpa using ht)) ↔
      Function.Bijective (selectedBorder P chosen ht j A) := by
  let e : Rows (Fin (chosen ++ [j]).length) K ≃ₗ[K] Rows (Fin chosen.length) K × K :=
    (LinearEquiv.funCongrLeft K K (finCongr (by simp))).trans (lastCoordinate chosen.length)
  have he (u : Rows (Fin (chosen ++ [j]).length) K) :
      e (selectedRowMap P (chosen ++ [j]) (by simpa using ht) u) =
        selectedBorder P chosen ht j A (e u) := by
    let t := chosen.length
    have hej (i : Fin t) : (chosen ++ [j]).get (Fin.cast (by simp) i.castSucc) = chosen.get i := by
      simp [List.getElem_append_left,i.isLt]
    have het : (chosen ++ [j]).get (Fin.cast (by simp) (Fin.last t)) = j := by simp [t]
    apply Prod.ext
    · funext i
      simp only [e,lastCoordinate,LinearEquiv.trans_apply,selectedBorder,enlarge_apply,Pi.add_apply,
        Pi.smul_apply,smul_eq_mul]
      rw [show A (fun i : Fin t => u (Fin.cast (by simp) i.castSucc)) =
          selectedRowMap P chosen (by omega) (fun i : Fin t => u (Fin.cast (by simp) i.castSucc)) from
        congrFun (congrArg (fun F : Rows (Fin t) K →ₗ[K] Rows (Fin t) K =>
          (F : Rows (Fin t) K → Rows (Fin t) K)) hA) _]
      rw [selectedRowMap_apply,selectedRowMap_apply]
      rw [show ∑ x : Fin (chosen ++ [j]).length,
          u x * P (rowPrefixEquiv (by simpa using ht) (.inl x))
            ((chosen ++ [j]).get (Fin.cast (by simp) i.castSucc)) =
          ∑ x : Fin (t+1), u (Fin.cast (by simp) x) *
            P (rowPrefixEquiv (by simpa using ht) (.inl (Fin.cast (by simp) x)))
              ((chosen ++ [j]).get (Fin.cast (by simp) i.castSucc)) from
        (Fintype.sum_equiv (finCongr (by simp : t+1 = (chosen ++ [j]).length)) _ _ (fun _ => rfl)).symm]
      simp only [Fin.sum_univ_castSucc,hej]
      congr 1
    · simp only [e,lastCoordinate,LinearEquiv.trans_apply,selectedBorder,enlarge_apply,
        LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
      rw [selectedRowMap_apply]
      rw [show ∑ x : Fin (chosen ++ [j]).length, u x *
          P (rowPrefixEquiv (by simpa using ht) (.inl x)) ((chosen ++ [j]).get (Fin.cast (by simp) (Fin.last t))) =
          ∑ x : Fin (t+1), u (Fin.cast (by simp) x) *
            P (rowPrefixEquiv (by simpa using ht) (.inl (Fin.cast (by simp) x)))
              ((chosen ++ [j]).get (Fin.cast (by simp) (Fin.last t))) from
        (Fintype.sum_equiv (finCongr (by simp : t+1 = (chosen ++ [j]).length)) _ _ (fun _ => rfl)).symm]
      simp only [Fin.sum_univ_castSucc,het,mul_comm]
      rfl
  have hEq : selectedBorder P chosen ht j A =
      e.toLinearMap.comp ((selectedRowMap P (chosen ++ [j]) (by simpa using ht)).comp
        e.symm.toLinearMap) := by
    ext u
    rw [LinearMap.comp_apply,LinearMap.comp_apply,he,e.apply_symm_apply]
  rw [hEq]
  constructor
  · exact fun h => e.bijective.comp (h.comp e.symm.bijective)
  · intro h
    constructor
    · intro u v huv
      apply e.injective
      apply h.1
      simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,e.symm_apply_apply] using congrArg e huv
    · intro x
      obtain ⟨u,hu⟩ := h.2 (e x)
      exact ⟨e.symm u,e.injective hu⟩

theorem matrixEligible_iff_border (P : PairedMatrices (Fin n) K) (chosen : List (Fin n))
    (j : Fin n) (ht : chosen.length+1 ≤ n)
    (A₁ A₂ : Rows (Fin chosen.length) K ≃ₗ[K] Rows (Fin chosen.length) K)
    (ha : A₁.toLinearMap = selectedRowMap P.val.1 chosen (by omega))
    (hb : A₂.toLinearMap = selectedRowMap P.val.2 chosen (by omega)) :
    matrixEligible P chosen j = true ↔
      Function.Bijective (selectedBorder P.val.1 chosen ht j A₁) ∧
      Function.Bijective (selectedBorder P.val.2 chosen ht j A₂) := by
  rw [matrixEligible_iff_selected P chosen j ht,selected_append_is_border _ _ _ _ A₁ ha,
    selected_append_is_border _ _ _ _ A₂ hb]

end
end BasisExchange.RB
