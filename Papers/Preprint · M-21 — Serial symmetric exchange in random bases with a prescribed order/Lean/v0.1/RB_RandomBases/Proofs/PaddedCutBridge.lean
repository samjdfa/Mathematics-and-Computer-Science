import RB_RandomBases.Proofs.LabelPartitions
import RB_RandomBases.Proofs.ConcreteBottomLaw
import RB_RandomBases.Proofs.EliminationStep

namespace BasisExchange.RB

open scoped BigOperators Classical

noncomputable section

variable {K : Type} [Field K] [Fintype K] {n : ℕ}

def rowPrefixEquiv {t : ℕ} (ht : t ≤ n) : Fin t ⊕ Fin (n-t) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem rowPrefix_left {t : ℕ} (ht : t ≤ n) (i : Fin t) :
    (rowPrefixEquiv ht (.inl i)).val = i.val := rfl

theorem rowPrefix_right {t : ℕ} (ht : t ≤ n) (i : Fin (n-t)) :
    (rowPrefixEquiv ht (.inr i)).val = t+i.val := rfl

def selectedRowMap (P : Matrix (Fin n) (Fin n) K) (chosen : List (Fin n))
    (ht : chosen.length ≤ n) : Rows (Fin chosen.length) K →ₗ[K] Rows (Fin chosen.length) K :=
  synthRows fun i j => P (rowPrefixEquiv ht (.inl i)) (chosen.get j)

theorem selectedRowMap_apply (P : Matrix (Fin n) (Fin n) K)
    (chosen : List (Fin n)) (ht : chosen.length ≤ n) (v : Rows (Fin chosen.length) K)
    (j : Fin chosen.length) :
    selectedRowMap P chosen ht v j = ∑ i, v i*P (rowPrefixEquiv ht (.inl i)) (chosen.get j) := by
  simp [selectedRowMap,synthRows_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

def splitAtPrefix {t : ℕ} (ht : t ≤ n) :
    Rows (Fin n) K ≃ₗ[K] Rows (Fin t) K × Rows (Fin (n-t)) K :=
  (LinearEquiv.funCongrLeft K K (rowPrefixEquiv ht)).trans joinRows.symm

/-- The identity padding is an evaluational convenience. In the
prefix/complement split its row map is exactly the selected minor
together with an identity on the remaining positions. -/
theorem paddedCut_split (P : Matrix (Fin n) (Fin n) K) (chosen : List (Fin n))
    (ht : chosen.length ≤ n) (u : Rows (Fin n) K) :
    splitAtPrefix ht (rowSynthesis (paddedCut P chosen) u) =
      (selectedRowMap P chosen ht (splitAtPrefix ht u).1,(splitAtPrefix ht u).2) := by
  let e := rowPrefixEquiv ht
  have hL (i : Fin chosen.length) : prefixColumnAt chosen (e (.inl i)) = some (chosen.get i) := by
    simp [prefixColumnAt,e,rowPrefix_left,List.getElem?_eq_getElem,i.isLt]
  have hR (j : Fin (n-chosen.length)) : prefixColumnAt chosen (e (.inr j)) = none := by
    apply List.getElem?_eq_none
    rw [rowPrefix_right]
    omega
  have hsplit (j : Fin n) :
      (∑ i, u i*paddedCut P chosen i j) = ∑ i : Fin chosen.length ⊕ Fin (n-chosen.length),
        u (e i)*paddedCut P chosen (e i) j :=
    (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  apply Prod.ext
  · funext j
    change rowSynthesis (paddedCut P chosen) u (e (.inl j)) = _
    rw [rowSynthesis_apply,hsplit,Fintype.sum_sum_type,selectedRowMap_apply]
    simp [paddedCut,hL,hR,splitAtPrefix,e,joinRows]
  · funext j
    change rowSynthesis (paddedCut P chosen) u (e (.inr j)) = u (e (.inr j))
    rw [rowSynthesis_apply,hsplit,Fintype.sum_sum_type]
    simp [paddedCut,hL,hR,e.injective.eq_iff,mul_ite]

theorem paddedCut_bijective_iff (P : Matrix (Fin n) (Fin n) K) (chosen : List (Fin n))
    (ht : chosen.length ≤ n) :
    Function.Bijective (rowSynthesis (paddedCut P chosen)) ↔
      Function.Bijective (selectedRowMap P chosen ht) := by
  let e := splitAtPrefix (K := K) ht
  let W := selectedRowMap P chosen ht
  have he (x : Rows (Fin chosen.length) K × Rows (Fin (n-chosen.length)) K) :
      e (rowSynthesis (paddedCut P chosen) (e.symm x)) = (W x.1,x.2) := by
    simpa [e,W] using paddedCut_split P chosen ht (e.symm x)
  constructor
  · intro h
    constructor
    · intro u v hv
      have hh : e (rowSynthesis (paddedCut P chosen) (e.symm (u,0))) =
          e (rowSynthesis (paddedCut P chosen) (e.symm (v,0))) := by rw [he,he,hv]
      exact congrArg Prod.fst (e.symm.injective (h.1 (e.injective hh)))
    · intro w
      obtain ⟨u,hu⟩ := h.2 (e.symm (w,0))
      have hh := congrArg e hu
      rw [e.apply_symm_apply] at hh
      have hh' := he (e u)
      rw [e.symm_apply_apply,hh] at hh'
      exact ⟨(e u).1,(congrArg Prod.fst hh').symm⟩
  · intro h
    constructor
    · intro u v huv
      apply e.injective
      have hu := he (e u)
      have hv := he (e v)
      rw [e.symm_apply_apply,huv] at hu
      rw [e.symm_apply_apply] at hv
      have hh := hu.symm.trans hv
      exact Prod.ext (h.1 (congrArg Prod.fst hh)) (congrArg Prod.snd hh)
    · intro v
      obtain ⟨w,hw⟩ := h.2 (e v).1
      refine ⟨e.symm (w,(e v).2),e.injective ?_⟩
      rw [he,hw]

/-- In the concrete execution the exact Boolean choice is the
invertibility test on both newly selected square minors. -/
theorem matrixEligible_iff_selected (P : PairedMatrices (Fin n) K)
    (chosen : List (Fin n)) (j : Fin n) (ht : chosen.length+1 ≤ n) :
    matrixEligible P chosen j = true ↔
      Function.Bijective (selectedRowMap P.val.1 (chosen ++ [j]) (by simpa using ht)) ∧
      Function.Bijective (selectedRowMap P.val.2 (chosen ++ [j]) (by simpa using ht)) := by
  simp only [matrixEligible,decide_eq_true_eq,paddedCut_bijective_iff _ _ (by simpa using ht)]

end
end BasisExchange.RB
