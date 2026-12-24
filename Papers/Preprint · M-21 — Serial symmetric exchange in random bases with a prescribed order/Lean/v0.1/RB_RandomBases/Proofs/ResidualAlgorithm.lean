import RB_RandomBases.Proofs.BorderedCutBridge

namespace BasisExchange.RB

open Set Submodule
open scoped BigOperators Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] {n : ℕ}

def sourceRows (M : Matrix (Fin n) (Fin n) K) {t : ℕ} (ht : t ≤ n) :
    Fin t → Rows (Fin n) K :=
  fun i => M (rowPrefixEquiv ht (.inl i))

private def selectLabels (c : List (Fin n)) : Rows (Fin n) K →ₗ[K] Rows (Fin c.length) K :=
  LinearMap.pi fun i => LinearMap.proj (c.get i)

def selectedRowSpan (M : Matrix (Fin n) (Fin n) K) (c : List (Fin n)) (h : c.length ≤ n) :
    Submodule K (Rows (Fin n) K) := span K (range (sourceRows M h))

theorem synth_select_eq (M : Matrix (Fin n) (Fin n) K) (c : List (Fin n)) (hc : c.length ≤ n) :
    (selectLabels c).comp (synthRows (sourceRows M hc)) = selectedRowMap M c hc := by
  ext u j
  simp [selectLabels,synthRows_apply,selectedRowMap,sourceRows,Finset.sum_apply,Pi.smul_apply]

theorem selectedRowSpan_nondegenerate (M : Matrix (Fin n) (Fin n) K) (c : List (Fin n))
    (hc : c.length ≤ n) (hcut : Function.Injective (selectedRowMap M c hc)) :
    ∀ v ∈ selectedRowSpan M c hc, (∀ j ∈ (↑c.toFinset : Set (Fin n)), v j = 0) → v = 0 := by
  intro v hv hz
  obtain ⟨a,ha⟩ := (mem_span_range_iff_exists_fun K).mp hv
  have hv' : synthRows (sourceRows M hc) a = v := ha
  have hh : selectedRowMap M c hc a = 0 := by
    rw [← synth_select_eq,LinearMap.comp_apply,hv']
    funext i
    exact hz (c.get i) (List.mem_toFinset.mpr (List.get_mem c i))
  have he := hcut (hh.trans (map_zero _).symm)
  rw [he,map_zero] at hv'
  exact hv'.symm

def residualThroughMinor (M : Matrix (Fin n) (Fin n) K) (c : List (Fin n))
    (hc : c.length ≤ n) (A : Rows (Fin c.length) K ≃ₗ[K] Rows (Fin c.length) K)
    (v : Rows (Fin n) K) : Rows (Fin n) K :=
  v-synthRows (sourceRows M hc) (A.symm (selectLabels c v))

theorem residualThroughMinor_spec (M : Matrix (Fin n) (Fin n) K) (c : List (Fin n))
    (hc : c.length ≤ n) (A : Rows (Fin c.length) K ≃ₗ[K] Rows (Fin c.length) K)
    (hA : A.toLinearMap = selectedRowMap M c hc) (v : Rows (Fin n) K) :
    IsResidual (↑c.toFinset : Set (Fin n)) (selectedRowSpan M c hc)
      v (residualThroughMinor M c hc A v) := by
  refine ⟨?_,?_⟩
  · change v-(v-synthRows (sourceRows M hc) (A.symm (selectLabels c v))) ∈ _
    rw [sub_sub_cancel]
    unfold synthRows
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span (mem_range_self i))
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hj)
    have hf : selectLabels c (residualThroughMinor M c hc A v) = 0 := by
      rw [residualThroughMinor,map_sub,← LinearMap.comp_apply,synth_select_eq,← hA,
        LinearEquiv.coe_coe, A.apply_symm_apply,sub_self]
    exact congrFun hf ⟨i,hi⟩

/-- The two pivot entries of the maintained residual rows are
equivalent to the original enlarged-cut tests. -/
theorem cached_pivots_iff (P : Sample n K) (c : List (Fin n))
    (hc : c.length+1 ≤ n) (j : Fin n)
    (A B : Rows (Fin c.length) K ≃ₗ[K] Rows (Fin c.length) K)
    (hA : A.toLinearMap = selectedRowMap P.val.1 c (by omega))
    (hB : B.toLinearMap = selectedRowMap P.val.2 c (by omega))
    (r s : Rows (Fin n) K)
    (hr : IsResidual (↑c.toFinset : Set (Fin n)) (selectedRowSpan P.val.1 c (by omega))
      (P.val.1 (stepRow c hc)) r)
    (hs : IsResidual (↑c.toFinset : Set (Fin n)) (selectedRowSpan P.val.2 c (by omega))
      (P.val.2 (stepRow c hc)) s) :
    matrixEligible P c j = true ↔ r j ≠ 0 ∧ s j ≠ 0 := by
  have he (M : Matrix (Fin n) (Fin n) K)
      (L : Rows (Fin c.length) K ≃ₗ[K] Rows (Fin c.length) K)
      (hL : L.toLinearMap = selectedRowMap M c (by omega))
      (u : Rows (Fin n) K)
      (hu : IsResidual (↑c.toFinset : Set (Fin n)) (selectedRowSpan M c (by omega))
        (M (stepRow c hc)) u) :
      Function.Bijective (selectedBorder M c hc j L) ↔ u j ≠ 0 := by
    have hinj : Function.Injective (selectedRowMap M c (by omega)) := hL ▸ L.injective
    have hR := residual_unique _ _ (selectedRowSpan_nondegenerate M c (by omega) hinj)
      _ _ _ hu (residualThroughMinor_spec M c (by omega) L hL _)
    rw [hR,selectedBorder,enlarge_bijective_iff]
    simp [residualThroughMinor,selectLabels,synthRows_apply,sourceRows,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,LinearMap.sum_apply,LinearMap.proj_apply,LinearMap.smul_apply,mul_comm]
  rw [matrixEligible_iff_border P c j hc A B hA hB,he _ _ hA r hr,he _ _ hB s hs]

theorem selectedRowSpan_append (M : Matrix (Fin n) (Fin n) K) (c : List (Fin n))
    (hc : c.length+1 ≤ n) (j : Fin n) :
    selectedRowSpan M (c ++ [j]) (by simpa using hc) =
      selectedRowSpan M c (by omega) ⊔ span K ({M (stepRow c hc)} : Set (Rows (Fin n) K)) := by
  unfold selectedRowSpan
  rw [← span_union]
  congr 1
  ext u
  constructor
  · rintro ⟨i,rfl⟩
    by_cases hi : i.val < c.length
    · left
      exact ⟨⟨i.val,hi⟩,rfl⟩
    · right
      have he : i.val = c.length := by have := i.isLt; simp at this; omega
      exact congrArg M (Fin.ext he)
  · rintro (⟨i,rfl⟩ | h)
    · exact ⟨⟨i.val,by have := i.isLt; simp; omega⟩,rfl⟩
    · subst u
      exact ⟨⟨c.length,by simp⟩,rfl⟩

/-- An eager arithmetic step for the prescribed row and selected
partner. Rates are computed once per active row, and original
bottom rows are carried separately and never updated. -/
def eagerEliminate (M : Matrix (Fin n) (Fin n) K) (p j : Fin n)
    (liveRows : Finset (Fin n)) : Matrix (Fin n) (Fin n) K :=
  let rates := Array.ofFn (fun i : Fin n => if i ∈ liveRows then M i j/M p j else 0)
  let rows := Array.ofFn (fun i : Fin n => Array.ofFn (fun l : Fin n =>
    if i ∈ liveRows then M i l-rates[i.val]'(by simp [rates,i.isLt])*M p l else M i l))
  fun i l => rows[i.val]'(by simp [rows,i.isLt])[l.val]'(by simp [rows,l.isLt])

theorem eagerEliminate_eq (M : Matrix (Fin n) (Fin n) K) (p j : Fin n)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) :
    eagerEliminate M p j S i = eliminateAt (M p) j (M i) := by
  funext l
  simp [eagerEliminate,eliminateAt,hi,Pi.smul_apply,smul_eq_mul]

theorem eagerEliminate_residual (M cached : Matrix (Fin n) (Fin n) K)
    (c : List (Fin n)) (hc : c.length+1 ≤ n) (j : Fin n) (S : Finset (Fin n))
    (hPivot : cached (stepRow c hc) j ≠ 0)
    (hR : ∀ i ∈ insert (stepRow c hc) S,
      IsResidual (↑c.toFinset : Set (Fin n)) (selectedRowSpan M c (by omega)) (M i) (cached i))
    (i : Fin n) (hi : i ∈ S) :
    IsResidual (↑(c ++ [j]).toFinset : Set (Fin n))
      (selectedRowSpan M (c ++ [j]) (by simpa using hc)) (M i)
      (eagerEliminate cached (stepRow c hc) j S i) := by
  rw [eagerEliminate_eq _ _ _ _ _ hi,selectedRowSpan_append M c hc j]
  have he : (↑(c ++ [j]).toFinset : Set (Fin n)) = insert j (↑c.toFinset : Set (Fin n)) := by
    ext x
    simp [List.toFinset_append,or_comm]
  rw [he]
  exact residual_elimination_update _ _ _ _ _ _ _
    (hR _ (Finset.mem_insert_self _ _)) hPivot (hR i (Finset.mem_insert_of_mem hi))

/-- With both arrays updated, the eagerly evaluated formulas charge
one division and two field operations per live entry. -/
def eagerPivotCost (n : ℕ) (liveRows : Finset (Fin n)) : ℕ := 2 * liveRows.card * (1+2*n)

theorem eagerForwardCost (n : ℕ) (liveRows : Fin n → Finset (Fin n)) :
    (∑ t, eagerPivotCost n (liveRows t)) ≤ 2*n^2+4*n^3 := by
  have he : (∑ t, eagerPivotCost n (liveRows t)) =
      eliminationWork n (fun t => (liveRows t).card) (fun _ => n) := by
    simp [eagerPivotCost,eliminationWork,Nat.mul_assoc]
  rw [he]
  exact eliminationWork_cubic n _ _ (fun t => by simpa using Finset.card_le_univ (liveRows t)) (fun _ => le_rfl)

end
end BasisExchange.RB
