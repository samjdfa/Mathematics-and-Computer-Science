import RB_RandomBases.Proofs.BorderedCutBridge

namespace BasisExchange.RB

open scoped BigOperators Classical

noncomputable section

variable {K I Z : Type} [Field K] [Fintype K] [Fintype I] [Fintype Z] {n : ℕ}

/-- Leading minor agreement follows from the actual revealed prefix
and the chosen original labels in their exchange order. -/
theorem exposed_selected_maps (P : PairedMatrices (Fin n) K) (chosen : List (Fin n))
    (ht : chosen.length ≤ n)
    (rows columns : Fin chosen.length ⊕ (I ⊕ Z) ≃ Fin n)
    (hRows : ∀ j, rows (.inl j) = rowPrefixEquiv ht (.inl j))
    (hCols : ∀ j, columns (.inl j) = chosen.get j)
    (u : Rows (Fin chosen.length) K) :
    ((exposeMatrix rows columns P).left (u,0,0)).1 = selectedRowMap P.val.1 chosen ht u ∧
    ((exposeMatrix rows columns P).right (u,0,0)).1 = selectedRowMap P.val.2 chosen ht u := by
  have hl := congrArg (splitRows columns) (expose_left_top_eval rows columns P u)
  have hr := congrArg (splitRows columns) (expose_right_top_eval rows columns P u)
  rw [LinearEquiv.apply_symm_apply,map_sum] at hl hr
  simp only [map_smul] at hl hr
  constructor
  · funext j
    have h := congrFun (congrArg Prod.fst hl) j
    rw [selectedRowMap_apply]
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,splitRows,hRows,hCols] using h
  · funext j
    have h := congrFun (congrArg Prod.fst hr) j
    rw [selectedRowMap_apply]
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,splitRows,hRows,hCols] using h

theorem matrixEligible_iff_exposure (P : PairedMatrices (Fin n) K) (chosen : List (Fin n))
    (ht : chosen.length+1 ≤ n)
    (rows columns : Fin chosen.length ⊕ (I ⊕ Z) ≃ Fin n)
    (hRows : ∀ j, rows (.inl j) = rowPrefixEquiv (by omega : chosen.length ≤ n) (.inl j))
    (hCols : ∀ j, columns (.inl j) = chosen.get j)
    (i : I) (hi : rows (.inr (.inl i)) = (⟨chosen.length,by omega⟩ : Fin n))
    (A₁ A₂ : Rows (Fin chosen.length) K ≃ₗ[K] Rows (Fin chosen.length) K)
    (hA₁ : ∀ u, ((exposeMatrix rows columns P).left (u,0,0)).1 = A₁ u)
    (hA₂ : ∀ u, ((exposeMatrix rows columns P).right (u,0,0)).1 = A₂ u) (j : I) :
    matrixEligible P chosen (columns (.inr (.inl j))) = true ↔
      Function.Bijective (borderedExposure (exposeMatrix rows columns P) A₁ i j) ∧
      Function.Bijective (borderedExposure (swapFrame (exposeMatrix rows columns P)) A₂ i j) := by
  let F := exposeMatrix rows columns P
  have ha : A₁.toLinearMap = selectedRowMap P.val.1 chosen (by omega) := by
    apply LinearMap.ext
    intro u
    exact (hA₁ u).symm.trans (exposed_selected_maps P chosen _ rows columns hRows hCols u).1
  have hb : A₂.toLinearMap = selectedRowMap P.val.2 chosen (by omega) := by
    apply LinearMap.ext
    intro u
    exact (hA₂ u).symm.trans (exposed_selected_maps P chosen _ rows columns hRows hCols u).2
  rw [matrixEligible_iff_border P chosen _ ht A₁ A₂ ha hb]
  have hleft :
      selectedBorder P.val.1 chosen ht (columns (.inr (.inl j))) A₁ = borderedExposure F A₁ i j := by
    apply LinearMap.ext
    rintro ⟨v,a⟩
    simp only [selectedBorder,borderedExposure,enlarge_apply]
    have hm := expose_left_middle rows columns P i
    have htop := expose_left_top_eval rows columns P v
    have hc : (F.left (v,0,0)).2.1 j =
        ∑ q, P.val.1 (rowPrefixEquiv (by omega : chosen.length ≤ n) (.inl q))
          (columns (.inr (.inl j))) * v q := by
      have ht' := congrArg (splitRows columns) htop
      rw [LinearEquiv.apply_symm_apply,map_sum] at ht'
      simp only [map_smul] at ht'
      have hp := congrFun (congrArg (fun x : ExposureRows (Fin chosen.length) I Z K => x.2.1) ht') j
      simpa [F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,splitRows,hRows,mul_comm] using hp
    rw [show F.left (0,unitRow i,0) = _ from hm]
    change (A₁ v + a • _,_ + a * _) = (A₁ v+a • _,(F.left (v,0,0)).2.1 j+a*_)
    rw [hc]
    congr 1
    · congr 1
      funext q
      simp [splitRows,hCols,hi,stepRow]
    · simp [LinearMap.sum_apply, LinearMap.proj_apply,LinearMap.smul_apply,
        smul_eq_mul,splitRows,hi,stepRow]
  have hright :
      selectedBorder P.val.2 chosen ht (columns (.inr (.inl j))) A₂ =
        borderedExposure (swapFrame F) A₂ i j := by
    apply LinearMap.ext
    rintro ⟨v,a⟩
    simp only [selectedBorder,borderedExposure,enlarge_apply]
    have hm := expose_right_middle rows columns P i
    have htop := expose_right_top_eval rows columns P v
    have hc : (F.right (v,0,0)).2.1 j =
        ∑ q, P.val.2 (rowPrefixEquiv (by omega : chosen.length ≤ n) (.inl q))
          (columns (.inr (.inl j))) * v q := by
      have ht' := congrArg (splitRows columns) htop
      rw [LinearEquiv.apply_symm_apply,map_sum] at ht'
      simp only [map_smul] at ht'
      have hp := congrFun (congrArg (fun x : ExposureRows (Fin chosen.length) I Z K => x.2.1) ht') j
      simpa [F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,splitRows,hRows,mul_comm] using hp
    change (A₂ v+a • _,_+a * _) =
      (A₂ v+a • (F.right (0,unitRow i,0)).1,
        (F.right (v,0,0)).2.1 j+a*(F.right (0,unitRow i,0)).2.1 j)
    rw [show F.right (0,unitRow i,0) = _ from hm,hc]
    congr 1
    · congr 1
      funext q
      simp [splitRows,hCols,hi,stepRow]
    · simp [LinearMap.sum_apply,LinearMap.proj_apply,LinearMap.smul_apply,
        smul_eq_mul,splitRows,hi,stepRow]
  rw [hleft,hright]

/-- Conditional miss for the exact Boolean minor test in the concrete
ordinary turn, after a fixed collection of original rows was read. -/
theorem concrete_history_turn_ceiling [Nonempty I] (P₀ : PairedMatrices (Fin n) K)
    (chosen : List (Fin n)) (ht : chosen.length+1 ≤ n)
    (rows columns : Fin chosen.length ⊕ (I ⊕ Z) ≃ Fin n)
    (hRows : ∀ j, rows (.inl j) = rowPrefixEquiv (by omega : chosen.length ≤ n) (.inl j))
    (hCols : ∀ j, columns (.inl j) = chosen.get j)
    (i : I) (hi : rows (.inr (.inl i)) = (⟨chosen.length,by omega⟩ : Fin n))
    (A₁ A₂ : Rows (Fin chosen.length) K ≃ₗ[K] Rows (Fin chosen.length) K)
    (B₁ B₂ : Rows Z K ≃ₗ[K] Rows Z K)
    (ha : ∀ u, ((exposeMatrix rows columns P₀).left (u,0,0)).1 = A₁ u)
    (hb : ∀ u, ((exposeMatrix rows columns P₀).right (u,0,0)).1 = A₂ u)
    (hc : ∀ u, ((exposeMatrix rows columns P₀).left (0,0,u)).2.2 = B₁ u)
    (hd : ∀ u, ((exposeMatrix rows columns P₀).right (0,0,u)).2.2 = B₂ u)
    (S : Finset I) :
    let H := {P : PairedMatrices (Fin n) K //
      SameHistory (exposeMatrix rows columns P₀) (exposeMatrix rows columns P)}
    (Nat.card {P : H // ∀ j ∈ S,
      matrixEligible P.val chosen (columns (.inr (.inl j))) = false} : ℝ) / Nat.card H ≤
        missCeiling (Fintype.card K) (Fintype.card I) S.card := by
  dsimp only
  have h := ceiling_bordered_at_matrix_history rows columns P₀ A₁ A₂ B₁ B₂ ha hb hc hd i S
  have he (P : {P : PairedMatrices (Fin n) K //
      SameHistory (exposeMatrix rows columns P₀) (exposeMatrix rows columns P)}) (j : I) :
      matrixEligible P.val chosen (columns (.inr (.inl j))) = false ↔
      ¬ (Function.Bijective (borderedExposure (exposeMatrix rows columns P.val) A₁ i j) ∧
        Function.Bijective (borderedExposure (swapFrame (exposeMatrix rows columns P.val)) A₂ i j)) := by
    rw [Bool.eq_false_iff]
    exact not_congr (matrixEligible_iff_exposure P.val chosen ht rows columns hRows hCols i hi
      A₁ A₂ (fun u => (congrArg Prod.fst (P.property.1 u)).trans (ha u))
      (fun u => (congrArg Prod.fst (P.property.2.2.1 u)).trans (hb u)) j)
  simpa only [he] using h

theorem concrete_history_turn_miss [Nonempty I] (P₀ : PairedMatrices (Fin n) K)
    (chosen : List (Fin n)) (ht : chosen.length+1 ≤ n)
    (rows columns : Fin chosen.length ⊕ (I ⊕ Z) ≃ Fin n)
    (hRows : ∀ j, rows (.inl j) = rowPrefixEquiv (by omega : chosen.length ≤ n) (.inl j))
    (hCols : ∀ j, columns (.inl j) = chosen.get j)
    (i : I) (hi : rows (.inr (.inl i)) = (⟨chosen.length,by omega⟩ : Fin n))
    (A₁ A₂ : Rows (Fin chosen.length) K ≃ₗ[K] Rows (Fin chosen.length) K)
    (B₁ B₂ : Rows Z K ≃ₗ[K] Rows Z K)
    (ha : ∀ u, ((exposeMatrix rows columns P₀).left (u,0,0)).1 = A₁ u)
    (hb : ∀ u, ((exposeMatrix rows columns P₀).right (u,0,0)).1 = A₂ u)
    (hc : ∀ u, ((exposeMatrix rows columns P₀).left (0,0,u)).2.2 = B₁ u)
    (hd : ∀ u, ((exposeMatrix rows columns P₀).right (0,0,u)).2.2 = B₂ u)
    (S : Finset I) :
    let H := {P : PairedMatrices (Fin n) K //
      SameHistory (exposeMatrix rows columns P₀) (exposeMatrix rows columns P)}
    (Nat.card {P : H // ∀ j ∈ S,
      matrixEligible P.val chosen (columns (.inr (.inl j))) = false} : ℝ) / Nat.card H ≤
        rho (Fintype.card K)^S.card := by
  exact (concrete_history_turn_ceiling P₀ chosen ht rows columns hRows hCols i hi A₁ A₂ B₁ B₂ ha hb hc hd S).trans
    (missCeiling_le_power _ _ _)

end
end BasisExchange.RB
