import RB_RandomBases.Proofs.OrdinaryPhaseBound

namespace BasisExchange.RB

open Set
open scoped BigOperators Classical

noncomputable section

variable {K I Z : Type} [Field K] [Fintype K] [Fintype I] [Fintype Z] {n : ℕ}

theorem matrixEligible_iff_releaseBorder (P : Sample n K) (chosen : List (Fin n))
    (ht : chosen.length+1 ≤ n)
    (rows columns : Fin chosen.length ⊕ (I ⊕ Z) ≃ Fin n)
    (hRows : ∀ j, rows (.inl j) = rowPrefixEquiv (by omega : chosen.length ≤ n) (.inl j))
    (hCols : ∀ j, columns (.inl j) = chosen.get j)
    (i : I) (hi : rows (.inr (.inl i)) = stepRow chosen ht)
    (A₁ A₂ : Rows (Fin chosen.length) K ≃ₗ[K] Rows (Fin chosen.length) K)
    (hA₁ : ∀ u, ((exposeMatrix rows columns P).left (u,0,0)).1 = A₁ u)
    (hA₂ : ∀ u, ((exposeMatrix rows columns P).right (u,0,0)).1 = A₂ u)
    (j : I ⊕ Z) :
    matrixEligible P chosen (columns (.inr j)) = true ↔
      Function.Bijective (releaseBorder (exposeMatrix rows columns P) A₁ i j) ∧
      Function.Bijective (releaseBorder (swapFrame (exposeMatrix rows columns P)) A₂ i j) := by
  let F := exposeMatrix rows columns P
  have ha : A₁.toLinearMap = selectedRowMap P.val.1 chosen (by omega) := by
    apply LinearMap.ext
    intro u
    exact (hA₁ u).symm.trans (exposed_selected_maps P chosen _ rows columns hRows hCols u).1
  have hb : A₂.toLinearMap = selectedRowMap P.val.2 chosen (by omega) := by
    apply LinearMap.ext
    intro u
    exact (hA₂ u).symm.trans (exposed_selected_maps P chosen _ rows columns hRows hCols u).2
  have hBridge (M : Matrix (Fin n) (Fin n) K) (G : ExposedFrame (Fin chosen.length) I Z K)
      (A : Rows (Fin chosen.length) K ≃ₗ[K] Rows (Fin chosen.length) K)
      (hm : G.left (0,unitRow i,0) = splitRows columns (M (stepRow chosen ht)))
      (hTop : ∀ u, (splitRows columns).symm (G.left (u,0,0)) = ∑ q, u q • M (rows (.inl q))) :
      selectedBorder M chosen ht (columns (.inr j)) A = releaseBorder G A i j := by
    apply LinearMap.ext
    rintro ⟨v,a⟩
    have htop := congrArg (splitRows columns) (hTop v)
    rw [LinearEquiv.apply_symm_apply, map_sum] at htop
    simp only [map_smul] at htop
    cases j with
    | inl j =>
      have he := congrFun (congrArg (fun x : ExposureRows (Fin chosen.length) I Z K => x.2.1) htop) j
      have hc : (G.left (v,0,0)).2.1 j =
          ∑ q, M (rowPrefixEquiv (by omega : chosen.length ≤ n) (.inl q))
            (columns (.inr (.inl j))) * v q := by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, splitRows,hRows,mul_comm] using he
      simp only [selectedBorder,releaseBorder,enlarge_apply]
      change (A v+a • _,_+a*_) = (A v+a • (G.left (0,unitRow i,0)).1,
        (G.left (v,0,0)).2.1 j + a*(G.left (0,unitRow i,0)).2.1 j)
      rw [hc,hm]
      congr 1
      · congr 1
        funext u
        simp [splitRows,hCols]
      · simp [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,splitRows,smul_eq_mul]
    | inr j =>
      have he := congrFun (congrArg (fun x : ExposureRows (Fin chosen.length) I Z K => x.2.2) htop) j
      have hc : (G.left (v,0,0)).2.2 j =
          ∑ q, M (rowPrefixEquiv (by omega : chosen.length ≤ n) (.inl q))
            (columns (.inr (.inr j))) * v q := by
        simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,splitRows,hRows,mul_comm] using he
      simp only [selectedBorder,releaseBorder,enlarge_apply]
      change (A v+a • _,_+a*_) = (A v+a • (G.left (0,unitRow i,0)).1,
        (G.left (v,0,0)).2.2 j + a*(G.left (0,unitRow i,0)).2.2 j)
      rw [hc,hm]
      congr 1
      · congr 1
        funext u
        simp [splitRows,hCols]
      · simp [LinearMap.sum_apply,LinearMap.smul_apply, LinearMap.proj_apply,splitRows,smul_eq_mul]
  rw [matrixEligible_iff_border P chosen _ ht A₁ A₂ ha hb,
    hBridge P.val.1 F A₁ (by rw [← hi]; exact expose_left_middle rows columns P i)
      (expose_left_top_eval rows columns P),
    hBridge P.val.2 (swapFrame F) A₂ (by rw [← hi]; exact expose_right_middle rows columns P i)
      (expose_right_top_eval rows columns P)]

/-- If the equal remaining bottom blocks have intersecting kernel,
the actual release-phase decision succeeds. -/
theorem releaseTurn_succeeds (P : Sample n K) (chosen : List (Fin n))
    (ht : chosen.length+1 ≤ n)
    (rows columns : Fin chosen.length ⊕ (I ⊕ Z) ≃ Fin n)
    (hRows : ∀ j, rows (.inl j) = rowPrefixEquiv (by omega : chosen.length ≤ n) (.inl j))
    (hCols : ∀ j, columns (.inl j) = chosen.get j)
    (i : I) (hi : rows (.inr (.inl i)) = stepRow chosen ht)
    (A₁ A₂ : Rows (Fin chosen.length) K ≃ₗ[K] Rows (Fin chosen.length) K)
    (hA₁ : ∀ u, ((exposeMatrix rows columns P).left (u,0,0)).1 = A₁ u)
    (hA₂ : ∀ u, ((exposeMatrix rows columns P).right (u,0,0)).1 = A₂ u)
    (hBot : ∀ z : Z,
      ((exposeMatrix rows columns P).left (0,0,unitRow z)).2 =
        ((exposeMatrix rows columns P).right (0,0,unitRow z)).2)
    (hCode : Intersecting (remainingBottom (exposeMatrix rows columns P))) :
    ∃ j : Fin n, matrixReleaseTurn P chosen = some j := by
  obtain ⟨j,h₁,h₂⟩ := release_eligible_minor (exposeMatrix rows columns P) A₁ A₂ hA₁ hA₂ hBot hCode i
  have hj : columns (.inr j) ∉ chosen.toFinset := by
    intro hm
    obtain ⟨a,ha,he⟩ := List.getElem_of_mem (List.mem_toFinset.mp hm)
    have hh := columns.injective ((hCols ⟨a,ha⟩).trans he)
    contradiction
  have hel := (matrixEligible_iff_releaseBorder P chosen ht rows columns hRows hCols
    i hi A₁ A₂ hA₁ hA₂ j).mpr ⟨h₁,h₂⟩
  have hn : ((Finset.univ \ chosen.toFinset).filter (fun j => matrixEligible P chosen j = true)).Nonempty :=
    ⟨columns (.inr j),Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩,hel⟩⟩
  cases hR : matrixReleaseTurn P chosen with
  | none => exact (hn.ne_empty ((firstLabel_none _).mp hR)).elim
  | some j => exact ⟨j,rfl⟩

end
end BasisExchange.RB
