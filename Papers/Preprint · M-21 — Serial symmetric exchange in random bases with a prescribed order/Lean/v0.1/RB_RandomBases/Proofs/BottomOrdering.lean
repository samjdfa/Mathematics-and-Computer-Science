import RB_RandomBases.Proofs.CutTests

/-! Reverse column selection in the common bottom block. -/
namespace BasisExchange.RB

open scoped BigOperators

variable {K U X J : Type} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup X] [Module K X] [Fintype J]

/-- The remaining coordinate after subtracting the unique combination
of selected columns with the same leading coordinates. -/
def residualCoordinate (L : U ≃ₗ[K] X) (bottom : U →ₗ[K] K) : X × K →ₗ[K] K :=
  LinearMap.snd K X K - (bottom.comp L.symm.toLinearMap).comp (LinearMap.fst K X K)

theorem residualCoordinate_apply (L : U ≃ₗ[K] X) (bottom : U →ₗ[K] K) (p : X × K) :
    residualCoordinate L bottom p = p.2 - bottom (L.symm p.1) := rfl

theorem residualCoordinate_selected (L : U ≃ₗ[K] X) (bottom : U →ₗ[K] K) (u : U) :
    residualCoordinate L bottom (L u, bottom u) = 0 := by
  simp [residualCoordinate_apply]

/-- Once selected columns are a basis on the previously included rows,
an additional spanning row always supplies an eligible unused column.
No square matrix determinant is needed to pick it. -/
theorem exists_next_column
    (L : U ≃ₗ[K] X) (bottom : U →ₗ[K] K) (col : J → X × K)
    (chosen : Set J)
    (hchosen : ∀ j ∈ chosen, ∃ u, col j = (L u,bottom u))
    (hspan : Submodule.span K (Set.range col) = ⊤) :
    ∃ j ∉ chosen, Function.Bijective (enlarge L (col j).1 bottom (col j).2) := by
  let d := residualCoordinate L bottom
  have h : ∃ j, d (col j) ≠ 0 := by
    by_contra! hn
    have hle : Submodule.span K (Set.range col) ≤ LinearMap.ker d := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact hn j
    have hk : (0,1) ∈ LinearMap.ker d := hle (hspan.symm ▸ Submodule.mem_top)
    have hz : d (0,1) = 0 := hk
    apply one_ne_zero (α := K)
    simpa [d,residualCoordinate_apply] using hz
  obtain ⟨j,hj⟩ := h
  have hf : j ∉ chosen := by
    intro hm
    obtain ⟨u,hu⟩ := hchosen j hm
    exact hj (hu.symm ▸ residualCoordinate_selected L bottom u)
  exact ⟨j,hf,(enlarge_bijective_iff L (col j).1 bottom (col j).2).mpr hj⟩

/-- Row-list synthesis, using the same original column labels before
and after elimination. -/
def synthRows (row : J → X) : Rows J K →ₗ[K] X :=
  ∑ i, (LinearMap.proj i).smulRight (row i)

theorem synthRows_apply (row : J → X) (c : Rows J K) :
    synthRows row c = ∑ i, c i • row i := by
  simp [synthRows, LinearMap.sum_apply]

theorem synthRows_injective {row : J → X} (hi : LinearIndependent K row) :
    Function.Injective (synthRows row) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w h
  rw [synthRows_apply] at h
  exact funext ((Fintype.linearIndependent_iff.mp hi) w h)

/-- If every early row is orthogonal to a bottom row, every linear
combination of the early rows also satisfies the bottom-row constraint. -/
theorem synthRows_annihilated {row : J → X} (B : X →ₗ[K] U)
    (ho : ∀ i, B (row i) = 0) (c : Rows J K) :
    B (synthRows row c) = 0 := by
  simp only [synthRows_apply, map_sum, map_smul, ho, smul_zero, Finset.sum_const_zero]

/-- Row synthesis for disjoint blocks of a single independent basis
cannot give equal outputs unless both sets of coefficients vanish. -/
theorem synthRows_separated {J' : Type} [Fintype J'] (row : J ⊕ J' → X)
    (hrow : LinearIndependent K row) (a : Rows J K) (b : Rows J' K)
    (h : synthRows (row ∘ Sum.inl) a = synthRows (row ∘ Sum.inr) b) :
    a = 0 ∧ b = 0 := by
  let c : Rows (J ⊕ J') K := Sum.elim a (fun j => -b j)
  have hz : ∑ j, c j • row j = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [c, Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib]
    rw [synthRows_apply, synthRows_apply] at h
    change (∑ i, a i • row (.inl i)) = ∑ i, b i • row (.inr i) at h
    rw [h,add_neg_cancel]
  have hz' := (Fintype.linearIndependent_iff.mp hrow) c hz
  exact ⟨funext fun i => hz' (.inl i),funext fun i => neg_eq_zero.mp (hz' (.inr i))⟩

end BasisExchange.RB
