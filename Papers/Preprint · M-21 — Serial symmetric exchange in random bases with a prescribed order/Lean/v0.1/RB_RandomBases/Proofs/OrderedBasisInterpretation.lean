import RB_RandomBases.Proofs.CostedSerial

namespace BasisExchange.RB

open scoped BigOperators Classical
noncomputable section

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] {n : ℕ}

abbrev OrderedBasis (K V : Type) [Field K] [AddCommGroup V] [Module K V] (n : ℕ) :=
  Rows (Fin n) K ≃ₗ[K] V

def OrderedBasis.vector (B : OrderedBasis K V n) (i : Fin n) : V := B (unitRow i)

private theorem transposeEval (A : Rows (Fin n) K ≃ₗ[K] Rows (Fin n) K)
    (u v : Rows (Fin n) K) :
    rowFunctional (dualRowChange A.symm v) u = rowFunctional v (A u) := by
  have h := dualRowChange_eval A.symm (A u) v
  simpa only [A.symm_apply_apply] using h

private theorem transpose_involutive (A : Rows (Fin n) K ≃ₗ[K] Rows (Fin n) K) :
    dualRowChange (dualRowChange A.symm).symm = A := by
  apply LinearEquiv.ext
  intro u
  apply rowFunctionalEquiv.injective
  ext v
  have h := transposeEval (dualRowChange A.symm) v u
  rw [transposeEval] at h
  simpa only [rowFunctional_apply,mul_comm] using h

private def rowTransposeEquiv :
    (Rows (Fin n) K ≃ₗ[K] Rows (Fin n) K) ≃ (Rows (Fin n) K ≃ₗ[K] Rows (Fin n) K) :=
  Equiv.ofInvolutive (fun A => dualRowChange A.symm) transpose_involutive

/-- A uniform ordered basis has a uniform paired coordinate matrix
relative to the fixed prescribed basis. The row-synthesis model
uses the transpose, so P's columns are the coordinates of Y. -/
def orderedBasisPairs (X : OrderedBasis K V n) :
    OrderedBasis K V n ≃ Sample n K :=
  ({ toFun := fun Y => Y.trans X.symm
     invFun := fun A => A.trans X
     left_inv := by intro Y; ext x; simp
     right_inv := by intro A; ext x; simp } :
       OrderedBasis K V n ≃ (Rows (Fin n) K ≃ₗ[K] Rows (Fin n) K)).trans
    (rowTransposeEquiv.trans pairedMatricesEquiv.symm)

theorem paired_basis_left (X Y : OrderedBasis K V n) (i j : Fin n) :
    (orderedBasisPairs X Y).val.1 i j = X.symm (Y.vector j) i := by
  let A := Y.trans X.symm
  change dualRowChange A.symm (unitRow i) j = A (unitRow j) i
  have h := transposeEval A (unitRow j) (unitRow i)
  rw [rowFunctional_unit] at h
  simpa [rowFunctional_apply,unitRow,ite_mul] using h

theorem paired_basis_right (X Y : OrderedBasis K V n) (i j : Fin n) :
    (orderedBasisPairs X Y).val.2 i j = Y.symm (X.vector i) j := by
  let A := Y.trans X.symm
  change dualRowChange (dualRowChange A.symm) (unitRow i) j = A.symm (unitRow i) j
  have h := dualRowChange_eval (dualRowChange A.symm) (unitRow j) (unitRow i)
  have h' := transposeEval A (dualRowChange (dualRowChange A.symm) (unitRow i)) (unitRow j)
  simp only [rowFunctional_unit] at h'
  have hm := transposeEval A (A.symm (unitRow i)) (unitRow j)
  rw [A.apply_symm_apply] at hm
  apply congrFun _
  apply A.injective
  apply rowFunctionalEquiv.injective
  ext u
  have hz := dualRowChange_eval (dualRowChange A.symm) u (unitRow i)
  have hh := transposeEval A (dualRowChange (dualRowChange A.symm) (unitRow i)) u
  rw [← hh,hz,A.apply_symm_apply]

/-- The first holding keeps the designated X suffix. The second
is ordered by the exchange permutation and keeps the corresponding
Y suffix. Their being bases is independent of these presentation
orders. -/
def firstHolding (X Y : OrderedBasis K V n) (order : Equiv.Perm (Fin n)) (t : ℕ) :
    Fin n → V :=
  fun i => if i.val < t then Y.vector (order i) else X.vector i

def secondHolding (X Y : OrderedBasis K V n) (order : Equiv.Perm (Fin n)) (t : ℕ) :
    Fin n → V :=
  fun i => if i.val < t then X.vector i else Y.vector (order i)

def OrderedSerialExchange (X Y : OrderedBasis K V n) (order : Equiv.Perm (Fin n)) : Prop :=
  ∀ t ≤ n, Function.Bijective (synthRows (firstHolding X Y order t)) ∧
    Function.Bijective (synthRows (secondHolding X Y order t))

private theorem holding_cut_bijective (M : Fin n → Rows (Fin n) K) (t : ℕ) (ht : t ≤ n)
    (hTail : ∀ i : Fin n, t ≤ i.val → M i = unitRow i) :
    Function.Bijective (synthRows M) ↔
      Function.Bijective (synthRows (fun i j : Fin t =>
        M (rowPrefixEquiv ht (.inl i)) (rowPrefixEquiv ht (.inl j)))) := by
  let e := splitAtPrefix (K := K) ht
  let A : Rows (Fin t) K →ₗ[K] Rows (Fin t) K :=
    synthRows (fun i j => M (rowPrefixEquiv ht (.inl i)) (rowPrefixEquiv ht (.inl j)))
  let B : Rows (Fin t) K →ₗ[K] Rows (Fin (n-t)) K :=
    synthRows (fun i j => M (rowPrefixEquiv ht (.inl i)) (rowPrefixEquiv ht (.inr j)))
  have he (u : Rows (Fin n) K) :
      e (synthRows M u) = holdingSynthesis A B (e u) := by
    let r := rowPrefixEquiv ht
    have hsplit (j : Fin n) : ∑ i, u i*M i j =
        ∑ i : Fin t ⊕ Fin (n-t), u (r i)*M (r i) j :=
      (Fintype.sum_equiv r _ _ (fun _ => rfl)).symm
    have hu (q : Fin n) : synthRows M u q = ∑ i, u i*M i q := by
      simp [synthRows_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    have hR (i : Fin (n-t)) : M (r (.inr i)) = unitRow (r (.inr i)) :=
      hTail _ (by change t ≤ t+i.val; omega)
    rw [holdingSynthesis_apply]
    apply Prod.ext
    · funext j
      change synthRows M u (r (.inl j)) = _
      rw [hu,hsplit,Fintype.sum_sum_type]
      simp [A,e,synthRows_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hR,unitRow,r.injective.eq_iff,
        splitAtPrefix,joinRows]
    · funext j
      change synthRows M u (r (.inr j)) = _
      rw [hu,hsplit,Fintype.sum_sum_type]
      simp [B,e,synthRows_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hR,unitRow,r.injective.eq_iff,
        splitAtPrefix,joinRows,mul_ite,eq_comm]
  have h' : Function.Bijective (synthRows M) ↔ Function.Bijective (holdingSynthesis A B) := by
    constructor
    · intro h
      constructor
      · intro u v hv
        have hEq := (he (e.symm u)).trans ((by rw [e.apply_symm_apply,hv] :
          holdingSynthesis A B (e (e.symm u)) = holdingSynthesis A B v).trans
          (by simpa only [e.apply_symm_apply] using (he (e.symm v)).symm))
        exact e.symm.injective (h.1 (e.injective hEq))
      · intro w
        obtain ⟨u,hu⟩ := h.2 (e.symm w)
        have hh := he u
        rw [hu,e.apply_symm_apply] at hh
        exact ⟨e u,hh.symm⟩
    · intro h
      constructor
      · intro u v he'
        apply e.injective
        apply h.1
        rw [← he,← he,he']
      · intro w
        obtain ⟨v,hv⟩ := h.2 (e w)
        refine ⟨e.symm v,e.injective ?_⟩
        rw [he,e.apply_symm_apply,hv]
  exact h'.trans (holdingSynthesis_bijective A B)

/-- The full original-matrix cuts imply the original ordered-basis
exchange conditions. This includes overlap between the two bases
whenever the paired sample has a successful order. -/
theorem fullSerialCuts_orderedBases (X Y : OrderedBasis K V n) (order : Equiv.Perm (Fin n)) :
    FullSerialCuts (orderedBasisPairs X Y) order → OrderedSerialExchange X Y order := by
  intro hs t ht
  let P := orderedBasisPairs X Y
  let r := backwardRows ht
  let c := r.trans order
  let F := exposeMatrix r c P
  have hp := hs t ht
  change Function.Bijective (leadingMinor F) ∧ Function.Bijective (leadingMinor (swapFrame F)) at hp
  let E := (LinearEquiv.funCongrLeft K K order) -- read the Y coordinates in partner order
  let M₁ (i : Fin n) := X.symm (firstHolding X Y order t i)
  let M₂ (i : Fin n) := E (Y.symm (secondHolding X Y order t i))
  have hM₁ : ∀ i : Fin n, t ≤ i.val → M₁ i = unitRow i := by
    intro i hi
    simp [M₁,firstHolding,not_lt_of_ge hi,OrderedBasis.vector]
  have hM₂ : ∀ i : Fin n, t ≤ i.val → M₂ i = unitRow i := by
    intro i hi
    funext j
    simp [M₂,secondHolding,not_lt_of_ge hi,OrderedBasis.vector,E,unitRow,order.injective.eq_iff]
  let S₁ (i j : Fin t) := P.val.1 (r (.inl i)) (c (.inl j))
  let S₂ (i j : Fin t) := P.val.2 (r (.inl i)) (c (.inl j))
  have hlead₁ : leadingMinor F = synthRows S₁ := by
    apply LinearMap.ext
    intro u
    funext j
    have he := congrArg (splitRows c) (expose_left_top_eval r c P u)
    rw [LinearEquiv.apply_symm_apply,map_sum] at he
    simp only [map_smul] at he
    simpa [F,leadingMinor,S₁,synthRows_apply,splitRows,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      using congrFun (congrArg Prod.fst he) j
  have hlead₂ : leadingMinor (swapFrame F) = synthRows S₂ := by
    apply LinearMap.ext
    intro u
    funext j
    have he := congrArg (splitRows c) (expose_right_top_eval r c P u)
    rw [LinearEquiv.apply_symm_apply,map_sum] at he
    simp only [map_smul] at he
    simpa [F,leadingMinor,swapFrame,S₂,synthRows_apply,splitRows,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul] using congrFun (congrArg Prod.fst he) j
  have hfirst (i j : Fin t) : M₁ (rowPrefixEquiv ht (.inl i)) (rowPrefixEquiv ht (.inl j)) = S₁ j i := by
    simp [M₁,S₁,r,c,backwardRows_top,firstHolding,paired_basis_left,
      rowPrefix_left,i.isLt,P]
  have hsecond (i j : Fin t) : M₂ (rowPrefixEquiv ht (.inl i)) (rowPrefixEquiv ht (.inl j)) = S₂ i j := by
    simp [M₂,S₂,r,c,backwardRows_top,secondHolding,paired_basis_right,
      rowPrefix_left,i.isLt,P,E]
  have hv₁ : Function.Bijective (synthRows M₁) := by
    apply (holding_cut_bijective M₁ t ht hM₁).mpr
    simp_rw [hfirst]
    have he : synthRows (fun i j => S₁ j i) = coordinateTranspose S₁ := by
      ext u j
      simp [synthRows_apply,coordinateTranspose,rowFunctional_apply,Finset.sum_apply,
        Pi.smul_apply,smul_eq_mul,mul_comm]
    rw [he]
    have hi := (columns_surjective_iff_transpose_injective S₁).mp (hlead₁ ▸ hp.1).2
    exact ⟨hi,Finite.injective_iff_surjective.mp hi⟩
  have hv₂ : Function.Bijective (synthRows M₂) := by
    apply (holding_cut_bijective M₂ t ht hM₂).mpr
    simp_rw [hsecond]
    exact hlead₂ ▸ hp.2
  have he₁ : synthRows (firstHolding X Y order t) = X.toLinearMap.comp (synthRows M₁) := by
    apply LinearMap.ext
    intro u
    simp [synthRows_apply,M₁,map_sum,map_smul]
  have he₂ : synthRows (secondHolding X Y order t) =
      (Y.toLinearMap.comp E.symm.toLinearMap).comp (synthRows M₂) := by
    apply LinearMap.ext
    intro u
    simp [synthRows_apply,M₂,map_sum,map_smul]
  rw [he₁,he₂]
  exact ⟨X.bijective.comp hv₁,Y.bijective.comp (E.symm.bijective.comp hv₂)⟩

def exchangeOnOrderedBases (hn : 0 < n) (X Y : OrderedBasis K V n) :
    Option (Equiv.Perm (Fin n)) :=
  manuscriptSerialOrder hn (orderedBasisPairs X Y)

/-- The fixed prescribed basis is arbitrary. Under the uniform law
on ordered bases the concrete coordinate algorithm has the same
failure probability and every output satisfies all original
ordered-basis holdings. -/
theorem random_ordered_basis_exchange (hn : 0 < n) (X : OrderedBasis K V n) :
    (∀ Y o, exchangeOnOrderedBases hn X Y = some o → OrderedSerialExchange X Y o) ∧
    uniformProbability (OrderedBasis K V n) (fun Y => exchangeOnOrderedBases hn X Y = none) ≤
      (5001+1000/(10*Real.log 2))*(1+Real.log n)*targetRate n := by
  obtain ⟨hcorrect,hrate⟩ := random_bases_full_serial (K := K) hn
  refine ⟨fun Y o ho => fullSerialCuts_orderedBases X Y o
    (hcorrect (orderedBasisPairs X Y) o ho),?_⟩
  simpa only [exchangeOnOrderedBases,uniformProbability_equiv (orderedBasisPairs X)] using hrate

end
end BasisExchange.RB
