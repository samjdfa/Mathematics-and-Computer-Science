import RB_RandomBases.Proofs.BasisMatrices
import RB_RandomBases.Proofs.FailureComposition

namespace BasisExchange.RB

open scoped BigOperators Classical

noncomputable section

variable {K J I : Type} [Fintype K] [Field K] [Fintype J] [Fintype I]
  [DecidableEq J] [DecidableEq I]

def joinRows : Rows J K × Rows I K ≃ₗ[K] Rows (J ⊕ I) K where
  toFun u := Sum.elim u.1 u.2
  invFun r := (r ∘ Sum.inl,r ∘ Sum.inr)
  left_inv _ := rfl
  right_inv _ := by funext i; cases i <;> rfl
  map_add' _ _ := by funext i; cases i <;> rfl
  map_smul' _ _ := by funext i; cases i <;> rfl

theorem joinRows_rightUnit (i : I) :
    joinRows (0,unitRow i) = (unitRow (Sum.inr i) : Rows (J ⊕ I) K) := by
  funext j
  cases j <;> simp [joinRows,unitRow]

private theorem unit_expansion {T : Type} [Fintype T] (v : Rows T K) :
    (∑ i, v i • unitRow i) = v := by
  funext j
  simp [Finset.sum_apply,Pi.smul_apply,unitRow,smul_eq_mul,mul_ite,eq_comm]

private theorem read_eq_of_units {U : Type} [AddCommGroup U] [Module K U]
    {A B : Rows I K →ₗ[K] U} (h : ∀ i : I, A (unitRow i) = B (unitRow i)) : A = B := by
  ext v
  rw [← unit_expansion v,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,h]

def concreteBottom (P : PairedMatrices (J ⊕ I) K) :
    BlockPair K (Rows I K) (Rows (J ⊕ I) K) where
  bottom := (rowSynthesis P.val.1).comp
    (joinRows.toLinearMap.comp (LinearMap.inr K (Rows J K) (Rows I K)))
  dual := LinearMap.pi fun i => rowFunctional (P.val.2 (Sum.inr i))
  normalized := by
    intro u
    funext i
    have h := rowSynthesis_pairing P.val.1 P.val.2 P.property
      (joinRows (0,u)) (unitRow (Sum.inr i))
    rw [rowSynthesis_unit] at h
    simp only [rowEval_apply,unitRow,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,if_true] at h
    simpa [rowFunctional_apply,mul_comm,joinRows] using h

private theorem upper_annihilated (P : PairedMatrices (J ⊕ I) K) (w : Rows J K) :
    (concreteBottom P).dual (rowSynthesis P.val.1 (joinRows (w,0))) = 0 := by
  funext i
  have h := rowSynthesis_pairing P.val.1 P.val.2 P.property
    (joinRows (w,0)) (unitRow (Sum.inr i))
  rw [rowSynthesis_unit] at h
  simp only [rowEval_apply,unitRow,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] at h
  simpa [concreteBottom,rowFunctional_apply,mul_comm,joinRows] using h

private def bottomCompletion (P : PairedMatrices (J ⊕ I) K) :
    BlockCompletion (Rows J K) (concreteBottom P) :=
  ⟨joinRows.trans (pairedMatricesEquiv P), (fun _ => rfl), upper_annihilated P⟩

/-- The actual bottom observations from a uniform paired matrix are
its normalized bottom/dual pair. Each remaining completion is
represented without duplication by its action on the upper rows. -/
def concreteBottomEquiv : PairedMatrices (J ⊕ I) K ≃
    (Σ b : BlockPair K (Rows I K) (Rows (J ⊕ I) K), BlockCompletion (Rows J K) b) where
  toFun P := ⟨concreteBottom P,bottomCompletion P⟩
  invFun z := pairedMatricesEquiv.symm (joinRows.symm.trans z.2.val)
  left_inv P := by
    apply pairedMatricesEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext u
    simp [bottomCompletion]
  right_inv := by
    rintro ⟨b,e⟩
    let P := pairedMatricesEquiv.symm (joinRows.symm.trans e.val)
    have hp : pairedMatricesEquiv P = joinRows.symm.trans e.val :=
      Equiv.apply_symm_apply _ _
    have hl (w : Rows (J ⊕ I) K) : rowSynthesis P.val.1 w = e.val (joinRows.symm w) :=
      congrFun (congrArg (fun T : Rows (J ⊕ I) K ≃ₗ[K] Rows (J ⊕ I) K =>
        (T : Rows (J ⊕ I) K → Rows (J ⊕ I) K)) hp) w
    have hbottom : (concreteBottom P).bottom = b.bottom := by
      ext u
      change rowSynthesis P.val.1 (joinRows (0,u)) = b.bottom u
      rw [hl,joinRows.symm_apply_apply,e.property.1]
    have hdual : (concreteBottom P).dual = b.dual := by
      ext w
      obtain ⟨⟨v,u⟩,rfl⟩ := e.val.surjective w
      have he : e.val (v,u) = e.val (v,0)+e.val (0,u) := by
        rw [← map_add]
        congr 1 <;> simp
      rw [he,map_add,map_add,e.property.2,e.property.1,b.normalized,zero_add]
      have h₁ : (concreteBottom P).dual (e.val (v,0)) = 0 := by
        rw [← joinRows.symm_apply_apply (v,0),← hl]
        exact upper_annihilated P v
      have h₂ : (concreteBottom P).dual (b.bottom u) = u := by
        rw [← hbottom,(concreteBottom P).normalized]
      rw [h₁,h₂,zero_add]
    have hb : concreteBottom P = b := by
      cases b
      generalize concreteBottom P = t at hbottom hdual ⊢
      cases t
      cases hbottom
      cases hdual
      rfl
    apply Sigma.ext hb
    apply Subtype.heq_iff_coe_eq.mpr
    ext u
    change pairedMatricesEquiv P (joinRows u) = e.val u
    rw [hp,LinearEquiv.trans_apply,joinRows.symm_apply_apply]

private def bottomKernelEquiv (b : BlockPair K (Rows I K) (Rows (J ⊕ I) K)) :
    LinearMap.ker b.dual ≃ₗ[K] Rows J K := by
  apply LinearEquiv.ofFinrankEq
  have h := b.split.finrank_eq
  simp only [Module.finrank_prod,Module.finrank_pi,Module.finrank_self,Fintype.card_sum,mul_one] at h ⊢
  omega

def concreteUniformBottomProduct : PairedMatrices (J ⊕ I) K ≃
    BlockPair K (Rows I K) (Rows (J ⊕ I) K) × (Rows J K ≃ₗ[K] Rows J K) :=
  concreteBottomEquiv.trans
    { toFun := fun x => (x.1,((completionKernelEquiv x.1) x.2).trans (bottomKernelEquiv x.1))
      invFun := fun x => ⟨x.1,(completionKernelEquiv x.1).symm
        (x.2.trans (bottomKernelEquiv x.1).symm)⟩
      left_inv := by
        rintro ⟨b,e⟩
        simp [LinearEquiv.trans_assoc]
      right_inv := by
        rintro ⟨b,e⟩
        simp [LinearEquiv.trans_assoc] }

theorem concreteBottom_uniform (E : BlockPair K (Rows I K) (Rows (J ⊕ I) K) → Prop) :
    (Nat.card {P : PairedMatrices (J ⊕ I) K // E (concreteBottom P)} : ℝ) /
      Nat.card (PairedMatrices (J ⊕ I) K) =
    (Nat.card {b : BlockPair K (Rows I K) (Rows (J ⊕ I) K) // E b} : ℝ) /
      Nat.card (BlockPair K (Rows I K) (Rows (J ⊕ I) K)) := by
  let T := Rows J K ≃ₗ[K] Rows J K
  letI : Finite T := Finite.of_injective
    (fun e : T => (e : Rows J K → Rows J K)) (fun _ _ h => LinearEquiv.ext (congrFun h))
  letI : Fintype T := Fintype.ofFinite _
  letI : Nonempty T := ⟨LinearEquiv.refl K _⟩
  exact uniform_first_factor (concreteUniformBottomProduct (K := K) (J := J) (I := I)) E

end
end BasisExchange.RB
