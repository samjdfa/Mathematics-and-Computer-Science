import RB_RandomBases.Proofs.BottomMarginal
import RB_RandomBases.Proofs.FiniteExecution

namespace BasisExchange.RB

open scoped BigOperators Classical

noncomputable section

variable {K I R : Type} [Field K] [Fintype K] [Fintype I] [Fintype R]

def coordinateTranspose (a : R → Rows I K) : Rows I K →ₗ[K] Rows R K :=
  LinearMap.pi fun j => rowFunctional (a j)

theorem coordinateTranspose_unit (a : R → Rows I K) (i : I) (j : R) :
    coordinateTranspose a (unitRow i) j = a j i := rowFunctional_unit _ _

theorem reconstruct_from_column (A : Rows I K →ₗ[K] Rows R K) :
    coordinateTranspose (fun j i => A (unitRow i) j) = A := by
  ext u j
  have hu : (∑ i, u i • unitRow i) = u := by
    funext i
    simp [unitRow,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite,eq_comm]
  have h := congrFun (congrArg A hu) j
  rw [map_sum] at h
  simpa [coordinateTranspose,rowFunctional_apply,Finset.sum_apply,map_smul,
    Pi.smul_apply,smul_eq_mul,mul_comm] using h

def transposeCoordinatesEquiv :
    (R → Rows I K) ≃ (Rows I K →ₗ[K] Rows R K) :=
  ⟨coordinateTranspose,fun A j i => A (unitRow i) j,
    fun A => funext fun j => funext fun i => coordinateTranspose_unit A i j,
    reconstruct_from_column⟩

/-- The column array has full row rank precisely when its coefficient
transpose is injective. -/
theorem columns_surjective_iff_transpose_injective (a : R → Rows I K) :
    Function.Surjective (synthRows a) ↔ Function.Injective (coordinateTranspose a) := by
  have hEval (z : Rows I K) (w : Rows R K) :
      rowFunctional z (synthRows a w) = ∑ j, w j * coordinateTranspose a z j := by
    rw [synthRows_apply,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,smul_eq_mul]
    congr 1
    simp [coordinateTranspose,rowFunctional_apply,mul_comm]
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  constructor
  · intro hs z hz
    apply rowFunctionalEquiv.injective
    ext w
    obtain ⟨v,rfl⟩ := hs w
    simp [hEval,hz]
  · intro h
    by_contra hn
    let L := synthRows a
    have hR : L.range ≠ ⊤ := fun he => hn (LinearMap.range_eq_top.mp he)
    obtain ⟨x,hx⟩ : ∃ x : Rows I K, x ∉ L.range := by
      by_contra! hAll
      exact hR (top_unique (fun x _ => hAll x))
    let Q := Rows I K ⧸ L.range
    let b := Module.finBasis K Q
    let q := L.range.mkQ x
    have hq : q ≠ 0 := fun he => hx (Submodule.Quotient.mk_eq_zero.mp he)
    obtain ⟨j,hj⟩ : ∃ j, b.equivFun q j ≠ 0 := by
      by_contra! h'
      exact hq (b.equivFun.injective (funext fun j => by simpa using h' j))
    let φ : Rows I K →ₗ[K] K :=
      (LinearMap.proj j).comp (b.equivFun.toLinearMap.comp L.range.mkQ)
    let z := rowFunctionalEquiv.symm φ
    have hz : z ≠ 0 := by
      intro he
      have hh : rowFunctional z = φ := rowFunctionalEquiv.apply_symm_apply φ
      have hval := congrFun (congrArg (fun f : Rows I K →ₗ[K] K => (f : Rows I K → K)) hh) x
      exact hj (by simpa [he,rowFunctional,φ,q] using hval.symm)
    have hzero : coordinateTranspose a z = 0 := by
      funext k
      have hm : a k ∈ L.range := by
        refine ⟨unitRow k,?_⟩
        simp [L,synthRows_apply,unitRow,ite_smul]
      have hp : φ (a k) = 0 := by
        change b.equivFun (L.range.mkQ (a k)) j = 0
        rw [show L.range.mkQ (a k) = 0 from Submodule.Quotient.mk_eq_zero.mpr hm]
        simp
      have hh : rowFunctional z = φ := rowFunctionalEquiv.apply_symm_apply φ
      have he : coordinateTranspose a z k = rowFunctional z (a k) := by
        simp [coordinateTranspose,rowFunctional_apply,mul_comm]
      rw [he,hh,hp]
      rfl
    exact hz (h z hzero)

theorem tail_deficiency_from_rank {L : Type} [Fintype L]
    (a : L ⊕ R → Rows I K) :
    (¬ Function.Surjective (synthRows (fun j : R => a (.inr j)))) ↔
      ∃ z : {z : Rows I K // z ≠ 0}, ∀ j : R, rowEval z.val (a (.inr j)) = 0 := by
  rw [columns_surjective_iff_transpose_injective,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  push_neg
  constructor
  · rintro ⟨z,hz,hn⟩
    refine ⟨⟨z,hn⟩,fun j => ?_⟩
    have he := congrFun hz j
    simpa [coordinateTranspose,rowEval_apply,rowFunctional_apply,mul_comm] using he
  · rintro ⟨⟨z,hn⟩,hz⟩
    refine ⟨z,funext fun j => ?_,hn⟩
    simpa [coordinateTranspose,rowEval_apply,rowFunctional_apply,mul_comm] using hz j

theorem good_tail_implies_full_rank {L : Type} [Fintype L]
    (a : L ⊕ R → Rows I K)
    (h : Function.Surjective (synthRows (fun j : R => a (.inr j)))) :
    Function.Injective (coordinateTranspose a) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro z hz
  have hi := (columns_surjective_iff_transpose_injective (fun j : R => a (.inr j))).mp h
  apply hi
  funext j
  exact congrFun hz (.inr j)

theorem normalized_bottom_bad_tail_le_unconditional {L : Type} [Fintype L]
    (full good : Finset (L ⊕ R → Rows I K))
    (hfull : ∀ a, a ∈ full ↔ Function.Injective (coordinateTranspose a))
    (hgood : ∀ a, a ∈ good ↔ Function.Surjective (synthRows (fun j : R => a (.inr j))))
    (hF : full.Nonempty) :
    ((full \ good).card : ℝ)/full.card ≤
      ((Finset.univ \ good).card : ℝ)/Fintype.card (L ⊕ R → Rows I K) := by
  apply tail_conditioning_decreases_failure _ _ _ hF
  intro a ha
  exact (hfull a).mpr (good_tail_implies_full_rank a ((hgood a).mp ha))

end
end BasisExchange.RB
