import RB_RandomBases.Proofs.RandomOrders

namespace BasisExchange.RB

open scoped BigOperators Classical
noncomputable section

variable (K : Type*) [Field K] [Fintype K]

def threeRowExample : Sample 3 K := by
  let P : Matrix (Fin 3) (Fin 3) K := !![0,1,1;1,1,1;1,0,1]
  let Q : Matrix (Fin 3) (Fin 3) K := !![-1,0,1;1,1,-1;0,-1,1]
  refine ⟨(P,Q),?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P,Q,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,Fin.sum_univ_three]

private theorem scalarRow_surjective (a : K) :
    Function.Surjective (synthRows (fun _ _ : Fin 1 => a)) ↔ a ≠ 0 := by
  constructor
  · intro h ha
    obtain ⟨u,hu⟩ := h (unitRow 0)
    have h0 := congrFun hu 0
    simpa [synthRows_apply,Fin.sum_univ_one,unitRow,ha] using h0
  · intro ha v
    refine ⟨fun _ => v 0/a,?_⟩
    funext i
    fin_cases i
    simp [synthRows_apply,Fin.sum_univ_one,div_mul_cancel₀ _ ha]

private theorem first_end_test (P : Sample 3 K) (σ : Equiv.Perm (Fin 3)) :
    orderCut P σ 1 (by decide) ↔ P.val.1 0 (σ 0) ≠ 0 ∧ P.val.2 0 (σ 0) ≠ 0 := by
  let r := backwardRows (n := 3) (t := 1) (by decide)
  let c := r.trans σ
  let F := exposeMatrix r c P
  have h₁ : leadingMinor F = synthRows (fun _ _ : Fin 1 => P.val.1 0 (σ 0)) := by
    ext u i
    fin_cases i
    have h := congrArg (splitRows c) (expose_left_top_eval r c P u)
    rw [LinearEquiv.apply_symm_apply,map_sum] at h
    simp only [map_smul] at h
    have he := congrFun (congrArg Prod.fst h) 0
    simpa [F,c,r,backwardRows_top,rowPrefix_left,leadingMinor,splitRows,Fin.sum_univ_one,synthRows_apply,
      Pi.smul_apply,smul_eq_mul] using he
  have h₂ : leadingMinor (swapFrame F) = synthRows (fun _ _ : Fin 1 => P.val.2 0 (σ 0)) := by
    ext u i
    fin_cases i
    have h := congrArg (splitRows c) (expose_right_top_eval r c P u)
    rw [LinearEquiv.apply_symm_apply,map_sum] at h
    simp only [map_smul] at h
    have he := congrFun (congrArg Prod.fst h) 0
    simpa [F,c,r,backwardRows_top,rowPrefix_left,leadingMinor,swapFrame,splitRows,Fin.sum_univ_one,
      synthRows_apply,Pi.smul_apply,smul_eq_mul] using he
  change (Function.Bijective (leadingMinor F) ∧ Function.Bijective (leadingMinor (swapFrame F))) ↔ _
  rw [h₁,h₂]
  simp only [Function.Bijective,Finite.injective_iff_surjective,and_self,scalarRow_surjective]

private theorem last_end_test (P : Sample 3 K) (σ : Equiv.Perm (Fin 3)) :
    orderCut P σ 2 (by decide) ↔ P.val.1 2 (σ 2) ≠ 0 ∧ P.val.2 2 (σ 2) ≠ 0 := by
  rw [orderCut_iff_trailing]
  have he (i : Fin (3-2)) :
      backwardRows (t := 2) (n := 3) (by decide) (.inr (.inr i)) = 2 := by
    apply Fin.ext
    rw [backwardRows_bottom]
    have hi := i.isLt
    omega
  simp only [Equiv.trans_apply,he,scalarRow_surjective]

/-- Rows 1 and 3 are both forced to use the third column at their
respective ends, so the original row order is impossible. -/
theorem threeRowExample_prescribed_fails :
    ¬ ∃ σ, FullSerialCuts (threeRowExample K) σ := by
  rintro ⟨σ,h⟩
  have h1 := (first_end_test K (threeRowExample K) σ).mp (h 1 (by decide))
  have h2 := (last_end_test K (threeRowExample K) σ).mp (h 2 (by decide))
  have h01 : σ 0 = 2 := by
    have hh := h1
    generalize he : σ 0 = j at hh ⊢
    fin_cases j <;> simp [threeRowExample] at hh ⊢
  have h21 : σ 2 = 2 := by
    have hh := h2
    generalize he : σ 2 = j at hh ⊢
    fin_cases j <;> simp [threeRowExample] at hh ⊢
  have he := σ.injective (h01.trans h21.symm)
  exact (by decide : (0 : Fin 3) ≠ 2) he

theorem threeRowExample_reordered_succeeds :
    FullSerialCuts (permuteRows (Equiv.swap (0 : Fin 3) 1) (threeRowExample K)) (Equiv.refl _) := by
  let P := permuteRows (Equiv.swap (0 : Fin 3) 1) (threeRowExample K)
  intro t ht
  interval_cases t
  · exact ⟨⟨fun _ _ _ => Subsingleton.elim _ _,fun x => ⟨x,Subsingleton.elim _ _⟩⟩,
      ⟨⟨fun _ _ _ => Subsingleton.elim _ _,fun x => ⟨x,Subsingleton.elim _ _⟩⟩⟩
  · apply (first_end_test K P _).mpr
    simp [P,permuteRows,threeRowExample,Equiv.swap_apply_left]
  · apply (last_end_test K P _).mpr
    simp [P,permuteRows,threeRowExample]
  · rw [orderCut_iff_trailing]
    exact ⟨fun x => ⟨x,Subsingleton.elim _ _⟩,fun x => ⟨x,Subsingleton.elim _ _⟩⟩

end
end BasisExchange.RB
