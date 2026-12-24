import RB_RandomBases.Proofs.HistoryPermutation
import RB_RandomBases.Proofs.Symmetrization
import RB_RandomBases.Proofs.CopySearch

/-! From the affine-pair law to a bound conditional on the entire history. -/
namespace BasisExchange.RB

open scoped BigOperators Classical

section Dual

variable {K I : Type} [Field K] [Fintype I]

noncomputable def rowFunctionalEquiv : Rows I K ≃ₗ[K] (Rows I K →ₗ[K] K) where
  toFun := rowFunctional
  invFun φ i := φ (unitRow i)
  left_inv v := by funext i; exact rowFunctional_unit v i
  right_inv := rowFunctional_coord
  map_add' v w := by
    ext u
    simp only [rowFunctional_apply,Pi.add_apply,add_mul,Finset.sum_add_distrib,
      LinearMap.add_apply]
  map_smul' c v := by
    ext u
    simp only [rowFunctional_apply,Pi.smul_apply,smul_eq_mul,LinearMap.smul_apply,mul_assoc,Finset.mul_sum]

def inverseDual (T : Rows I K ≃ₗ[K] Rows I K) :
    (Rows I K →ₗ[K] K) ≃ₗ[K] (Rows I K →ₗ[K] K) where
  toFun φ := φ.comp T.symm.toLinearMap
  invFun φ := φ.comp T.toLinearMap
  left_inv φ := by ext u; simp
  right_inv φ := by ext u; simp
  map_add' _ _ := by ext u; rfl
  map_smul' _ _ := by ext u; rfl

noncomputable def dualRowChange (T : Rows I K ≃ₗ[K] Rows I K) :
    Rows I K ≃ₗ[K] Rows I K :=
  (rowFunctionalEquiv.trans (inverseDual T)).trans rowFunctionalEquiv.symm

theorem dualRowChange_eval (T : Rows I K ≃ₗ[K] Rows I K) (u v : Rows I K) :
    rowFunctional (dualRowChange T v) (T u) = rowFunctional v u := by
  change rowFunctionalEquiv
    (rowFunctionalEquiv.symm ((inverseDual T) (rowFunctionalEquiv v))) (T u) = _
  rw [rowFunctionalEquiv.apply_symm_apply]
  change rowFunctional v (T.symm (T u)) = _
  rw [T.symm_apply_apply]

noncomputable def initialUnitPair (i : I) : UnitPair K (Rows I K) :=
  ⟨unitRow i,rowFunctional (unitRow i),by rw [rowFunctional_unit]; simp [unitRow]⟩

theorem residualPairs_first (C D T : Rows I K ≃ₗ[K] Rows I K) (i : I) :
    (residualPairs C D (firstPair (initialUnitPair i) T)).val =
      (C (T (unitRow i)),D (dualRowChange T (unitRow i))) := rfl

end Dual

variable {K I Ω : Type} [Field K] [Fintype K] [Fintype I] [Nonempty I]
  [Fintype Ω] [Nonempty Ω]

/-- The residual covariance equations permit averaging the uniform
affine-pair estimate over all completions of the history. -/
theorem history_conditional_ceiling
    (i : I) (S : Finset I)
    (perm : (Rows I K ≃ₗ[K] Rows I K) → Equiv.Perm Ω)
    (C D : Ω → Rows I K ≃ₗ[K] Rows I K)
    (a b : Ω → Rows I K)
    (ha : ∀ T ω, a (perm T ω) = C ω (T (unitRow i)))
    (hb : ∀ T ω, b (perm T ω) = D ω (dualRowChange T (unitRow i))) :
    (Fintype.card {ω : Ω // ∀ j ∈ S, a ω j = 0 ∨ b ω j = 0} : ℝ) / Fintype.card Ω ≤
      missCeiling (Fintype.card K) (Fintype.card I) S.card := by
  classical
  let miss (ω : Ω) := ∀ j ∈ S, a ω j = 0 ∨ b ω j = 0
  let G := Rows I K ≃ₗ[K] Rows I K
  letI : Finite G :=
    Finite.of_injective (fun T : G => (T : Rows I K → Rows I K))
      (fun _ _ h => LinearEquiv.ext (congrFun h))
  letI : Fintype G := Fintype.ofFinite _
  letI : Nonempty G := ⟨LinearEquiv.refl K _⟩
  have horbit (ω : Ω) :
      (∑ T : G, if miss (perm T ω) then (1 : ℝ) else 0) / Fintype.card G ≤
        missCeiling (Fintype.card K) (Fintype.card I) S.card := by
    rw [indicator_sum_eq_card]
    have hmatch (T : G) :
        miss (perm T ω) ↔
          ∀ j ∈ S, (residualPairs (C ω) (D ω) (firstPair (initialUnitPair i) T)).val.1 j = 0 ∨
            (residualPairs (C ω) (D ω) (firstPair (initialUnitPair i) T)).val.2 j = 0 := by
      simp only [miss,ha,hb,residualPairs_first]
    let e : {T : G // miss (perm T ω)} ≃
      {T : G // ∀ j ∈ S,
        (residualPairs (C ω) (D ω) (firstPair (initialUnitPair i) T)).val.1 j = 0 ∨
        (residualPairs (C ω) (D ω) (firstPair (initialUnitPair i) T)).val.2 j = 0} :=
      ⟨fun T => ⟨T.val,(hmatch T.val).mp T.property⟩,
        fun T => ⟨T.val,(hmatch T.val).mpr T.property⟩,
        fun _ => Subtype.ext rfl,fun _ => Subtype.ext rfl⟩
    rw [Fintype.card_congr e]
    simpa only [Nat.card_eq_fintype_card] using residual_miss_ceiling (initialUnitPair i) (C ω) (D ω) S
  have hfinal := completion_probability_bound perm miss (missCeiling (Fintype.card K) (Fintype.card I) S.card) horbit
  simpa only [indicator_sum_eq_card,miss] using hfinal

theorem history_conditional_miss
    (i : I) (S : Finset I)
    (perm : (Rows I K ≃ₗ[K] Rows I K) → Equiv.Perm Ω)
    (C D : Ω → Rows I K ≃ₗ[K] Rows I K)
    (a b : Ω → Rows I K)
    (ha : ∀ T ω, a (perm T ω) = C ω (T (unitRow i)))
    (hb : ∀ T ω, b (perm T ω) = D ω (dualRowChange T (unitRow i))) :
    (Fintype.card {ω : Ω // ∀ j ∈ S, a ω j = 0 ∨ b ω j = 0} : ℝ) / Fintype.card Ω ≤
      rho (Fintype.card K)^S.card := by
  exact (history_conditional_ceiling i S perm C D a b ha hb).trans
    (missCeiling_le_power _ _ _)

end BasisExchange.RB
