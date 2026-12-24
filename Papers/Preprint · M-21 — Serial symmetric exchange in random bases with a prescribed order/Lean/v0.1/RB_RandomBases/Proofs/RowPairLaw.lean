import RB_RandomBases.Proofs.PairFibers
import RB_RandomBases.Proofs.Probability

/-! The exact pushforward law for the first row and its inverse dual. -/
namespace BasisExchange.RB

open scoped BigOperators Classical

section UniformFibers

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W]

def firstPair (s : UnitPair K W) (T : W ≃ₗ[K] W) : UnitPair K W where
  vector := T s.vector
  covector := s.covector.comp T.symm.toLinearMap
  unit := by change s.covector (T.symm (T s.vector)) = 1; rw [T.symm_apply_apply,s.unit]

private theorem firstPair_eq {s p : UnitPair K W} {T : W ≃ₗ[K] W} :
    firstPair s T = p ↔ T s.vector = p.vector ∧ ∀ v, p.covector (T v) = s.covector v := by
  constructor
  · intro h
    refine ⟨congrArg UnitPair.vector h,?_⟩
    have he := congrArg UnitPair.covector h
    intro v
    rw [← he]
    change s.covector (T.symm (T v)) = _
    rw [T.symm_apply_apply]
  · rintro ⟨hv,hc⟩
    have he : s.covector.comp T.symm.toLinearMap = p.covector := by
      ext v
      have h := hc (T.symm v)
      rw [T.apply_symm_apply] at h
      exact h.symm
    cases p
    simp only [firstPair] at hv ⊢
    cases hv
    cases he
    rfl

private def asFiber (s p : UnitPair K W) :
    {T : W ≃ₗ[K] W // firstPair s T = p} ≃ PairFiber s p where
  toFun T := ⟨T.val,firstPair_eq.mp T.property⟩
  invFun T := ⟨T.val,firstPair_eq.mpr T.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private noncomputable def uniformBase (s : UnitPair K W) (P : UnitPair K W → Prop) :
    {T : W ≃ₗ[K] W // P (firstPair s T)} ≃
      {p : UnitPair K W // P p} × PairFiber s s := by
  let step (p : UnitPair K W) : PairFiber s p := Classical.choice (pairFiber_nonempty s p)
  let e (p : UnitPair K W) := (asFiber s p).trans (pairFiberEquiv s s p (step p)).symm
  refine {
    toFun := fun t => (⟨firstPair s t.val,t.property⟩, e _ ⟨t.val,rfl⟩)
    invFun := fun p => ⟨( (e p.1.val).symm p.2).val, by
      rw [((e p.1.val).symm p.2).property]
      exact p.1.property⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro t
    apply Subtype.ext
    exact congrArg Subtype.val ((e (firstPair s t.val)).symm_apply_apply ⟨t.val,rfl⟩)
  · rintro ⟨⟨p,hp⟩,t⟩
    let q := (e p).symm t
    have hq := q.property
    dsimp only
    generalize hq' : firstPair s q.val = p at *
    cases hq'
    apply Prod.ext (Subtype.ext rfl)
    exact (e _).apply_symm_apply t

private noncomputable def forgetTrue (T : Type) : {t : T // True} ≃ T :=
  ⟨Subtype.val,fun t => ⟨t,trivial⟩,fun _ => Subtype.ext rfl,fun _ => rfl⟩

theorem pair_law [Finite W] (s : UnitPair K W) (P : UnitPair K W → Prop) :
    (Nat.card {T : W ≃ₗ[K] W // P (firstPair s T)} : ℝ) / Nat.card (W ≃ₗ[K] W) =
      (Nat.card {p : UnitPair K W // P p} : ℝ) / Nat.card (UnitPair K W) := by
  classical
  have h := Nat.card_congr (uniformBase s P)
  have ht := Nat.card_congr (uniformBase s (fun _ => True))
  rw [Nat.card_prod] at h ht
  rw [Nat.card_congr (forgetTrue _), Nat.card_congr (forgetTrue _)] at ht
  haveI : Finite (W ≃ₗ[K] W) :=
    Finite.of_injective (fun T : W ≃ₗ[K] W => (T : W → W)) (fun _ _ h => LinearEquiv.ext (congrFun h))
  letI : Fintype (PairFiber s s) := Fintype.ofFinite _
  haveI : Nonempty (PairFiber s s) := pairFiber_nonempty s s
  have hn' : 0 < Nat.card (PairFiber s s) := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  have hn : (Nat.card (PairFiber s s) : ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
  rw [h,ht]
  simp only [Nat.cast_mul]
  exact mul_div_mul_right _ _ hn

end UniformFibers

section Rows

variable {K I : Type} [Field K] [Fintype I]

def unitRow (i : I) : Rows I K := fun j => if j = i then 1 else 0

def rowFunctional (v : Rows I K) : Rows I K →ₗ[K] K :=
  ∑ i, v i • LinearMap.proj i

theorem rowFunctional_apply (v u : Rows I K) :
    rowFunctional v u = ∑ i, v i * u i := by
  simp [rowFunctional, LinearMap.sum_apply, smul_eq_mul]

theorem rowFunctional_unit (v : Rows I K) (i : I) :
    rowFunctional v (unitRow i) = v i := by
  simp [rowFunctional_apply, unitRow, mul_ite]

theorem rowFunctional_coord (φ : Rows I K →ₗ[K] K) :
    rowFunctional (fun i => φ (unitRow i)) = φ := by
  ext u
  have h : (∑ i, u i • unitRow i) = u := by
    funext j
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unitRow, mul_ite, eq_comm]
  have hh := congrArg φ h
  rw [map_sum] at hh
  simp only [map_smul, smul_eq_mul] at hh
  rw [rowFunctional_apply]
  simpa only [mul_comm] using hh

/-- The coordinate form resulting from invertible residual-row maps
C and D on the two members of the dual pair. -/
def residualForm (C D : Rows I K ≃ₗ[K] Rows I K) : Form I K :=
  fun a => (rowFunctional (C.symm a)).comp D.symm.toLinearMap

private theorem residualForm_eval (C D : Rows I K ≃ₗ[K] Rows I K) (u v : Rows I K) :
    residualForm C D (C u) (D v) = rowFunctional v u := by
  simp only [residualForm, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    rowFunctional_apply, mul_comm]

theorem residualForm_nonzero (C D : Rows I K ≃ₗ[K] Rows I K) (u : Rows I K) (hu : u ≠ 0) :
    ∃ v, residualForm C D u v = 1 := by
  have hu' : C.symm u ≠ 0 := fun h => hu (C.symm.injective (h.trans (map_zero _).symm))
  obtain ⟨i,hi⟩ : ∃ i, C.symm u i ≠ 0 := by
    by_contra! h
    exact hu' (funext h)
  refine ⟨D ((C.symm u i)⁻¹ • unitRow i), ?_⟩
  change rowFunctional (C.symm u) (D.symm (D ((C.symm u i)⁻¹ • unitRow i))) = 1
  rw [D.symm_apply_apply, map_smul, rowFunctional_unit, smul_eq_mul, inv_mul_cancel₀ hi]

noncomputable def residualPairs (C D : Rows I K ≃ₗ[K] Rows I K) :
    UnitPair K (Rows I K) ≃ Solutions (residualForm C D) where
  toFun p := ⟨(C p.vector, D (fun i => p.covector (unitRow i))), by
    change residualForm C D (C p.vector) (D (fun i => p.covector (unitRow i))) = 1
    rw [residualForm_eval, rowFunctional_coord, p.unit]⟩
  invFun p := {
    vector := C.symm p.val.1
    covector := rowFunctional (D.symm p.val.2)
    unit := by
      have h := residualForm_eval C D (C.symm p.val.1) (D.symm p.val.2)
      rw [C.apply_symm_apply,D.apply_symm_apply,p.property] at h
      exact h.symm }
  left_inv p := by
    cases p
    simp only [LinearEquiv.symm_apply_apply, rowFunctional_coord]
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext (C.apply_symm_apply _) (by simp [rowFunctional_unit])

end Rows
end BasisExchange.RB

namespace BasisExchange.RB

open scoped Classical
open Fintype

variable {K I : Type} [Field K] [Fintype K] [Fintype I]

/-- The miss probability for a fixed completion after a uniform middle
basis change is exactly the affine-pair miss fraction. -/
theorem residual_miss_fraction (s : UnitPair K (Rows I K))
    (C D : Rows I K ≃ₗ[K] Rows I K) (S : Finset I) :
    let a (T : Rows I K ≃ₗ[K] Rows I K) := (residualPairs C D (firstPair s T)).val
    (Nat.card {T : Rows I K ≃ₗ[K] Rows I K //
        ∀ i ∈ S, (a T).1 i = 0 ∨ (a T).2 i = 0} : ℝ) /
      Nat.card (Rows I K ≃ₗ[K] Rows I K) = missFraction (residualForm C D) S := by
  let e := residualPairs C D
  let miss (p : UnitPair K (Rows I K)) :=
    ∀ i ∈ S, (e p).val.1 i = 0 ∨ (e p).val.2 i = 0
  change (Nat.card {T : Rows I K ≃ₗ[K] Rows I K // miss (firstPair s T)} : ℝ) /
    Nat.card (Rows I K ≃ₗ[K] Rows I K) = _
  rw [pair_law s miss]
  let u : {p : UnitPair K (Rows I K) // miss p} ≃ Miss (residualForm C D) S :=
    { toFun := fun p => ⟨(e p.val).val,(e p.val).property,p.property⟩
      invFun := fun p => ⟨e.symm ⟨p.val,p.property.1⟩, by
        change ∀ i ∈ S, (e (e.symm ⟨p.val,p.property.1⟩)).val.1 i = 0 ∨
          (e (e.symm ⟨p.val,p.property.1⟩)).val.2 i = 0
        rw [e.apply_symm_apply]
        exact p.property.2⟩
      left_inv := fun p => Subtype.ext (e.symm_apply_apply p.val)
      right_inv := fun p => Subtype.ext (congrArg Subtype.val
        (e.apply_symm_apply ⟨p.val,p.property.1⟩)) }
  rw [Nat.card_congr u,Nat.card_congr e,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  rfl

theorem residual_miss_ceiling [Nonempty I] (s : UnitPair K (Rows I K))
    (C D : Rows I K ≃ₗ[K] Rows I K) (S : Finset I) :
    let a (T : Rows I K ≃ₗ[K] Rows I K) := (residualPairs C D (firstPair s T)).val
    (Nat.card {T : Rows I K ≃ₗ[K] Rows I K //
        ∀ i ∈ S, (a T).1 i = 0 ∨ (a T).2 i = 0} : ℝ) /
      Nat.card (Rows I K ≃ₗ[K] Rows I K) ≤ missCeiling (card K) (card I) S.card := by
  rw [residual_miss_fraction]
  have h0 : residualForm C D 0 = 0 := by
    ext b
    simp [residualForm,rowFunctional]
  have h := subset_probability (residualForm C D) h0 (residualForm_nonzero C D) S
  refine le_min (h.1.trans h.2) ?_
  split_ifs with hS
  · have he : S = Finset.univ := Finset.eq_univ_of_card hS
    subst S
    simpa only [ordinaryMiss,mul_comm] using full_probability (residualForm C D) h0 (residualForm_nonzero C D)
  · exact h.1.trans h.2

theorem residual_miss_bound [Nonempty I] (s : UnitPair K (Rows I K))
    (C D : Rows I K ≃ₗ[K] Rows I K) (S : Finset I) :
    let a (T : Rows I K ≃ₗ[K] Rows I K) := (residualPairs C D (firstPair s T)).val
    (Nat.card {T : Rows I K ≃ₗ[K] Rows I K //
        ∀ i ∈ S, (a T).1 i = 0 ∨ (a T).2 i = 0} : ℝ) /
      Nat.card (Rows I K ≃ₗ[K] Rows I K) ≤ rho (card K)^S.card := by
  exact (residual_miss_ceiling s C D S).trans (missCeiling_le_power _ _ _)

end BasisExchange.RB
