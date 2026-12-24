import RB_RandomBases.Proofs.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Equal fibers for the first row and first inverse-transpose row in
Lemma 2.2, expressed as a vector and a covector. -/
namespace BasisExchange.RB

section PairFibers

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]

structure UnitPair (K W : Type) [Field K] [AddCommGroup W] [Module K W] where
  vector : W
  covector : W →ₗ[K] K
  unit : covector vector = 1

/-- Decompose every vector into the prescribed first vector and the
hyperplane annihilated by its prescribed dual row. -/
def UnitPair.split (p : UnitPair K W) : W ≃ₗ[K] K × LinearMap.ker p.covector where
  toFun w := ⟨p.covector w, ⟨w - p.covector w • p.vector, by
    change p.covector (w - p.covector w • p.vector) = 0
    simp [p.unit]⟩⟩
  invFun v := v.1 • p.vector + v.2.val
  left_inv w := by abel
  right_inv v := by
    have hz : p.covector v.2.val = 0 := v.2.property
    have hc : p.covector (v.1 • p.vector + v.2.val) = v.1 := by simp [hz, p.unit]
    apply Prod.ext hc
    apply Subtype.ext
    change v.1 • p.vector + v.2.val - p.covector (v.1 • p.vector + v.2.val) • p.vector = v.2.val
    rw [hc]
    abel
  map_add' u v := by
    apply Prod.ext (map_add _ _ _)
    apply Subtype.ext
    change u + v - p.covector (u + v) • p.vector =
      (u - p.covector u • p.vector) + (v - p.covector v • p.vector)
    rw [map_add, add_smul]
    abel
  map_smul' c w := by
    apply Prod.ext (map_smul _ _ _)
    apply Subtype.ext
    change c • w - p.covector (c • w) • p.vector = c • (w - p.covector w • p.vector)
    rw [map_smul, smul_sub, smul_smul]
    rfl

theorem UnitPair.split_vector (p : UnitPair K W) : p.split p.vector = (1, 0) := by
  apply Prod.ext p.unit
  apply Subtype.ext
  change p.vector - p.covector p.vector • p.vector = 0
  simp [p.unit]

/-- Linear basis changes that send the chosen first vector to the target
and send the chosen first covector by the inverse dual action. -/
def PairFiber (source target : UnitPair K W) :=
  {T : W ≃ₗ[K] W // T source.vector = target.vector ∧
    ∀ w, target.covector (T w) = source.covector w}

/-- Any equivalence of the two annihilator hyperplanes extends to a map
between the normalized pairs. -/
def extendPair (p q : UnitPair K W)
    (e : LinearMap.ker p.covector ≃ₗ[K] LinearMap.ker q.covector) : PairFiber p q := by
  let T := (p.split.trans ((LinearEquiv.refl K K).prodCongr e)).trans q.split.symm
  refine ⟨T, ?_, ?_⟩
  · apply q.split.injective
    change q.split (q.split.symm ((LinearEquiv.refl K K).prodCongr e (p.split p.vector))) =
      q.split q.vector
    rw [q.split.apply_symm_apply, p.split_vector, q.split_vector]
    simp
  · intro w
    have ht := q.split.apply_symm_apply ((LinearEquiv.refl K K).prodCongr e (p.split w))
    exact congrArg Prod.fst ht

/-- Composition by a map of normalized pairs bijects the corresponding
fibers. The inverse composes by its inverse. -/
def pairFiberEquiv (s p q : UnitPair K W) (u : PairFiber p q) :
    PairFiber s p ≃ PairFiber s q where
  toFun T := ⟨T.val.trans u.val, by
    exact ⟨by change u.val (T.val s.vector) = q.vector; rw [T.property.1, u.property.1],
      fun w => (u.property.2 (T.val w)).trans (T.property.2 w)⟩⟩
  invFun T := ⟨T.val.trans u.val.symm, by
    constructor
    · change u.val.symm (T.val s.vector) = p.vector
      rw [T.property.1, ← u.property.1, u.val.symm_apply_apply]
    · intro w
      have hh := u.property.2 (u.val.symm (T.val w))
      rw [u.val.apply_symm_apply] at hh
      exact hh.symm.trans (T.property.2 w)⟩
  left_inv T := by
    apply Subtype.ext
    ext w
    exact u.val.symm_apply_apply (T.val w)
  right_inv T := by
    apply Subtype.ext
    ext w
    exact u.val.apply_symm_apply (T.val w)

variable [FiniteDimensional K W]

theorem UnitPair.finrank_ker_eq (p q : UnitPair K W) :
    Module.finrank K (LinearMap.ker p.covector) =
      Module.finrank K (LinearMap.ker q.covector) := by
  have hp := p.split.finrank_eq
  have hq := q.split.finrank_eq
  rw [Module.finrank_prod] at hp hq
  omega

/-- The probability model on completions projects uniformly onto all
normalized pairs: these are the equal-cardinality fibers. -/
theorem card_pairFiber (s p q : UnitPair K W) :
    Nat.card (PairFiber s p) = Nat.card (PairFiber s q) := by
  let e := LinearEquiv.ofFinrankEq (p.finrank_ker_eq q)
  exact Nat.card_congr (pairFiberEquiv s p q (extendPair p q e))

theorem pairFiber_nonempty (s p : UnitPair K W) : Nonempty (PairFiber s p) := by
  let e := LinearEquiv.ofFinrankEq (s.finrank_ker_eq p)
  exact ⟨extendPair s p e⟩

end PairFibers
end BasisExchange.RB
