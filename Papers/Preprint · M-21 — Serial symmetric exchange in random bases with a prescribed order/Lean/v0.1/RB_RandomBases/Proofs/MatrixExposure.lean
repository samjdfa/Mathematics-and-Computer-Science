import RB_RandomBases.Proofs.BottomOrdering
import RB_RandomBases.Proofs.ConditionalMiss

/-! Triangular holding tests and normalized block synthesis in the
row-exposure model. -/
namespace BasisExchange.RB

section Holding

variable {K U X Y : Type} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- Synthesis in a holding with a prescribed leading block and
unchanged coordinate vectors in the complementary positions. -/
def holdingSynthesis (A : U →ₗ[K] X) (B : U →ₗ[K] Y) :
    U × Y →ₗ[K] X × Y :=
  (A.comp (LinearMap.fst K U Y)).prod
    (B.comp (LinearMap.fst K U Y) + LinearMap.snd K U Y)

theorem holdingSynthesis_apply (A : U →ₗ[K] X) (B : U →ₗ[K] Y) (u : U) (y : Y) :
    holdingSynthesis A B (u,y) = (A u,B u+y) := rfl

theorem holdingSynthesis_bijective (A : U →ₗ[K] X) (B : U →ₗ[K] Y) :
    Function.Bijective (holdingSynthesis A B) ↔ Function.Bijective A := by
  constructor
  · rintro ⟨hi,hs⟩
    constructor
    · intro u v h
      have he : holdingSynthesis A B (u,-B u) = holdingSynthesis A B (v,-B v) := by
        simp only [holdingSynthesis_apply,add_neg_cancel,h]
      exact congrArg Prod.fst (hi he)
    · intro x
      obtain ⟨⟨u,y⟩,he⟩ := hs (x,0)
      exact ⟨u,congrArg Prod.fst he⟩
  · rintro ⟨hi,hs⟩
    constructor
    · rintro ⟨u,y⟩ ⟨v,z⟩ he
      have huv := hi (congrArg Prod.fst he)
      subst v
      exact Prod.ext rfl (add_left_cancel (congrArg Prod.snd he))
    · rintro ⟨x,y⟩
      obtain ⟨u,rfl⟩ := hs x
      exact ⟨(u,y-B u),Prod.ext rfl (by change B u + (y-B u) = y; abel)⟩

end Holding

section Exposure

variable {K U T X Z R : Type} [Field K] [Finite K]
  [AddCommGroup U] [Module K U] [AddCommGroup T] [Module K T]
  [AddCommGroup X] [Module K X] [AddCommGroup Z] [Module K Z]
  [AddCommGroup R] [Module K R] {I : Type} [Finite I]

variable (P : U × (Rows I K × T) ≃ₗ[K] X × (Rows I K × Z))

def topSynthesis (pivot : U ≃ₗ[K] X) : X →ₗ[K] X × (Rows I K × Z) :=
  P.toLinearMap.comp ((LinearMap.inl K U (Rows I K × T)).comp pivot.symm.toLinearMap)

def middleSynthesis : Rows I K →ₗ[K] X × (Rows I K × Z) :=
  P.toLinearMap.comp ((LinearMap.inr K U (Rows I K × T)).comp (LinearMap.inl K (Rows I K) T))

theorem topSynthesis_pivot (pivot : U ≃ₗ[K] X)
    (h : ∀ u, (P (u,0,0)).1 = pivot u) (x : X) :
    (topSynthesis P pivot x).1 = x := by
  change (P (pivot.symm x,0,0)).1 = x
  rw [h,pivot.apply_symm_apply]

theorem synthesis_disjoint (pivot : U ≃ₗ[K] X) (w : Rows I K) (x : X)
    (h : middleSynthesis P w = topSynthesis P pivot x) : w = 0 := by
  change P (0,w,0) = P (pivot.symm x,0,0) at h
  exact congrArg (fun z : U × (Rows I K × T) => z.2.1) (P.injective h)

def bottomEquation (L : X →ₗ[K] R) (A : Rows I K →ₗ[K] R) (B : Z ≃ₗ[K] R)
    (p : X × (Rows I K × Z)) : R :=
  L p.1 + A p.2.1 + B p.2.2

/-- Lemma 2.1 for the partitioned basis synthesis. The hypotheses
state the normalized leading minor, the protected minor, and the
annihilation of the two original blocks by the bottom dual rows. -/
noncomputable def partitionedResidualBasis (pivot : U ≃ₗ[K] X)
    (L : X →ₗ[K] R) (A : Rows I K →ₗ[K] R) (B : Z ≃ₗ[K] R)
    (hPivot : ∀ u, (P (u,0,0)).1 = pivot u)
    (hOrthTop : ∀ u, bottomEquation L A B (P (u,0,0)) = 0)
    (hOrthMiddle : ∀ w, bottomEquation L A B (P (0,w,0)) = 0) :
    Rows I K ≃ₗ[K] bottomKernel A B :=
  residualBasis A B (topSynthesis P pivot) (middleSynthesis P) L
    (fun x => hOrthTop (pivot.symm x)) hOrthMiddle
    (topSynthesis_pivot P pivot hPivot) (synthesis_disjoint P pivot)

noncomputable def partitionedFreeRows (pivot : U ≃ₗ[K] X)
    (L : X →ₗ[K] R) (A : Rows I K →ₗ[K] R) (B : Z ≃ₗ[K] R)
    (hPivot : ∀ u, (P (u,0,0)).1 = pivot u)
    (hOrthTop : ∀ u, bottomEquation L A B (P (u,0,0)) = 0)
    (hOrthMiddle : ∀ w, bottomEquation L A B (P (0,w,0)) = 0) :
    Rows I K ≃ₗ[K] Rows I K :=
  (partitionedResidualBasis P pivot L A B hPivot hOrthTop hOrthMiddle).trans (restrictFree A B)

end Exposure
end BasisExchange.RB
