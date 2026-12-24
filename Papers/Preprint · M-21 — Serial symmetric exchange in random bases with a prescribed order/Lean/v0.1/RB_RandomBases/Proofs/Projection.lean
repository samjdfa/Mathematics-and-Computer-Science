import RB_RandomBases.Proofs.Miss
import Mathlib.Tactic.Abel

/-! Block elimination and the free-coordinate isomorphism in Lemma 2.1. -/
namespace BasisExchange.RB

section Projection

variable {K X Y Z U : Type} [Field K]
variable [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
variable [AddCommGroup Z] [Module K Z] [AddCommGroup U] [Module K U]

/-- The kernel of the bottom-row equations, written in free and protected
coordinates. The map on the protected coordinates is invertible. -/
def bottomKernel (A : Y →ₗ[K] U) (B : Z ≃ₗ[K] U) : Submodule K (Y × Z) :=
  LinearMap.ker (A.comp (LinearMap.fst K Y Z) + B.toLinearMap.comp (LinearMap.snd K Y Z))

/-- Restricting to free coordinates is invertible on the bottom kernel. -/
def restrictFree (A : Y →ₗ[K] U) (B : Z ≃ₗ[K] U) :
    bottomKernel A B ≃ₗ[K] Y where
  toFun z := z.val.1
  invFun y := ⟨(y, -B.symm (A y)), by
    change A y + B (-B.symm (A y)) = 0
    simp⟩
  left_inv z := by
    apply Subtype.ext
    change (z.val.1, -B.symm (A z.val.1)) = z.val
    refine Prod.ext rfl ?_
    have hz : A z.val.1 + B z.val.2 = 0 := z.property
    apply B.injective
    rw [map_neg, B.apply_symm_apply]
    calc
      -A z.val.1 = -A z.val.1 + (A z.val.1 + B z.val.2) := by rw [hz, add_zero]
      _ = B z.val.2 := by abel
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {W : Type} [AddCommGroup W] [Module K W]

/-- Eliminate the chosen coordinates of a combination of middle rows.
The top-row synthesis map uses the chosen coordinates as its parameters. -/
def residual (top : X →ₗ[K] X × (Y × Z)) (middle : W →ₗ[K] X × (Y × Z)) :
    W →ₗ[K] Y × Z :=
  (LinearMap.snd K X (Y × Z)).comp middle -
    ((LinearMap.snd K X (Y × Z)).comp top).comp ((LinearMap.fst K X (Y × Z)).comp middle)

theorem residual_mem (A : Y →ₗ[K] U) (B : Z ≃ₗ[K] U)
    (top : X →ₗ[K] X × (Y × Z)) (middle : W →ₗ[K] X × (Y × Z))
    (chosen : X →ₗ[K] U)
    (ht : ∀ x, chosen (top x).1 + A (top x).2.1 + B (top x).2.2 = 0)
    (hm : ∀ w, chosen (middle w).1 + A (middle w).2.1 + B (middle w).2.2 = 0)
    (hp : ∀ x, (top x).1 = x) (w : W) :
    residual top middle w ∈ bottomKernel A B := by
  let x := (middle w).1
  have ht' := ht x
  rw [hp x] at ht'
  have hm' := hm w
  change A ((middle w).2.1 - (top x).2.1) +
    B ((middle w).2.2 - (top x).2.2) = 0
  rw [map_sub, map_sub]
  change chosen x + A (middle w).2.1 + B (middle w).2.2 = 0 at hm'
  calc
    _ = (chosen x + A (middle w).2.1 + B (middle w).2.2) -
        (chosen x + A (top x).2.1 + B (top x).2.2) := by abel
    _ = 0 := by rw [hm', ht', sub_self]

theorem residual_injective (top : X →ₗ[K] X × (Y × Z))
    (middle : W →ₗ[K] X × (Y × Z))
    (hp : ∀ x, (top x).1 = x)
    (hind : ∀ w x, middle w = top x → w = 0) :
    Function.Injective (residual top middle) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hz
  let x := (middle w).1
  change (middle w).2 - (top x).2 = 0 at hz
  apply hind w x
  exact Prod.ext (hp x).symm (sub_eq_zero.mp hz)

/-- Both the unrevealed rows and the free labels can be indexed in the
same order. Their residual synthesis is an isomorphism onto the kernel. -/
noncomputable def residualBasis [Finite K] {I : Type} [Finite I]
    (A : Rows I K →ₗ[K] U) (B : Z ≃ₗ[K] U)
    (top : X →ₗ[K] X × (Rows I K × Z))
    (middle : Rows I K →ₗ[K] X × (Rows I K × Z))
    (chosen : X →ₗ[K] U)
    (ht : ∀ x, chosen (top x).1 + A (top x).2.1 + B (top x).2.2 = 0)
    (hm : ∀ w, chosen (middle w).1 + A (middle w).2.1 + B (middle w).2.2 = 0)
    (hp : ∀ x, (top x).1 = x)
    (hind : ∀ w x, middle w = top x → w = 0) :
    Rows I K ≃ₗ[K] bottomKernel A B := by
  let r := (residual top middle).codRestrict (bottomKernel A B)
    (residual_mem A B top middle chosen ht hm hp)
  have hr : Function.Injective r := fun _ _ he =>
    residual_injective top middle hp hind (congrArg Subtype.val he)
  let free := restrictFree A B
  have honto : Function.Surjective (free ∘ r) :=
    Finite.injective_iff_surjective.mp (free.injective.comp hr)
  refine LinearEquiv.ofBijective r ⟨hr, ?_⟩
  intro z
  obtain ⟨w, hw⟩ := honto (free z)
  exact ⟨w, free.injective hw⟩

end Projection

section Intersecting

variable {K I J U : Type} [Field K] [AddCommGroup U] [Module K U]

/-- An intersecting kernel supplies a legal pivot for any two nonzero
residual rows in that kernel. -/
def Intersecting (H : Rows I K →ₗ[K] U) : Prop :=
  ∀ a b, H a = 0 → H b = 0 → a ≠ 0 → b ≠ 0 → ∃ j, a j ≠ 0 ∧ b j ≠ 0

/-- Deleting columns preserves the intersecting property. Here `lift`
inserts zeros outside the retained columns. -/
theorem Intersecting.restrict {H : Rows I K →ₗ[K] U} (hh : Intersecting H)
    (j : J → I) (lift : Rows J K →ₗ[K] Rows I K)
    (hkeep : ∀ a k, lift a (j k) = a k)
    (hzero : ∀ a i, i ∉ Set.range j → lift a i = 0) :
    Intersecting (H.comp lift) := by
  intro a b ha hb hna hnb
  have nonzero (v : Rows J K) (hn : v ≠ 0) : lift v ≠ 0 := by
    intro hz
    apply hn
    funext k
    rw [← hkeep v k, hz]
    rfl
  obtain ⟨i, hi, hi'⟩ := hh _ _ ha hb (nonzero a hna) (nonzero b hnb)
  have hir : i ∈ Set.range j := by
    by_contra hn
    exact hi (hzero a i hn)
  obtain ⟨k, rfl⟩ := hir
  exact ⟨k, by simpa only [hkeep] using hi, by simpa only [hkeep] using hi'⟩

end Intersecting

end BasisExchange.RB

namespace BasisExchange.RB

variable {K X Y Z W W' : Type} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z] [AddCommGroup W] [Module K W]
  [AddCommGroup W'] [Module K W']

/-- Elimination commutes with changes in the middle-row combinations. -/
theorem residual_comp (top : X →ₗ[K] X × (Y × Z))
    (middle : W →ₗ[K] X × (Y × Z)) (T : W' →ₗ[K] W) :
    residual top (middle.comp T) = (residual top middle).comp T := by
  ext w <;> rfl

end BasisExchange.RB
