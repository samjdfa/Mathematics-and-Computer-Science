import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Matrix.Basic

/-! Algebraic components of §§5–6, over an arbitrary field. -/
namespace BasisExchange.P1.FieldSteps
open scoped BigOperators
open Finset
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype I]

/-- §5 annihilator containment: if the terms outside L vanish on w,
the identity expresses w in the given output span P. -/
theorem annihilator_containment (u : I → V) (v : I → V →ₗ[K] K)
    (id : ∀ w : V, ∑ i, v i w • u i = w)
    (L : Finset I) (P : Submodule K V) (hu : ∀ i ∈ L, u i ∈ P)
    (w : V) (hv : ∀ i ∉ L, v i w = 0) : w ∈ P := by
  classical
  rw [← id w]
  apply P.sum_mem
  intro i _
  by_cases hi : i ∈ L
  · exact P.smul_mem _ (hu i hi)
  · rw [hv i hi,zero_smul]; exact P.zero_mem

/-- §5, global trace obstruction: if every individual outer product has
zero diagonal sum, the size of the identity vanishes in the field. -/
theorem trace_cast_zero {n : Nat} (u v : I → Fin n → K)
    (id : ∀ a b, ∑ i, u i a * v i b = if a = b then 1 else 0)
    (tr : ∀ i, ∑ j : Fin n, u i j * v i j = 0) : (n : K) = 0 := by
  calc
    (n : K) = ∑ j : Fin n, (1 : K) := by simp
    _ = ∑ j : Fin n, ∑ i, u i j * v i j := by
      apply Finset.sum_congr rfl
      intro j _
      simpa using (id j j).symm
    _ = ∑ i, ∑ j : Fin n, u i j * v i j := Finset.sum_comm
    _ = 0 := by simp [tr]

/-- §6 coordinate blocks (a,L,b,R), with n=p-1. -/
@[ext] structure Block (K : Type) (n : Nat) where
  a : K
  L : Fin n → K
  b : K
  R : Fin n → K

variable {n : Nat}
def P (w : Block K n) : Prop :=
  (∀ j, w.L j = w.a) ∧ w.b = w.a + ∑ j, w.R j

def h (w : Block K n) : K := w.a + ∑ j, w.L j
def rho (w : Block K n) : K := ∑ j, w.R j
def c (w : Block K n) : K := w.a - w.b + rho w
def t (w : Block K n) : K := h w + w.b - rho w

def Eproj (w : Block K n) : Block K n :=
  ⟨t w,fun _ => t w,t w + rho w,w.R⟩
def Fproj (w : Block K n) : Block K n :=
  ⟨w.b - rho w,fun _ => w.b - rho w,w.b + c w,fun j => w.R j - c w⟩

theorem Eproj_image (w : Block K n) : P (Eproj w) := by
  exact ⟨fun _ => rfl,rfl⟩

theorem Fproj_image (hn : (n : K) = -1) (w : Block K n) : P (Fproj w) := by
  refine ⟨fun _ => rfl,?_⟩
  change w.b + c w = w.b - rho w + ∑ j : Fin n, (w.R j - c w)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul, hn]
  unfold rho
  ring

theorem h_zero_on_P (hn : (n : K) = -1) {w : Block K n} (hw : P w) : h w = 0 := by
  unfold h
  simp [hw.1, nsmul_eq_mul, hn]

theorem c_zero_on_P {w : Block K n} (hw : P w) : c w = 0 := by
  unfold c rho
  rw [hw.2]
  ring

theorem Eproj_fixes_P (hn : (n : K) = -1) {w : Block K n} (hw : P w) : Eproj w = w := by
  have ht : t w = w.a := by rw [t,h_zero_on_P hn hw,zero_add,hw.2]; unfold rho; ring
  ext j <;> simp [Eproj,ht,hw.1,hw.2,rho]

theorem Fproj_fixes_P {w : Block K n} (hw : P w) : Fproj w = w := by
  have ha : w.b - rho w = w.a := by rw [hw.2]; unfold rho; ring
  have hc := c_zero_on_P hw
  ext j <;> simp [Fproj,ha,hc,hw.1]

theorem Eproj_idempotent (hn : (n : K) = -1) (w : Block K n) : Eproj (Eproj w) = Eproj w :=
  Eproj_fixes_P hn (Eproj_image w)
theorem Fproj_idempotent (hn : (n : K) = -1) (w : Block K n) : Fproj (Fproj w) = Fproj w :=
  Fproj_fixes_P (Fproj_image hn w)

/-- The two remaining outer-product terms of §6, coordinate by coordinate. -/
theorem difference_formula (w : Block K n) :
    (Eproj w).a - (Fproj w).a = h w ∧
    (∀ j, (Eproj w).L j - (Fproj w).L j = h w) ∧
    (Eproj w).b - (Fproj w).b = h w - c w ∧
    (∀ j, (Eproj w).R j - (Fproj w).R j = c w) := by
  unfold Eproj Fproj t
  refine ⟨?_,?_,?_,?_⟩
  · ring
  · intro j; ring
  · ring
  · intro j; ring
end BasisExchange.P1.FieldSteps
