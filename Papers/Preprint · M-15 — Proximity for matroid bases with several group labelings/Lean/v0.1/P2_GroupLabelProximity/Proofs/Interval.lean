import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-! P2, Lemma 2.1. The proof uses a finite encoding of prefix values in ℚ instead
of choosing characters of the groups. No finiteness assumption on the groups. -/
namespace BasisExchange.P2
open Finset
variable {ι : Type} {G : ι → Type} {n : ℕ}

private noncomputable def code {α : Type} (p : Fin n → α) (x : α) : ℚ := by
  classical
  exact if h : ∃ t, p t = x then ((h.choose.val + 1 : ℕ) : ℚ) else 0

private theorem code_eq {α : Type} (p : Fin n → α) (x : α) (j : Fin n)
    (h : code p x = code p (p j)) : x = p j := by
  classical
  have hj : ∃ t, p t = p j := ⟨j,rfl⟩
  unfold code at h
  rw [dif_pos hj] at h
  split at h
  next hx =>
    have h' := Nat.cast_inj.mp h
    have he : hx.choose = hj.choose := Fin.ext (Nat.succ.inj h')
    exact hx.choose_spec.symm.trans ((congrArg p he).trans hj.choose_spec)
  next =>
    exact False.elim ((Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) h.symm)

/-- Directed separation bound. Every diagonal pair avoids equality in every
coordinate. Every entry strictly above the diagonal has an equal coordinate. -/
theorem separation_bound (s : Finset ι) (x y : Fin n → (i : ι) → G i)
    (diag : ∀ a i, i ∈ s → x a i ≠ y a i)
    (cover : ∀ a b, a < b → ∃ i ∈ s, x a i = y b i) :
    n ≤ 2 ^ s.card := by
  classical
  let f (a : Fin n) (i : ι) := code (fun b => y b i) (x a i)
  let g (b : Fin n) (i : ι) := -code (fun j => y j i) (y b i)
  let L : Matrix (Fin n) (↥s.powerset) ℚ :=
    Matrix.of fun a t => ∏ i ∈ t.val, f a i
  let R : Matrix (↥s.powerset) (Fin n) ℚ :=
    Matrix.of fun t b => ∏ i ∈ s \ t.val, g b i
  have entry (a b) : (L * R) a b = ∏ i ∈ s, (f a i + g b i) := by
    rw [Matrix.mul_apply, prod_add, Finset.univ_eq_attach]
    exact Finset.sum_attach _ (fun t => (∏ i ∈ t, f a i) * ∏ i ∈ s \ t, g b i)
  have tri : (L * R).BlockTriangular OrderDual.toDual := by
    intro a b hab
    obtain ⟨i, hi, he⟩ := cover a b hab
    rw [entry]
    apply prod_eq_zero hi
    simp [f,g,he]
  have hu : IsUnit (L * R) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
        Matrix.det_of_lowerTriangular _ tri, prod_ne_zero_iff]
    intro a _
    rw [entry, prod_ne_zero_iff]
    intro i hi
    change code (fun b => y b i) (x a i) + -code (fun b => y b i) (y a i) ≠ 0
    rw [← sub_eq_add_neg, sub_ne_zero]
    exact fun h => diag a i hi (code_eq (fun b => y b i) _ a h)
  have bound := le_trans (Matrix.rank_mul_le_left L R) (Matrix.rank_le_card_width L)
  rw [Matrix.rank_of_isUnit _ hu] at bound
  simpa using bound

variable [∀ i, AddCommGroup (G i)]

/-- Any list of 2^k group increments has a nonempty interval that
simultaneously avoids all k nonzero prescribed changes. Indices start at 0. -/
theorem interval (s : Finset ι) (g : ℕ → (i : ι) → G i) (h : (i : ι) → G i)
    (hne : ∀ i ∈ s, h i ≠ 0) :
    ∃ u v : ℕ, u < v ∧ v ≤ 2 ^ s.card ∧
      ∀ i ∈ s, (∑ j ∈ Ico u v, g j i) ≠ h i := by
  classical
  let m := 2 ^ s.card
  let p (v : Fin (m+1)) (i : ι) := ∑ j ∈ range v.val, g j i
  by_contra fail
  have diag (a : Fin (m+1)) (i : ι) (hi : i ∈ s) : h i + p a i ≠ p a i := by
    simpa using hne i hi
  have cov (a b : Fin (m+1)) (hab : a < b) : ∃ i ∈ s, h i + p a i = p b i := by
    by_contra no
    apply fail
    refine ⟨a.val,b.val,hab,Nat.lt_succ_iff.mp b.isLt,?_⟩
    intro i hi eq
    rw [sum_Ico_eq_sub _ (Nat.le_of_lt hab)] at eq
    exact no ⟨i,hi,(sub_eq_iff_eq_add.mp eq).symm⟩
  exact Nat.not_succ_le_self m (separation_bound s (fun a i => h i + p a i) p diag cov)

end BasisExchange.P2

