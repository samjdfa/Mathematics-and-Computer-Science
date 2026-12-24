import Mathlib

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

abbrev F₂ := ZMod 2

def diagonalAction {d : ℕ} (seed : ℤ → F₂) (x : Fin d → F₂) (i : ℕ) : F₂ :=
  ∑ j, seed ((i : ℤ) - j.val) * x j

/-- Fixing the first nonzero column makes the row equations triangular
in the diagonal bits, even when some preceding rows are omitted. -/
theorem toeplitz_triangular {d : ℕ} (x : Fin d → F₂) (pivot : Fin d)
    (hpivot : x pivot = 1) (hfirst : ∀ j, j < pivot → x j = 0)
    (y : ℕ → F₂) : ∀ ℓ : ℕ, ∃ seed : ℤ → F₂, ∀ i < ℓ, diagonalAction seed x i = y i := by
  intro ℓ
  induction ℓ with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ ℓ ih =>
      obtain ⟨seed, hseed⟩ := ih
      let key : ℤ := (ℓ : ℤ) - pivot.val
      let z := y ℓ - diagonalAction seed x ℓ
      let seed' := Function.update seed key (seed key + z)
      have diff_old (i : ℕ) (hi : i < ℓ) : diagonalAction seed' x i = diagonalAction seed x i := by
        apply sum_congr rfl
        intro j _
        by_cases hlt : j < pivot
        · rw [hfirst j hlt, mul_zero, mul_zero]
        · have hj : pivot.val ≤ j.val := le_of_not_gt hlt
          have hn : (i : ℤ) - j.val ≠ key := by
            dsimp [key]
            omega
          simp [seed', Function.update_of_ne hn]
      have diff_pivot : diagonalAction seed' x ℓ =
          diagonalAction seed x ℓ + z := by
        have point (j : Fin d) :
            seed' ((ℓ : ℤ) - j.val) * x j =
              seed ((ℓ : ℤ) - j.val) * x j + if j = pivot then z else 0 := by
          by_cases hj : j = pivot
          · subst j
            simp [seed', key, hpivot]
          · have hkey : (ℓ : ℤ) - j.val ≠ key := by
              intro he
              apply hj (Fin.ext _)
              dsimp [key] at he
              omega
            simp [seed', Function.update_of_ne hkey, hj]
        unfold diagonalAction
        simp_rw [point, sum_add_distrib]
        simp
      refine ⟨seed', ?_⟩
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | rfl
      · exact (diff_old i hl).trans (hseed i hl)
      · rw [diff_pivot]
        dsimp [z]
        abel

def toeplitzCoeff {d ℓ : ℕ} (i : Fin ℓ) (j : Fin d) : Fin (d + ℓ - 1) :=
  ⟨i.val + (d - 1) - j.val, by have := i.isLt; have := j.isLt; omega⟩

def toeplitz {d ℓ : ℕ} (seed : Fin (d + ℓ - 1) → F₂) (x : Fin d → F₂) (i : Fin ℓ) : F₂ :=
  ∑ j, seed (toeplitzCoeff i j) * x j

/-- A nonzero difference is sent onto the full hash-output space by
the family of d+ℓ-1 diagonal bits. -/
theorem toeplitz_surjective {d ℓ : ℕ} (x : Fin d → F₂) (hx : x ≠ fun _ => 0) :
    Function.Surjective (fun seed : Fin (d + ℓ - 1) → F₂ => toeplitz seed x) := by
  classical
  let nz := (univ : Finset (Fin d)).filter fun j => x j ≠ 0
  have hn : nz.Nonempty := by
    by_contra! h
    apply hx
    funext j
    by_contra hj
    exact h ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  let pivot := nz.min' hn
  have hmem := (mem_filter.mp (min'_mem nz hn)).2
  have hp : x pivot = 1 := by
    have h : ∀ a : F₂, a ≠ 0 → a = 1 := by decide
    exact h _ hmem
  have hfirst (j : Fin d) (hj : j < pivot) : x j = 0 := by
    by_contra hnz
    exact (not_lt_of_ge (min'_le nz j (mem_filter.mpr ⟨mem_univ _, hnz⟩))) hj
  intro y
  let target (i : ℕ) := if hi : i < ℓ then y ⟨i, hi⟩ else 0
  obtain ⟨a, ha⟩ := toeplitz_triangular x pivot hp hfirst target ℓ
  let seed (k : Fin (d + ℓ - 1)) : F₂ := a ((k.val : ℤ) - (d - 1 : ℕ))
  refine ⟨seed, ?_⟩
  funext i
  have hi := ha i.val i.isLt
  simp only [target, dif_pos i.isLt] at hi
  rw [← hi]
  apply sum_congr rfl
  intro j _
  have hkey : ((toeplitzCoeff i j).val : ℤ) - (d - 1 : ℕ) = (i.val : ℤ) - j.val := by
    change ((i.val + (d - 1) - j.val : ℕ) : ℤ) - (d - 1 : ℕ) = _
    rw [Int.ofNat_sub (by have := j.isLt; omega)]
    push_cast
    ring
  rw [show seed (toeplitzCoeff i j) = a ((i.val : ℤ) - j.val) by exact congrArg a hkey]

/-- A surjective linear hash has equal-sized fibers, by translation
with any preimage of the difference of the output labels. -/
theorem equal_linear_fibers {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module F₂ V] [Module F₂ W] [Fintype V] [DecidableEq W]
    (f : V →ₗ[F₂] W) (surj : Function.Surjective f) (a b : W) :
    Fintype.card {x // f x = a} = Fintype.card {x // f x = b} := by
  obtain ⟨u, hu⟩ := surj (b - a)
  let e : {x // f x = a} ≃ {x // f x = b} :=
    { toFun := fun x => ⟨x.val + u, by rw [map_add, x.property, hu]; abel⟩
      invFun := fun x => ⟨x.val - u, by rw [map_sub, x.property, hu]; abel⟩
      left_inv := fun x => Subtype.ext (add_sub_cancel_right x.val u)
      right_inv := fun x => Subtype.ext (sub_add_cancel x.val u) }
  exact Fintype.card_congr e

theorem toeplitz_uniform_fibers {d ℓ : ℕ} (x : Fin d → F₂)
    (hx : x ≠ fun _ => 0) (a b : Fin ℓ → F₂) :
    Fintype.card {seed : Fin (d + ℓ - 1) → F₂ // toeplitz seed x = a} =
    Fintype.card {seed : Fin (d + ℓ - 1) → F₂ // toeplitz seed x = b} := by
  let f : (Fin (d + ℓ - 1) → F₂) →ₗ[F₂] (Fin ℓ → F₂) :=
    { toFun := fun seed => toeplitz seed x
      map_add' := by
        intro u v
        funext i
        simp [toeplitz, add_mul, sum_add_distrib]
      map_smul' := by
        intro c u
        funext i
        simp [toeplitz, ← mul_sum, mul_assoc] }
  exact equal_linear_fibers f (toeplitz_surjective x hx) a b

end SmoothEntropyRelease
