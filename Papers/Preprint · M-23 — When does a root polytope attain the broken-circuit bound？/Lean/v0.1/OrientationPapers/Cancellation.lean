import OrientationPapers.BrokenCircuit
import OrientationPapers.Enumerate
import OrientationPapers.Reciprocity

namespace Papers.BrokenCircuit

open Classical
open Papers.Layers (total total_add total_neg isum_perm)

noncomputable def masks (n : Nat) : Enumeration (Mask n) :=
  functionEnum ⟨[false, true], by simp, by intro b; cases b <;> simp⟩ n

/-- In a signed sum with span-dependent weights, all masks admitting a
toggle cancel. This works coefficient by coefficient for the rank weights
and for the restriction to spans satisfying the boundary condition. -/
theorem sum_over_fixed_masks (b : Fin n → Vector d) (weight : Mask n → Int)
    (invariant : ∀ s t, (∀ x, Span b s x ↔ Span b t x) → weight s = weight t) :
    let labels := (finEnum n).items
    let signed := fun s => sign s labels * weight s
    total (masks n).items signed =
      total (masks n).items (fun s => if cancel b s = s then signed s else 0) := by
  classical
  dsimp only
  let labels := (finEnum n).items
  let signed := fun s => sign s labels * weight s
  let fixed := fun s => if cancel b s = s then signed s else 0
  let moved := fun s => if cancel b s = s then 0 else signed s
  change total (masks n).items signed = total (masks n).items fixed
  have paired : ∀ s, moved s = -moved (cancel b s) := by
    intro s
    by_cases h : ∃ i, IsPivot b s i
    · obtain ⟨i, hi⟩ := h
      have ne : cancel b s ≠ s := by
        rw [cancel_eq_toggle hi]
        exact toggle_ne s i
      have ne' : cancel b (cancel b s) ≠ cancel b s := by
        rw [cancel_twice]
        exact Ne.symm ne
      have hsign := cancel_reverses_sign hi labels (finEnum n).unique ((finEnum n).full i)
      have hw : weight (cancel b s) = weight s :=
        invariant _ _ (cancel_preserves_span b s)
      simp [moved, signed, ne, ne', hsign, hw, Int.neg_mul]
    · have eq : cancel b s = s := by simp [cancel, h]
      simp [moved, eq]
  have permutation := (masks n).weights (cancel b) (cancel b) (cancel_twice b)
    moved (fun s => -moved s) paired
  have zero : total (masks n).items moved = 0 := by
    have eq : total (masks n).items moved = total (masks n).items (fun s => -moved s) :=
      isum_perm permutation
    rw [total_neg] at eq
    omega
  have split : signed = fun s => fixed s + moved s := by
    funext s
    by_cases h : cancel b s = s <;> simp [fixed, moved, h]
  rw [split, total_add, zero, Int.add_zero]

end Papers.BrokenCircuit
