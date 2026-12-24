import Mathlib

namespace QuantumPath

abbrev Site (N : ℕ) := Fin (N + 1)

def separation {N : ℕ} (u v : Site N) : ℤ :=
  |(u.val : ℤ) - (v.val : ℤ)|

theorem separation_triangle {N : ℕ} (u v w : Site N) :
    separation u w ≤ separation u v + separation v w := by
  unfold separation
  convert abs_add_le ((u.val : ℤ) - (v.val : ℤ)) ((v.val : ℤ) - (w.val : ℤ))
    using 1 <;> ring

/-- Dimensionless generator in `eq:H`, with open endpoints. -/
noncomputable def generator (N : ℕ) : Matrix (Site N) (Site N) ℂ :=
  fun u v => if separation u v = 1 then 1 / 2 else 0

/-- A nonzero term of order k in the exponential needs at least as many
edge traversals as the separation of its two sites. -/
theorem generator_pow_entry_zero (N k : ℕ) (u v : Site N)
    (tooFar : (k : ℤ) < separation u v) : (generator N ^ k) u v = 0 := by
  classical
  induction k generalizing u v with
  | zero =>
    have ne : u ≠ v := by
      intro eq
      subst v
      simp [separation] at tooFar
    simp [Matrix.one_apply, ne]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro w _
    by_cases edge : separation u w = 1
    · have triangle := separation_triangle u w v
      have far : (k : ℤ) < separation w v := by omega
      rw [ih w v far, mul_zero]
    · simp [generator, edge]

end QuantumPath
