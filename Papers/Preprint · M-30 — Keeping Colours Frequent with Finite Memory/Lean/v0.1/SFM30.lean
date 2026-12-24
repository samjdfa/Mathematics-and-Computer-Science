import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SFM30
open Finset

def mixture {S C : Type*} (offers : Finset S) (weights : S → ℝ)
    (proportion : S → C → ℝ) (colour : C) : ℝ :=
  ∑ offer ∈ offers, weights offer * proportion offer colour

/-- The mixture perturbation bound in the continuity argument for F. -/
theorem mixture_lipschitz {S C : Type*} (offers : Finset S) (weights : S → ℝ)
    (p q : S → C → ℝ) (colour : C) (ε : ℝ)
    (nonneg : ∀ s ∈ offers, 0 ≤ weights s)
    (total : ∑ s ∈ offers, weights s = 1)
    (close : ∀ s ∈ offers, |p s colour - q s colour| ≤ ε) :
    |mixture offers weights p colour - mixture offers weights q colour| ≤ ε := by
  unfold mixture
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ s ∈ offers, |weights s * p s colour - weights s * q s colour| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ offers, weights s * ε := by
      apply sum_le_sum
      intro s hs
      rw [← mul_sub, abs_mul, abs_of_nonneg (nonneg s hs)]
      exact mul_le_mul_of_nonneg_left (close s hs) (nonneg s hs)
    _ = ε := by rw [← sum_mul, total, one_mul]

/-- Deleting a-1 coordinates of a cap-1/a probability vector leaves at
least 1/a mass. This is the quantitative positivity step for uniform offers. -/
theorem mass_after_deleting {C : Type*} [DecidableEq C] (colours deleted : Finset C)
    (subset : deleted ⊆ colours) (a : ℕ) (count : deleted.card + 1 = a)
    (value : C → ℝ) (total : ∑ c ∈ colours, value c = 1)
    (cap : ∀ c ∈ colours, value c ≤ (1 : ℝ) / a) :
    (1 : ℝ) / a ≤ ∑ c ∈ colours \ deleted, value c := by
  have aPos : (0 : ℝ) < a := by
    exact_mod_cast (show 0 < a by omega)
  have removed : (∑ c ∈ deleted, value c) ≤ (deleted.card : ℝ) * (1 / (a : ℝ)) := by
    calc
      _ ≤ ∑ _ ∈ deleted, (1 : ℝ) / a := sum_le_sum (fun c hc => cap c (subset hc))
      _ = _ := by simp [nsmul_eq_mul]
  have part : (∑ c ∈ colours \ deleted, value c) + ∑ c ∈ deleted, value c = 1 := by
    rw [sum_sdiff subset, total]
  have castCount : (deleted.card : ℝ) + 1 = (a : ℝ) := by exact_mod_cast count
  have bound : (deleted.card : ℝ) * (1 / (a : ℝ)) + 1 / (a : ℝ) = 1 := by
    rw [← add_one_mul, castCount, mul_one_div, div_self aPos.ne']
  linarith

def cyclicPrefix {C : Type*} (cycle : List C) (n : ℕ) : List C :=
  (List.replicate (n / cycle.length) cycle).flatten ++ cycle.take (n % cycle.length)

private theorem count_complete_cycles {C : Type*} [BEq C] (cycle : List C) (colour : C)
    (k : ℕ) : ((List.replicate k cycle).flatten).count colour = k * cycle.count colour := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

/-- In a repeated list the discrepancy from the prescribed proportion is
at most one list length, uniformly over all prefix lengths. -/
theorem cyclic_count_discrepancy {C : Type*} [BEq C] (cycle : List C) (colour : C)
    (n : ℕ) (nonempty : 0 < cycle.length) :
    |((cyclicPrefix cycle n).count colour : ℝ) -
        (n : ℝ) * (cycle.count colour : ℝ) / cycle.length| ≤ cycle.length := by
  have lengthPos : (0 : ℝ) < cycle.length := by exact_mod_cast nonempty
  have divmod : (n : ℝ) = (↑(n / cycle.length) : ℝ) * cycle.length + ↑(n % cycle.length) := by
    exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.div_add_mod n cycle.length).symm :
      n = (n / cycle.length) * cycle.length + n % cycle.length)
  have remBound : (((cycle.take (n % cycle.length)).count colour : ℕ) : ℝ) ≤ cycle.length := by
    exact_mod_cast (List.count_le_length.trans (by simp : (cycle.take (n % cycle.length)).length ≤ cycle.length) :
      (cycle.take (n % cycle.length)).count colour ≤ cycle.length)
  have countBound : (cycle.count colour : ℝ) ≤ cycle.length := by
    exact_mod_cast (List.count_le_length : cycle.count colour ≤ cycle.length)
  have fractionBound : (cycle.count colour : ℝ) / cycle.length ≤ 1 :=
    (div_le_one lengthPos).mpr countBound
  have remainderBound : (↑(n % cycle.length) : ℝ) ≤ cycle.length := by
    exact_mod_cast (Nat.mod_lt n nonempty).le
  have productBound : (↑(n % cycle.length) : ℝ) * ((cycle.count colour : ℝ) / cycle.length) ≤
      cycle.length :=
    (mul_le_of_le_one_right (by positivity) fractionBound).trans remainderBound
  have productNonneg : 0 ≤ (↑(n % cycle.length) : ℝ) *
      ((cycle.count colour : ℝ) / cycle.length) := by positivity
  have errorIdentity :
      ((cyclicPrefix cycle n).count colour : ℝ) -
        (n : ℝ) * (cycle.count colour : ℝ) / cycle.length =
      ((cycle.take (n % cycle.length)).count colour : ℝ) -
        (↑(n % cycle.length) : ℝ) * ((cycle.count colour : ℝ) / cycle.length) := by
    simp only [cyclicPrefix, List.count_append, count_complete_cycles, Nat.cast_add, Nat.cast_mul]
    rw [divmod]
    field_simp [lengthPos.ne']
    ring
  rw [errorIdentity, abs_le]
  have remNonneg : (0 : ℝ) ≤ (cycle.take (n % cycle.length)).count colour := by positivity
  exact ⟨by linarith, by linarith⟩

/-- The coordinatewise O(1) error for independent counters, one cyclic list
per offer. The right side does not depend on the numbers of occurrences. -/
theorem all_offers_count_discrepancy {S C : Type*} [BEq C]
    (offers : Finset S) (cycles : S → List C) (occurrences : S → ℕ) (colour : C)
    (nonempty : ∀ s ∈ offers, 0 < (cycles s).length) :
    |(∑ s ∈ offers, ((cyclicPrefix (cycles s) (occurrences s)).count colour : ℝ)) -
      (∑ s ∈ offers, (occurrences s : ℝ) * ((cycles s).count colour : ℝ) / (cycles s).length)|
      ≤ ∑ s ∈ offers, ((cycles s).length : ℝ) := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun s hs => cyclic_count_discrepancy (cycles s) colour
      (occurrences s) (nonempty s hs))

end SFM30
