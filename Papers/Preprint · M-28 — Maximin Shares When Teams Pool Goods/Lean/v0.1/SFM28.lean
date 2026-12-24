import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace SFM28
open Finset
variable {G : Type*} [DecidableEq G]

def additiveValue (v : G → ℝ) (pile : Finset G) : ℝ :=
  ∑ g ∈ pile, v g

def IsSplit (left right a b : Finset G) : Prop :=
  a ∪ b = left ∪ right ∧ a ∩ b = left ∩ right

/-- The value of the two piles, counting a shared type twice, is invariant under a split. -/
theorem split_preserves_value (v : G → ℝ) {left right a b : Finset G}
    (split : IsSplit left right a b) :
    additiveValue v a + additiveValue v b = additiveValue v left + additiveValue v right := by
  unfold additiveValue
  calc
    _ = (∑ g ∈ a ∪ b, v g) + (∑ g ∈ a ∩ b, v g) := sum_union_inter.symm
    _ = (∑ g ∈ left ∪ right, v g) + (∑ g ∈ left ∩ right, v g) := by
      rw [split.1, split.2]
    _ = _ := sum_union_inter

theorem every_split_has_an_award_above_average (v : G → ℝ) {left right a b : Finset G}
    (split : IsSplit left right a b) :
    (additiveValue v left + additiveValue v right) / 2 ≤
      max (additiveValue v a) (additiveValue v b) := by
  linarith [split_preserves_value v split, le_max_left (additiveValue v a) (additiveValue v b),
    le_max_right (additiveValue v a) (additiveValue v b)]

/-- Both bounds in the paper hold for the value of any minimizing split. -/
theorem minimizing_split_bounds (v : G → ℝ) {left right a b : Finset G}
    (split : IsSplit left right a b)
    (minimum : ∀ c d, IsSplit left right c d →
      max (additiveValue v a) (additiveValue v b) ≤ max (additiveValue v c) (additiveValue v d)) :
    (additiveValue v left + additiveValue v right) / 2 ≤
      max (additiveValue v a) (additiveValue v b) ∧
    max (additiveValue v a) (additiveValue v b) ≤
      max (additiveValue v left) (additiveValue v right) :=
  ⟨every_split_has_an_award_above_average v split, minimum left right ⟨rfl, rfl⟩⟩

/-- The split minimum exists even when the ambient set of goods is infinite,
because each candidate consists of subsets of the pooled stock. -/
theorem minimizing_split_exists (v : G → ℝ) (left right : Finset G) :
    ∃ a b, IsSplit left right a b ∧
      (∀ c d, IsSplit left right c d →
        max (additiveValue v a) (additiveValue v b) ≤
          max (additiveValue v c) (additiveValue v d)) := by
  classical
  let stock := left ∪ right
  let candidates := (stock.powerset ×ˢ stock.powerset).filter
    (fun p => IsSplit left right p.1 p.2)
  have candidate : ∀ {a b}, IsSplit left right a b → (a, b) ∈ candidates := by
    intro a b valid
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr ?_, mem_powerset.mpr ?_⟩, valid⟩
    · rw [show stock = a ∪ b from valid.1.symm]
      exact subset_union_left
    · rw [show stock = a ∪ b from valid.1.symm]
      exact subset_union_right
  obtain ⟨⟨a, b⟩, belongs, minimum⟩ := exists_min_image candidates
    (fun p => max (additiveValue v p.1) (additiveValue v p.2))
    ⟨(left, right), candidate ⟨rfl, rfl⟩⟩
  exact ⟨a, b, (mem_filter.mp belongs).2, fun c d valid => minimum (c, d) (candidate valid)⟩

/-- Disjoint successful teams can use their local stock simultaneously.
Counts are per good, so duplicate copies at different holders are retained. -/
theorem combine_disjoint_teams {Agent Team : Type*} [DecidableEq Agent]
    (agents : Finset Agent) (teams : Finset Team) (members : Team → Finset Agent)
    (covers : teams.biUnion members = agents)
    (disjoint : (teams : Set Team).PairwiseDisjoint members)
    (demand supply : Agent → G → ℕ)
    (localStock : ∀ t ∈ teams, ∀ g, (∑ i ∈ members t, demand i g) ≤
      ∑ i ∈ members t, supply i g) :
    ∀ g, (∑ i ∈ agents, demand i g) ≤ ∑ i ∈ agents, supply i g := by
  intro g
  rw [← covers, sum_biUnion disjoint, sum_biUnion disjoint]
  exact sum_le_sum fun t ht => localStock t ht g

end SFM28
