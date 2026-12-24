import SmoothEntropyRelease.ExactOverlap
import SmoothEntropyRelease.FiberSums

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

variable {Seed Label : Type*} [Fintype Seed] [Fintype Label] [DecidableEq Label]

def fiberCount (C : Seed → Label) (x : Label) : ℕ :=
  ((univ : Finset Seed).filter fun z => C z = x).card

/-- Counts of sampler fibers add to the full number of seeds. -/
theorem total_fiber_counts (C : Seed → Label) :
    (∑ x, fiberCount C x) = Fintype.card Seed := by
  classical
  simp only [fiberCount, card_filter]
  rw [sum_comm]
  simp

/-- Each accepted configuration consists of an output exceeding the
fiber threshold and i ordered matching seeds. The empty tuple is
allowed and counted once even for an empty fiber. -/
abbrev CountConfigurations (C : Seed → Label) (k : ℤ) (i : ℕ) :=
  Σ x : {x : Label // k < (fiberCount C x : ℤ)},
    Fin i → {z : Seed // C z = x.val}

theorem ordered_matching_configurations (C : Seed → Label) (k : ℤ) (i : ℕ) :
    (Fintype.card (CountConfigurations C k i) : ℝ) =
      upperFiberSum (fiberCount C) k i := by
  classical
  have hc (x : Label) : Fintype.card {z : Seed // C z = x} = fiberCount C x := by
    simp [Fintype.card_subtype, fiberCount]
  rw [Fintype.card_sigma]
  simp only [Fintype.card_pi, hc, prod_const, card_univ, Fintype.card_fin, Nat.cast_sum, Nat.cast_pow]
  unfold upperFiberSum
  rw [← sum_filter]
  exact Fintype.sum_subtype _ _ (fun _ => rfl)

end
end SmoothEntropyRelease
