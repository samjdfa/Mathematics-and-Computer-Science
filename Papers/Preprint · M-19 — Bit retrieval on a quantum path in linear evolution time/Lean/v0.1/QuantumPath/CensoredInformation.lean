import QuantumPath.MemoryTime

namespace QuantumPath

open scoped BigOperators
open Classical

/-- Censor a transcript at first exposure and answer a fair bit on
that event. The formula uses the unconditional exposure probability. -/
theorem censored_error {Ω : Type} [Fintype Ω] (p : Ω → ℝ)
    (error exposed : Ω → Prop) (δ η : ℝ) (positive : ∀ ω, 0 ≤ p ω)
    (realError : (∑ ω, if error ω then p ω else 0) ≤ δ)
    (reach : (∑ ω, if exposed ω then p ω else 0) ≤ η) :
    (∑ ω, if exposed ω then p ω / 2 else if error ω then p ω else 0) ≤ δ + η / 2 := by
  calc
    _ = (∑ ω, if error ω ∧ ¬ exposed ω then p ω else 0) +
        (∑ ω, if exposed ω then p ω else 0) / 2 := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases h : exposed ω <;> by_cases e : error ω <;> simp [h, e]
    _ ≤ _ := add_le_add
      ((Finset.sum_le_sum fun ω _ => by
        by_cases h : exposed ω <;> by_cases e : error ω <;> simp [h, e, positive ω]).trans realError)
      (div_le_div_of_nonneg_right reach (by norm_num))

/-- A fair-bit decision tree: each node state is the equal mixture of
the states at its two children. The entropy calculation below needs no
inequality for the entropy function. -/
def averageState {Q : Type} (mix : Q → Q → Q) (leaf : List Bool → Q) :
    Nat → List Bool → Q
  | 0, history => leaf history
  | n + 1, history => mix (averageState mix leaf n (false :: history))
                          (averageState mix leaf n (true :: history))

def fairMean (f : List Bool → ℝ) : Nat → List Bool → ℝ
  | 0, history => f history
  | n + 1, history => (fairMean f n (false :: history) + fairMean f n (true :: history)) / 2

def holevoTree {Q : Type} (mix : Q → Q → Q) (entropy : Q → ℝ) (leaf : List Bool → Q)
    (n : Nat) (history : List Bool) : ℝ :=
  entropy (averageState mix leaf n history) - fairMean (fun y => entropy (leaf y)) n history

def nodeGap {Q : Type} (mix : Q → Q → Q) (entropy : Q → ℝ) (left right : Q) : ℝ :=
  entropy (mix left right) - (entropy left + entropy right) / 2

theorem holevo_tree_step {Q : Type} (mix : Q → Q → Q) (entropy : Q → ℝ) (leaf : List Bool → Q)
    (n : Nat) (history : List Bool) :
    holevoTree mix entropy leaf (n + 1) history =
      nodeGap mix entropy (averageState mix leaf n (false :: history))
        (averageState mix leaf n (true :: history)) +
      (holevoTree mix entropy leaf n (false :: history) +
        holevoTree mix entropy leaf n (true :: history)) / 2 := by
  simp only [holevoTree, averageState, fairMean, nodeGap]
  ring

def gapTotal {Q : Type} (mix : Q → Q → Q) (entropy : Q → ℝ) (leaf : List Bool → Q) :
    Nat → List Bool → ℝ
  | 0, _ => 0
  | n + 1, history =>
    nodeGap mix entropy (averageState mix leaf n (false :: history))
      (averageState mix leaf n (true :: history)) +
      (gapTotal mix entropy leaf n (false :: history) +
        gapTotal mix entropy leaf n (true :: history)) / 2

/-- The fair-prefix conditional information chain in (eq:entropy).
This identifies the algebraic chain exactly; data processing is needed
separately for each conditional bit. -/
theorem holevo_tree_chain {Q : Type} (mix : Q → Q → Q) (entropy : Q → ℝ)
    (leaf : List Bool → Q) (n : Nat) (history : List Bool) :
    holevoTree mix entropy leaf n history = gapTotal mix entropy leaf n history := by
  induction n generalizing history with
  | zero => simp [holevoTree, averageState, fairMean, gapTotal]
  | succ n ih => rw [holevo_tree_step, gapTotal, ih, ih]

/-- The entropy of the average state minus the nonnegative average
encoded-state entropy is at most the memory budget. -/
theorem holevo_tree_upper {Q : Type} (mix : Q → Q → Q) (entropy : Q → ℝ)
    (leaf : List Bool → Q) (n : Nat) (history : List Bool) (s : ℝ)
    (nonnegative : ∀ x, 0 ≤ entropy (leaf x))
    (dimension : entropy (averageState mix leaf n history) ≤ s) :
    holevoTree mix entropy leaf n history ≤ s := by
  have mean_nonneg (k : Nat) (h : List Bool) : 0 ≤ fairMean (fun y => entropy (leaf y)) k h := by
    induction k generalizing h with
    | zero => exact nonnegative h
    | succ k ih =>
      rw [fairMean]
      exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)
  unfold holevoTree
  linarith only [mean_nonneg n history, dimension]

/-- An explicit fair-bit conditional lower bound at every node gives
the sum lower bound for the encoded prefix. This version applies when
the conditional errors are uniformly bounded. -/
theorem holevo_tree_uniform_lower {Q : Type} (mix : Q → Q → Q) (entropy : Q → ℝ)
    (leaf : List Bool → Q) (cost : ℝ)
    (local : ∀ n h, cost ≤ nodeGap mix entropy (averageState mix leaf n (false :: h))
      (averageState mix leaf n (true :: h))) (n : Nat) (history : List Bool) :
    (n : ℝ) * cost ≤ holevoTree mix entropy leaf n history := by
  rw [holevo_tree_chain]
  induction n generalizing history with
  | zero => simp [gapTotal]
  | succ n ih =>
    rw [gapTotal, Nat.cast_succ]
    nlinarith only [local n history, ih (false :: history), ih (true :: history)]

end QuantumPath
