import P1_PrescribedSubsets.Proofs.ReplayGraph

namespace BasisExchange.P1.BinaryTypes

open Set

variable {E : Type} {X : Set E} [Fintype E] [Fintype X]
  [DecidableEq X] [DecidableEq (Pair X)]

/-- The alternative pool program exposes the reachability test only
once and avoids it entirely for singleton and pair pools. -/
def sharedCompletionPool {m : ℕ} (label : Fin m ↪ Pair X) (T : PoolTables m)
    (S : Finset (Fin m)) : Finset (Pair X) :=
  if supportsOld T S then
    (removeCompletions label (S.map label) (lookupPool T S).decode).map label
  else ∅

theorem sharedCompletionPool_eq {m : ℕ} (label : Fin m ↪ Pair X)
    (T : PoolTables m) (S : Finset (Fin m)) :
    sharedCompletionPool label T S = indexedPoolRun label T S := by
  rfl

end BasisExchange.P1.BinaryTypes
