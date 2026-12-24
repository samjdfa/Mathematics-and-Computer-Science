import EqualBOrientations.Conditioned

namespace EqualBOrientations

open scoped BigOperators

section OppositeJoins

variable {Q A : Type*} [Fintype Q] [LinearOrder Q] [CommSemiring A]

theorem comparisonWeight_transpose (y z : A) (c d : Q) :
    comparisonWeight y z d c = comparisonWeight z y c d := by
  rcases lt_trichotomy c d with h | rfl | h
  · simp [comparisonWeight, h, h.not_gt]
  · simp [comparisonWeight]
  · simp [comparisonWeight, h, h.not_gt]

/-- The two factors from the receiving and sending halves in eq:join.
The weights follow the source and sink roles after reversal. -/
def receiving (y z : A) (u v : Q → A) (s t : Q) : A :=
  conditionedSum (comparisonWeight y z) u u v s t

def sending (y z : A) (u v : Q → A) (s t : Q) : A :=
  conditionedSum (fun c d => comparisonWeight y z d c) v v u s t

/-- The conditional expansion of the separated-color sum of H and its
reverse after interchanging the halves. -/
theorem opposite_join_equality (y z : A) (u v : Q → A) :
    (∑ p : (Q × Q) × (Q × Q),
      receiving y z u v p.1.1 p.1.2 * sending y z u v p.2.1 p.2.2 *
      comparisonWeight y z p.2.1 p.1.1 * comparisonWeight y z p.2.2 p.1.2 *
      comparisonWeight y z p.2.2 p.1.1) =
    (∑ p : (Q × Q) × (Q × Q),
      receiving y z u v p.1.1 p.1.2 * sending y z u v p.2.1 p.2.2 *
      comparisonWeight y z p.2.1 p.1.1 * comparisonWeight y z p.2.2 p.1.2 *
      comparisonWeight y z p.2.1 p.1.2) := by
  apply threeJoin_partition_eq
  · exact conditioned_comparison_swap y z u u v
  · intro k l
    unfold sending
    simp_rw [comparisonWeight_transpose]
    exact conditioned_comparison_swap z y v v u k l

end OppositeJoins

section OneArc

variable {Q A : Type*} [Fintype Q] [CommSemiring A]

def weakWeight [PartialOrder Q] [DecidableLE Q] (w : A) (c d : Q) : A :=
  if c ≤ d then w else 1

def strictWeight [PartialOrder Q] [DecidableLT Q] (w : A) (c d : Q) : A :=
  if c < d then w else 1

theorem conditioned_weak_swap [PartialOrder Q] [DecidableLE Q] (w : A)
    (U C L : Q → A) {s t : Q} (hst : s ≤ t) :
    conditionedSum (weakWeight w) U C L s t =
      conditionedSum (weakWeight w) U C L t s := by
  classical
  apply conditionedSum_swap _ _ _ _ _ _ (fun c => decide (c ≤ s))
  · intro c d hc hd
    have hc' : c ≤ t := (of_decide_eq_true hc).trans hst
    have hd' : d ≤ t := (of_decide_eq_true hd).trans hst
    simp [weakWeight, hc', hd']
  · intro c d hc hd
    have hc' : ¬ c ≤ s := of_decide_eq_false hc
    have hd' : ¬ d ≤ s := of_decide_eq_false hd
    simp [weakWeight, hc', hd']

theorem conditioned_strict_swap [PartialOrder Q] [DecidableLT Q] (w : A)
    (U C L : Q → A) {s t : Q} (hst : s ≤ t) :
    conditionedSum (strictWeight w) U C L s t =
      conditionedSum (strictWeight w) U C L t s := by
  classical
  apply conditionedSum_swap _ _ _ _ _ _ (fun c => decide (c < s))
  · intro c d hc hd
    have hc' : c < t := (of_decide_eq_true hc).trans_le hst
    have hd' : d < t := (of_decide_eq_true hd).trans_le hst
    simp [strictWeight, hc', hd']
  · intro c d hc hd
    have hc' : ¬ c < s := of_decide_eq_false hc
    have hd' : ¬ d < s := of_decide_eq_false hd
    simp [strictWeight, hc', hd']

def withTerminalArc (M : Q → Q → A) (U C L : Q → A) (forward : Bool) : A :=
  ∑ p : Q × Q, conditionedSum M U C L p.1 p.2 *
    (if forward then M p.1 p.2 else M p.2 p.1)

/-- The two orientations of the extra terminal edge have equal color
sums, with the three independent weight classes retained. -/
theorem reverse_comparison_arc [LinearOrder Q] (y z : A) (U C L : Q → A) :
    withTerminalArc (comparisonWeight y z) U C L true =
      withTerminalArc (comparisonWeight y z) U C L false := by
  unfold withTerminalArc
  simp only [if_true, Bool.false_eq_true, if_false]
  exact oneArc_partition_eq _ _ (fun s t _ => conditioned_comparison_swap y z U C L s t)

theorem reverse_weak_arc [PartialOrder Q] [DecidableLE Q] (w : A) (U C L : Q → A) :
    withTerminalArc (weakWeight w) U C L true = withTerminalArc (weakWeight w) U C L false := by
  classical
  unfold withTerminalArc
  simp only [if_true, Bool.false_eq_true, if_false]
  apply oneArc_partition_eq
  intro s t h
  by_cases hst : s ≤ t
  · exact conditioned_weak_swap w U C L hst
  by_cases hts : t ≤ s
  · exact (conditioned_weak_swap w U C L hts).symm
  · exfalso
    exact h (by simp [weakWeight, hst, hts])

theorem reverse_strict_arc [PartialOrder Q] [DecidableLT Q] (w : A) (U C L : Q → A) :
    withTerminalArc (strictWeight w) U C L true = withTerminalArc (strictWeight w) U C L false := by
  classical
  unfold withTerminalArc
  simp only [if_true, Bool.false_eq_true, if_false]
  apply oneArc_partition_eq
  intro s t h
  by_cases hst : s < t
  · exact conditioned_strict_swap w U C L hst.le
  by_cases hts : t < s
  · exact (conditioned_strict_swap w U C L hts.le).symm
  · exfalso
    exact h (by simp [strictWeight, hst, hts])

end OneArc
end EqualBOrientations
