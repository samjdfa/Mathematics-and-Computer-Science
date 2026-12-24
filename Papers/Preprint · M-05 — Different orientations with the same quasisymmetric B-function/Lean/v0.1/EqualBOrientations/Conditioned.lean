import EqualBOrientations.Frame

namespace EqualBOrientations

open scoped BigOperators

abbrev FrameColoring (Q : Type*) := (FrameSource → Q) × (FrameSink → Q)

def rootColors {Q : Type*} (f : FrameColoring Q) : Fin 4 → Q :=
  fun i => f.1 (.inl i)

def moveColors {Q : Type*} (low : Q → Bool) (f : FrameColoring Q) :
    FrameColoring Q :=
  let r := frameRootPull (low ∘ rootColors f)
  (f.1 ∘ frameSourceMap r, f.2 ∘ frameSinkMap r)

def undoColors {Q : Type*} (low : Q → Bool) (g : FrameColoring Q) :
    FrameColoring Q :=
  let r := swapBits ∘ rootPull (low ∘ rootColors g ∘ swapBits)
  (g.1 ∘ frameSourceMap r, g.2 ∘ frameSinkMap r)

private theorem swapBits_involutive (i : Fin 4) : swapBits (swapBits i) = i := by
  revert i
  decide

private theorem recoverPattern {Q : Type*} (low : Q → Bool) (f : FrameColoring Q) :
    low ∘ rootColors (moveColors low f) ∘ swapBits =
      (low ∘ rootColors f) ∘ rootPull (low ∘ rootColors f) := by
  funext i
  change low (rootColors f (rootPull (low ∘ rootColors f) (swapBits (swapBits i)))) = _
  rw [swapBits_involutive]
  rfl

theorem undoColors_move {Q : Type*} (low : Q → Bool) (f : FrameColoring Q) :
    undoColors low (moveColors low f) = f := by
  let flags := low ∘ rootColors f
  have source (i : FrameSource) :
      frameSourceMap (frameRootPull flags) (frameSourceMap (frameRootPush flags) i) = i :=
    (frameSource_inverse flags).rightInverse_of_surjective (frameSourcePerm flags).surjective i
  have sink (i : FrameSink) :
      frameSinkMap (frameRootPull flags) (frameSinkMap (frameRootPush flags) i) = i :=
    (frameSink_inverse flags).rightInverse_of_surjective (frameSinkPerm flags).surjective i
  unfold undoColors
  rw [recoverPattern]
  apply Prod.ext
  · funext i
    exact congrArg f.1 (source i)
  · funext i
    exact congrArg f.2 (sink i)

noncomputable def colorPerm {Q : Type*} [Fintype Q] (low : Q → Bool) :
    Equiv.Perm (FrameColoring Q) :=
  Equiv.ofBijective (moveColors low)
    (Finite.bijective_of_injective (undoColors_move low).injective)

section Weights

variable {Q A : Type*} [CommSemiring A]

def sourceWeight (U C : Q → A) : FrameSource → Q → A
  | .inl _, c => U c
  | .inr _, c => C c

def frameWeight (M : Q → Q → A) (U C L : Q → A) (f : FrameColoring Q) : A :=
  (∏ i : FrameSource, sourceWeight U C i (f.1 i)) *
    (∏ j : FrameSink, L (f.2 j)) *
    ∏ i : FrameSource, ∏ j : FrameSink, if frameArc i j then M (f.1 i) (f.2 j) else 1

theorem frameWeight_move (M : Q → Q → A) (U C L : Q → A)
    (low : Q → Bool) (f : FrameColoring Q) :
    frameWeight M U C L (moveColors low f) = frameWeight M U C L f := by
  let flags := low ∘ rootColors f
  have hU : (∏ i : FrameSource, sourceWeight U C i ((moveColors low f).1 i)) =
      ∏ i : FrameSource, sourceWeight U C i (f.1 i) := by
    apply Fintype.prod_equiv (frameSourcePerm flags)
    intro i
    rcases i with i | i <;> rfl
  have hL : (∏ j : FrameSink, L ((moveColors low f).2 j)) =
      ∏ j : FrameSink, L (f.2 j) := by
    apply Fintype.prod_equiv (frameSinkPerm flags)
    intro j
    rfl
  have hM : (∏ i : FrameSource, ∏ j : FrameSink,
      if frameArc i j then M ((moveColors low f).1 i) ((moveColors low f).2 j) else 1) =
      ∏ i : FrameSource, ∏ j : FrameSink, if frameArc i j then M (f.1 i) (f.2 j) else 1 := by
    apply Fintype.prod_equiv (frameSourcePerm flags)
    intro i
    apply Fintype.prod_equiv (frameSinkPerm flags)
    intro j
    change (if frameArc i j then
      M (f.1 (frameSourceMap (frameRootPull flags) i))
        (f.2 (frameSinkMap (frameRootPull flags) j)) else 1) =
      (if frameArc (frameSourceMap (frameRootPull flags) i)
          (frameSinkMap (frameRootPull flags) j) then
      M (f.1 (frameSourceMap (frameRootPull flags) i))
        (f.2 (frameSinkMap (frameRootPull flags) j)) else 1)
    rw [frameArc_pull]
  unfold frameWeight
  rw [hU, hL, hM]

def conditionedWeight (M : Q → Q → A) (U C L : Q → A)
    (s t : Q) (f : FrameColoring Q) : A :=
  frameWeight M U C L f * terminalWeight M s t (rootColors f) * L s * L t

/-- The conditioned partition sum on the full 21-vertex gadget. -/
def conditionedSum [Fintype Q] (M : Q → Q → A) (U C L : Q → A) (s t : Q) : A :=
  ∑ f : FrameColoring Q, conditionedWeight M U C L s t f

/-- Lemma swap with independent weights on U, C, and the sinks. -/
theorem conditionedSum_swap [Fintype Q] (M : Q → Q → A) (U C L : Q → A)
    (s t : Q) (low : Q → Bool)
    (ht : ∀ c d, low c = true → low d = true → M c t = M d t)
    (hs : ∀ c d, low c = false → low d = false → M c s = M d s) :
    conditionedSum M U C L s t = conditionedSum M U C L t s := by
  unfold conditionedSum
  apply Fintype.sum_equiv (colorPerm low)
  intro f
  have hT : terminalWeight M t s (rootColors (moveColors low f)) =
      terminalWeight M s t (rootColors f) := by
    change terminalWeight M t s
      ((rootColors f ∘ rootPull (low ∘ rootColors f)) ∘ swapBits) = _
    rw [terminalWeight_swapBits]
    exact terminalWeight_rootPull M s t low (rootColors f) ht hs
  change conditionedWeight M U C L s t f =
    conditionedWeight M U C L t s (moveColors low f)
  unfold conditionedWeight
  rw [frameWeight_move, hT]
  ac_rfl

/-- Strict ascent, tie, and descent arc factors on a linearly ordered palette. -/
def comparisonWeight [LinearOrder Q] (y z : A) (c d : Q) : A :=
  if c < d then y else if d < c then z else 1

theorem conditioned_comparison_swap [Fintype Q] [LinearOrder Q]
    (y z : A) (U C L : Q → A) (s t : Q) :
    conditionedSum (comparisonWeight y z) U C L s t =
      conditionedSum (comparisonWeight y z) U C L t s := by
  have ordered (i j : Q) (hij : i < j) :
      conditionedSum (comparisonWeight y z) U C L i j =
        conditionedSum (comparisonWeight y z) U C L j i := by
    apply conditionedSum_swap _ _ _ _ _ _ (fun c => decide (c ≤ i))
    · intro c d hc hd
      have hc' : c < j := (of_decide_eq_true hc).trans_lt hij
      have hd' : d < j := (of_decide_eq_true hd).trans_lt hij
      simp [comparisonWeight, hc', hd']
    · intro c d hc hd
      have hc' : i < c := lt_of_not_ge (of_decide_eq_false hc)
      have hd' : i < d := lt_of_not_ge (of_decide_eq_false hd)
      simp [comparisonWeight, hc', hd', hc'.not_gt, hd'.not_gt]
  rcases lt_trichotomy s t with h | rfl | h
  · exact ordered s t h
  · rfl
  · exact (ordered t s h).symm

end Weights
end EqualBOrientations
