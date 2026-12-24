import EqualBOrientations.TerminalExchange

namespace EqualBOrientations

/-- The order of the pairs is (01,23,02,13,03,12), grouped by matching. -/
def firstRoot : Fin 6 → Fin 4 := ![0, 2, 0, 1, 0, 1]
def secondRoot : Fin 6 → Fin 4 := ![1, 3, 2, 3, 3, 2]
def matching : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]
def matchingPair : Fin 3 → Fin 6 := ![0, 2, 4]

def pairCode (i j : Fin 4) : Fin 6 :=
  if min i j = 0 then
    if max i j = 1 then 0 else if max i j = 2 then 2 else 4
  else if max i j = 2 then 5 else if min i j = 1 then 3 else 1

def pairMap (r : Fin 4 → Fin 4) (p : Fin 6) : Fin 6 :=
  pairCode (r (firstRoot p)) (r (secondRoot p))

def matchingMap (r : Fin 4 → Fin 4) (c : Fin 3) : Fin 3 :=
  matching (pairMap r (matchingPair c))

def swapBits : Fin 4 → Fin 4 := ![0, 2, 1, 3]

def frameRootPull (low : Fin 4 → Bool) : Fin 4 → Fin 4 :=
  rootPull low ∘ swapBits

def frameRootPush (low : Fin 4 → Bool) : Fin 4 → Fin 4 :=
  swapBits ∘ rootPull (low ∘ rootPull low)

abbrev FrameSource := Fin 4 ⊕ Fin 3
abbrev FrameSink := Fin 6 ⊕ Fin 6

/-- Edges of the manuscript's 19-vertex frame. The right summand of the
sink type is the Y family and has the extra cyclic parent. -/
def frameArc : FrameSource → FrameSink → Bool
  | .inl r, .inl p | .inl r, .inr p => decide (r = firstRoot p ∨ r = secondRoot p)
  | .inr c, .inl p => decide (c = matching p)
  | .inr c, .inr p => decide (c = matching p ∨ c = matching p + 1)

def frameSourceMap (r : Fin 4 → Fin 4) : FrameSource → FrameSource :=
  Sum.map r (matchingMap r)

def frameSinkMap (r : Fin 4 → Fin 4) : FrameSink → FrameSink :=
  Sum.map (pairMap r) (pairMap r)

theorem frameSource_inverse (low : Fin 4 → Bool) (x : FrameSource) :
    frameSourceMap (frameRootPush low) (frameSourceMap (frameRootPull low) x) = x := by
  rcases x with x | x
  · revert low x
    decide
  · revert low x
    decide

theorem frameSink_inverse (low : Fin 4 → Bool) (x : FrameSink) :
    frameSinkMap (frameRootPush low) (frameSinkMap (frameRootPull low) x) = x := by
  rcases x with x | x
  · revert low x
    decide
  · revert low x
    decide

theorem frameArc_pull (low : Fin 4 → Bool) (s : FrameSource) (t : FrameSink) :
    frameArc (frameSourceMap (frameRootPull low) s) (frameSinkMap (frameRootPull low) t) =
      frameArc s t := by
  rcases s with s | s <;> rcases t with t | t <;> revert low s t <;> decide

/-- Each composite from the terminal exchange table extends to a
permutation of frame sources. -/
noncomputable def frameSourcePerm (low : Fin 4 → Bool) : Equiv.Perm FrameSource :=
  Equiv.ofBijective (frameSourceMap (frameRootPull low))
    (Finite.injective_iff_bijective.mp (Function.LeftInverse.injective (frameSource_inverse low)))

/-- Each composite from the terminal exchange table extends to a
permutation of frame sinks. -/
noncomputable def frameSinkPerm (low : Fin 4 → Bool) : Equiv.Perm FrameSink :=
  Equiv.ofBijective (frameSinkMap (frameRootPull low))
    (Finite.injective_iff_bijective.mp (Function.LeftInverse.injective (frameSink_inverse low)))

end EqualBOrientations
