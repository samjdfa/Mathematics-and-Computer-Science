import EqualBOrientations.DenseAssembly

namespace EqualBOrientations

open Finset
open scoped BigOperators

/-- The two terminal vertices are false (a) and true (b). -/
abbrev GadgetVertex := (FrameSource ⊕ FrameSink) ⊕ Bool

def rootVertex (i : Fin 4) : GadgetVertex := .inl (.inl (.inl i))
def auxiliaryVertex (i : Fin 3) : GadgetVertex := .inl (.inl (.inr i))
def terminal (b : Bool) : GadgetVertex := .inr b

def tailTerminal (direction : Bool) : Bool := !direction

def headTerminal (direction : Bool) : Bool := direction

def gadgetArc (direction : Bool) : GadgetVertex → GadgetVertex → Bool
  | .inl (.inl s), .inl (.inr t) => frameArc s t
  | .inl (.inl (.inl r)), .inr false => decide (r = 1 ∨ r = 3)
  | .inl (.inl (.inl r)), .inr true => decide (r = 2 ∨ r = 3)
  | .inr a, .inr b => decide (a = tailTerminal direction ∧ b = headTerminal direction)
  | _, _ => false

def gadgetLevel (direction : Bool) : GadgetVertex → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr b => if b = headTerminal direction then 2 else 1

theorem gadgetArc_level (direction : Bool) (x y : GadgetVertex)
    (h : gadgetArc direction x y = true) : gadgetLevel direction x < gadgetLevel direction y := by
  rcases x with (s | t) | a <;> rcases y with (s' | t') | b
  · simp [gadgetArc] at h
  · simp [gadgetLevel]
  · cases b <;> simp [gadgetLevel] <;> split <;> omega
  · simp [gadgetArc] at h
  · simp [gadgetArc] at h
  · simp [gadgetArc] at h
  · simp [gadgetArc] at h
  · simp [gadgetArc] at h
  · cases direction <;> cases a <;> cases b <;>
      simp_all [gadgetArc, gadgetLevel, tailTerminal, headTerminal]

theorem gadgetLevel_bound (d : Bool) (v : GadgetVertex) : gadgetLevel d v < 3 := by
  rcases v with (s | t) | b <;> simp [gadgetLevel] <;> split <;> omega

theorem gadget_card : Fintype.card GadgetVertex = 21 := by
  simp [GadgetVertex, FrameSource, FrameSink]

/-- The internal edge count includes the new terminal arc once. -/
theorem gadget_arc_count (direction : Bool) :
    ((univ : Finset (GadgetVertex × GadgetVertex)).filter
      fun p => gadgetArc direction p.1 p.2).card = 47 := by
  revert direction
  decide

abbrev DenseVertex (r s : ℕ) := (Fin r × GadgetVertex) ⊕ Fin s

def partIndex {r s : ℕ} : DenseVertex r s → ℕ
  | .inl (i, _) => i
  | .inr j => r + j

def isRoot : GadgetVertex → Bool
  | .inl (.inl (.inl _)) => true
  | _ => false

def isAuxiliary : GadgetVertex → Bool
  | .inl (.inl (.inr _)) => true
  | _ => false

/-- These are exactly the omitted forward pairs between different parts
in the dense construction. -/
def omitted {r s : ℕ} : DenseVertex r s → DenseVertex r s → Bool
  | .inl (i, x), .inl (j, y) => decide (j.val = i.val + 1) && isAuxiliary x && isRoot y
  | .inl (i, x), .inr j => decide (i.val + 1 = r ∧ j.val = 0) && isAuxiliary x
  | .inr i, .inr j => decide (j.val = i.val + 1)
  | .inr _, .inl _ => false

def denseArc {r s : ℕ} (d : Fin r → Bool) (x y : DenseVertex r s) : Bool :=
  match x, y with
  | .inl (i, v), .inl (j, w) =>
      if i = j then gadgetArc (d i) v w else
        decide (partIndex x < partIndex y) && !omitted x y
  | _, _ => decide (partIndex x < partIndex y) && !omitted x y

def denseLevel {r s : ℕ} (d : Fin r → Bool) (x : DenseVertex r s) : ℕ :=
  3 * partIndex x + match x with
    | .inl (i, v) => gadgetLevel (d i) v
    | .inr _ => 0

theorem denseLevel_bounds {r s : ℕ} (d : Fin r → Bool) (x : DenseVertex r s) :
    3 * partIndex x ≤ denseLevel d x ∧ denseLevel d x < 3 * (partIndex x + 1) := by
  rcases x with ⟨i, v⟩ | j
  · simp only [denseLevel, partIndex]
    have := gadgetLevel_bound (d i) v
    omega
  · simp only [denseLevel, partIndex]
    omega

theorem denseArc_level {r s : ℕ} (d : Fin r → Bool) (x y : DenseVertex r s)
    (h : denseArc d x y = true) : denseLevel d x < denseLevel d y := by
  have step (hp : partIndex x < partIndex y) : denseLevel d x < denseLevel d y := by
    have hx := (denseLevel_bounds d x).2
    have hy := (denseLevel_bounds d y).1
    omega
  rcases x with ⟨i, v⟩ | i <;> rcases y with ⟨j, w⟩ | j
  · by_cases hij : i = j
    · subst j
      have hs : gadgetArc (d i) v w = true := by simpa [denseArc] using h
      exact Nat.add_lt_add_left (gadgetArc_level (d i) v w hs) _
    · apply step
      simp only [denseArc, if_neg hij, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
  · apply step
    simp only [denseArc, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  · apply step
    simp only [denseArc, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  · apply step
    simp only [denseArc, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1

/-- Every completion is acyclic, expressed by strict increase even on
the transitive closure of the arc relation. -/
theorem dense_no_cycle {r s : ℕ} (d : Fin r → Bool) (v : DenseVertex r s) :
    ¬ Relation.TransGen (fun x y => denseArc d x y = true) v v := by
  have reach {x y : DenseVertex r s}
      (p : Relation.TransGen (fun a b => denseArc d a b = true) x y) :
      denseLevel d x < denseLevel d y := by
    induction p with
    | single h => exact denseArc_level d _ _ h
    | tail _ h ih => exact ih.trans (denseArc_level d _ _ h)
  exact fun h => (lt_irrefl _ (reach h))

theorem dense_card (r s : ℕ) : Fintype.card (DenseVertex r s) = 21 * r + s := by
  simp [DenseVertex, gadget_card, Nat.mul_comm]

theorem dense_orientation_injective {r s : ℕ} :
    Function.Injective (denseArc (r := r) (s := s)) := by
  intro d e h
  funext i
  have he := congrFun (congrFun h (.inl (i, terminal false))) (.inl (i, terminal true))
  cases hd : d i <;> cases he' : e i <;>
    simp_all [denseArc, gadgetArc, terminal, tailTerminal, headTerminal]

end EqualBOrientations
