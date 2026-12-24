import EqualBOrientations.SmallPalette

namespace EqualBOrientations

open Finset

abbrev GadgetPath (d : Bool) := Relation.TransGen (fun x y => gadgetArc d x y = true)

def gadgetTwoStep (d : Bool) (x y : GadgetVertex) : Bool :=
  decide (∃ z : GadgetVertex, gadgetArc d x z = true ∧ gadgetArc d z y = true)

def gadgetReach (d : Bool) (x y : GadgetVertex) : Bool :=
  gadgetArc d x y || gadgetTwoStep d x y

private theorem no_three_arcs (d : Bool) {a b c e : GadgetVertex}
    (ha : gadgetArc d a b = true) (hb : gadgetArc d b c = true)
    (hc : gadgetArc d c e = true) : False := by
  have h₁ := gadgetArc_level d a b ha
  have h₂ := gadgetArc_level d b c hb
  have h₃ := gadgetArc_level d c e hc
  have he := gadgetLevel_bound d e
  omega

theorem gadgetReach_iff_path (d : Bool) (x y : GadgetVertex) :
    gadgetReach d x y = true ↔ GadgetPath d x y := by
  simp only [gadgetReach, gadgetTwoStep, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨z, h, hz⟩)
    · exact Relation.TransGen.single h
    · exact (Relation.TransGen.single h).tail hz
  · intro h
    induction h with
    | single h => exact Or.inl h
    | tail hxy hyz ih =>
        rcases ih with ha | ⟨w, ha, hb⟩
        · exact Or.inr ⟨_, ha, hyz⟩
        · exact (no_three_arcs d ha hb hyz).elim

theorem gadget_arc_redundancy :
    ∀ d x y, gadgetArc d x y = true ∧ gadgetTwoStep d x y = true ↔
      x = rootVertex 3 ∧ y = terminal (headTerminal d) := by decide +kernel

/-- The even root cycle (1 3 2), with the two terminals exchanged,
takes one reachability poset to the other. -/
def reachRootCycle : Fin 4 → Fin 4 := ![0, 3, 1, 2]

def reachPosetMap : GadgetVertex → GadgetVertex
  | .inl (.inl s) => .inl (.inl (frameSourceMap reachRootCycle s))
  | .inl (.inr t) => .inl (.inr (frameSinkMap reachRootCycle t))
  | .inr b => .inr (!b)

private theorem reachPosetMap_inverse : ∀ x, reachPosetMap (reachPosetMap (reachPosetMap (reachPosetMap (reachPosetMap (reachPosetMap x))))) = x := by
  decide

noncomputable def reachPosetEquiv : Equiv.Perm GadgetVertex :=
  Equiv.ofBijective reachPosetMap (Finite.bijective_of_injective (by
    intro x y h
    have hh := congrArg (fun a => reachPosetMap (reachPosetMap (reachPosetMap (reachPosetMap (reachPosetMap a))))) h
    simpa only [reachPosetMap_inverse] using hh))

private theorem reachPosetMap_arcClosure :
    ∀ x y, gadgetReach true x y = gadgetReach false (reachPosetMap x) (reachPosetMap y) := by decide +kernel

theorem gadget_reachability_iso (x y : GadgetVertex) :
    GadgetPath true x y ↔ GadgetPath false (reachPosetEquiv x) (reachPosetEquiv y) := by
  rw [← gadgetReach_iff_path, ← gadgetReach_iff_path]
  change gadgetReach true x y = true ↔ gadgetReach false (reachPosetMap x) (reachPosetMap y) = true
  rw [reachPosetMap_arcClosure]

theorem gadget_reachability_not_directed_iso (e : Equiv.Perm GadgetVertex) :
    ¬ ∀ x y, gadgetArc true (e x) (e y) = gadgetArc false x y :=
  (gadget_not_iso true e).1

end EqualBOrientations
