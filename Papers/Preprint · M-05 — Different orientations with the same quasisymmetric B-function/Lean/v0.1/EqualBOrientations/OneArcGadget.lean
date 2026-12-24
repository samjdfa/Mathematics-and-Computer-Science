import EqualBOrientations.SeparatorCertificates
import EqualBOrientations.FrameAutomorphisms
import EqualBOrientations.PaletteRestriction

namespace EqualBOrientations

open Finset

theorem gadget_finiteB_eq (q : ℕ) : finiteB (gadgetArc true) q = finiteB (gadgetArc false) q := by
  let x (c : Fin q) : MvPolynomial (Fin q ⊕ Bool) ℕ := MvPolynomial.X (.inl c)
  have hw : classWeight x x x = fun _ => x := by
    funext v c
    rcases v with ((i | i) | i) | b <;> rfl
  unfold finiteB
  rw [← hw,gadget_partition_eq,gadget_partition_eq]
  exact reverse_comparison_arc _ _ x x x

theorem gadget_BSeries_eq :
    directedBSeries (gadgetArc true) = directedBSeries (gadgetArc false) :=
  BSeries.ext_palette gadget_finiteB_eq

theorem one_arc_difference :
    ∀ x y : GadgetVertex, gadgetArc true x y ≠ gadgetArc false x y ↔
      (x = terminal false ∧ y = terminal true) ∨
      (x = terminal true ∧ y = terminal false) := by decide

theorem gadget_orients_simple_graph (d : Bool) (x y : GadgetVertex) :
    gadgetAdj x y = (gadgetArc d x y || gadgetArc d y x) ∧
      gadgetArc d x x = false ∧ ¬ (gadgetArc d x y = true ∧ gadgetArc d y x = true) := by
  refine ⟨(gadget_underlying d x y).symm,?_,?_⟩
  · cases h : gadgetArc d x x
    · rfl
    · exact (gadget_acyclic d x (Relation.TransGen.single h)).elim
  · rintro ⟨hxy,hyx⟩
    exact gadget_acyclic d x ((Relation.TransGen.single hxy).tail hyx)

theorem single_terminal_reversal :
    Fintype.card GadgetVertex = 21 ∧
    (∀ d, ((univ : Finset (GadgetVertex × GadgetVertex)).filter
      (fun p => gadgetArc d p.1 p.2)).card = 47) ∧
    (∀ d x, ¬ GadgetPath d x x) ∧
    (∀ e : Equiv.Perm GadgetVertex, (∀ x y, gadgetAdj (e x) (e y) = gadgetAdj x y) →
      ∀ x, e x = x) ∧
    (∀ d (e : Equiv.Perm GadgetVertex),
      (¬ ∀ x y, gadgetArc d (e x) (e y) = gadgetArc (!d) x y) ∧
      (∀ f, ¬ ∀ x y, gadgetArc d (e x) (e y) = gadgetArc f y x)) ∧
    directedBSeries (gadgetArc true) = directedBSeries (gadgetArc false) :=
  ⟨gadget_card,gadget_arc_count,gadget_acyclic,gadget_rigid,gadget_not_iso,gadget_BSeries_eq⟩

end EqualBOrientations
