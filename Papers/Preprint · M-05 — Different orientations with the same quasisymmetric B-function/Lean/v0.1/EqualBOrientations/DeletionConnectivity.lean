import EqualBOrientations.GadgetRigidity

namespace EqualBOrientations

open Finset

/-- Expand the set of reached vertices by a single surviving edge. -/
def extendFrom (adj : GadgetVertex → GadgetVertex → Bool)
    (removed reached : Finset GadgetVertex) : Finset GadgetVertex :=
  reached ∪ (univ.filter fun y =>
    y ∉ removed ∧ ∃ x ∈ reached, x ∉ removed ∧ adj x y = true)

def reachableWithin (adj : GadgetVertex → GadgetVertex → Bool)
    (removed : Finset GadgetVertex) (start : GadgetVertex) : ℕ → Finset GadgetVertex
  | 0 => {start}
  | k + 1 => extendFrom adj removed (reachableWithin adj removed start k)

theorem reachableWithin_sound (adj : GadgetVertex → GadgetVertex → Bool)
    (removed : Finset GadgetVertex) (start : GadgetVertex) (k : ℕ) {y : GadgetVertex}
    (hy : y ∈ reachableWithin adj removed start k) :
    Relation.ReflTransGen (fun a b => a ∉ removed ∧ b ∉ removed ∧ adj a b = true) start y
      ∧ (start ∉ removed → y ∉ removed) := by
  induction k generalizing y with
  | zero =>
      have : y = start := mem_singleton.mp hy
      subst y
      exact ⟨.refl, id⟩
  | succ k ih =>
      rcases mem_union.mp hy with hy | hy
      · exact ih hy
      · obtain ⟨hz, x, hx, hx', he⟩ := (mem_filter.mp hy).2
        exact ⟨.tail (ih hx).1 ⟨hx', hz, he⟩, fun _ => hz⟩

/-- The small finite reachability certificate for T with at most one
deleted vertex. -/
theorem stub_deletion_table :
    ∀ (deleted : Option GadgetVertex) (x y : GadgetVertex),
      x ∉ deleted.toFinset → y ∉ deleted.toFinset →
      y ∈ reachableWithin stubAdj deleted.toFinset x 20 := by
  decide +kernel

/-- The certificate for the gadget with its terminal edge, after any
two vertex deletions. Repeated parameters also cover one deletion. -/
theorem gadget_deletion_table :
    ∀ (a b x y : GadgetVertex), x ∉ ({a, b} : Finset GadgetVertex) →
      y ∉ ({a, b} : Finset GadgetVertex) →
      y ∈ reachableWithin gadgetAdj {a, b} x 20 := by
  decide +kernel

theorem stub_connected_after_deletion (deleted : Option GadgetVertex)
    {x y : GadgetVertex} (hx : x ∉ deleted.toFinset) (hy : y ∉ deleted.toFinset) :
    Relation.ReflTransGen
      (fun a b => a ∉ deleted.toFinset ∧ b ∉ deleted.toFinset ∧ stubAdj a b = true) x y :=
  (reachableWithin_sound _ _ _ _ (stub_deletion_table deleted x y hx hy)).1

theorem gadget_connected_after_two (a b : GadgetVertex)
    {x y : GadgetVertex} (hx : x ∉ ({a, b} : Finset GadgetVertex))
    (hy : y ∉ ({a, b} : Finset GadgetVertex)) :
    Relation.ReflTransGen
      (fun c d => c ∉ ({a, b} : Finset GadgetVertex) ∧
        d ∉ ({a, b} : Finset GadgetVertex) ∧ gadgetAdj c d = true) x y :=
  (reachableWithin_sound _ _ _ _ (gadget_deletion_table a b x y hx hy)).1

end EqualBOrientations
