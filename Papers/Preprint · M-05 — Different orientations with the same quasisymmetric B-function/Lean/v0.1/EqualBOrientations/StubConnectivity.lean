import EqualBOrientations.GadgetReachability

namespace EqualBOrientations

def survives (removed : Option GadgetVertex) (x : GadgetVertex) : Prop := removed ≠ some x

instance (r : Option GadgetVertex) (x : GadgetVertex) : Decidable (survives r x) := by
  unfold survives
  infer_instance

def stubStep (removed : Option GadgetVertex) (x y : GadgetVertex) : Prop :=
  survives removed x ∧ survives removed y ∧ stubAdj x y = true

instance (r : Option GadgetVertex) (x y : GadgetVertex) : Decidable (stubStep r x y) := by
  unfold stubStep
  infer_instance

abbrev StubWalk (removed : Option GadgetVertex) :=
  Relation.ReflTransGen (stubStep removed)

private theorem stubAdj_symm (x y : GadgetVertex) : stubAdj x y = stubAdj y x := by
  rcases x with x | x <;> rcases y with y | y <;> simp [stubAdj,Bool.or_comm]

theorem stubWalk_reverse (removed : Option GadgetVertex) {x y : GadgetVertex}
    (h : StubWalk removed x y) : StubWalk removed y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hxy hyz ih =>
      exact (Relation.ReflTransGen.single ⟨hyz.2.1,hyz.1,(stubAdj_symm _ _).trans hyz.2.2⟩).trans ih

/-- The X vertices subdivide the six root pairs. Any missing root or
X still leaves a two-edge or four-edge route between each pair of
surviving roots. The finite statements enumerate only these local
incidences, with the walks constructed separately. -/
private theorem core_short_routes :
    ∀ (removed : Option GadgetVertex) (a b : Fin 4),
      survives removed (rootVertex a) → survives removed (rootVertex b) →
      a = b ∨
      (∃ p : Fin 6, stubStep removed (rootVertex a) (pairVertex (.inl p)) ∧
        stubStep removed (pairVertex (.inl p)) (rootVertex b)) ∨
      (∃ (c : Fin 4) (p q : Fin 6),
        stubStep removed (rootVertex a) (pairVertex (.inl p)) ∧
        stubStep removed (pairVertex (.inl p)) (rootVertex c) ∧
        stubStep removed (rootVertex c) (pairVertex (.inl q)) ∧
        stubStep removed (pairVertex (.inl q)) (rootVertex b)) := by decide

private theorem stub_root_walk (removed : Option GadgetVertex) (a b : Fin 4)
    (ha : survives removed (rootVertex a)) (hb : survives removed (rootVertex b)) :
    StubWalk removed (rootVertex a) (rootVertex b) := by
  rcases core_short_routes removed a b ha hb with rfl | ⟨p,hp,hq⟩ | ⟨c,p,q,h₁,h₂,h₃,h₄⟩
  · exact .refl
  · exact (Relation.ReflTransGen.single hp).tail hq
  · exact (((Relation.ReflTransGen.single h₁).tail h₂).tail h₃).tail h₄

private theorem surviving_root_incidence :
    ∀ (removed : Option GadgetVertex) (x : GadgetVertex),
      survives removed x →
      (∃ a : Fin 4, x = rootVertex a) ∨
      (∃ a : Fin 4, stubStep removed x (rootVertex a)) ∨
      (∃ (p : Fin 6) (a : Fin 4), stubStep removed x (pairVertex (.inl p)) ∧
        stubStep removed (pairVertex (.inl p)) (rootVertex a)) := by decide

private theorem stub_walk_to_root (removed : Option GadgetVertex) {x : GadgetVertex}
    (hx : survives removed x) :
    ∃ a, survives removed (rootVertex a) ∧ StubWalk removed x (rootVertex a) := by
  rcases surviving_root_incidence removed x hx with ⟨a,rfl⟩ | ⟨a,h⟩ | ⟨p,a,h,h'⟩
  · exact ⟨a,hx,.refl⟩
  · exact ⟨a,h.2.1,Relation.ReflTransGen.single h⟩
  · exact ⟨a,h'.2.1,(Relation.ReflTransGen.single h).tail h'⟩

theorem stub_connected_after_deleting_one (removed : Option GadgetVertex) (x y : GadgetVertex)
    (hx : survives removed x) (hy : survives removed y) : StubWalk removed x y := by
  obtain ⟨a,ha,hxa⟩ := stub_walk_to_root removed hx
  obtain ⟨b,hb,hyb⟩ := stub_walk_to_root removed hy
  exact (hxa.trans (stub_root_walk removed a b ha hb)).trans (stubWalk_reverse removed hyb)

theorem gadget_acyclic (d : Bool) (x : GadgetVertex) : ¬ GadgetPath d x x := by
  intro h
  have hl {a b : GadgetVertex} (hw : GadgetPath d a b) : gadgetLevel d a < gadgetLevel d b := by
    induction hw with
    | single h => exact gadgetArc_level d _ _ h
    | tail _ h ih => exact ih.trans (gadgetArc_level d _ _ h)
  exact (lt_irrefl _ (hl h))

section
variable {Q A : Type*} [Fintype Q] [CommSemiring A]

/-- The one-edge reversal preserves weak and strict color comparison
partition functions on every finite poset, with the three weight
classes independently specialized. -/
theorem gadget_weak_partition [PartialOrder Q] [DecidableLE Q] (w : A)
    (U C L : Q → A) :
    colorPartition (gadgetArc true) (weakWeight w) (classWeight U C L) =
      colorPartition (gadgetArc false) (weakWeight w) (classWeight U C L) := by
  rw [gadget_partition_eq,gadget_partition_eq]
  exact reverse_weak_arc w U C L

theorem gadget_strict_partition [PartialOrder Q] [DecidableLT Q] (w : A)
    (U C L : Q → A) :
    colorPartition (gadgetArc true) (strictWeight w) (classWeight U C L) =
      colorPartition (gadgetArc false) (strictWeight w) (classWeight U C L) := by
  rw [gadget_partition_eq,gadget_partition_eq]
  exact reverse_strict_arc w U C L

end
end EqualBOrientations
