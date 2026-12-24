import EqualBOrientations.DeletionConnectivity

namespace EqualBOrientations

open Finset
open scoped BigOperators

abbrev JoinedVertex := Bool × GadgetVertex

def stubArc (x y : GadgetVertex) : Bool :=
  match x, y with
  | .inr _, .inr _ => false
  | _, _ => gadgetArc true x y

def joinedArc (x y : JoinedVertex) : Bool :=
  if x.1 = y.1 then
    if x.1 then stubArc x.2 y.2 else stubArc y.2 x.2
  else
    decide (x.1 = false ∧ y.1 = true ∧
      ((x.2 = terminal false ∧ y.2 = terminal false) ∨
       (x.2 = terminal true ∧ y.2 = terminal true) ∨
       (x.2 = terminal true ∧ y.2 = terminal false)))

def joinedAdj (x y : JoinedVertex) : Bool := joinedArc x y || joinedArc y x

def joinedDegree (x : JoinedVertex) : ℕ :=
  ∑ y : JoinedVertex, if joinedAdj x y then 1 else 0

def innerAdj (x y : JoinedVertex) : Bool := if x.1 = y.1 then stubAdj x.2 y.2 else false

theorem joined_vertex_count : Fintype.card JoinedVertex = 42 := by
  simp [JoinedVertex, gadget_card]

theorem joined_arc_count :
    ((univ : Finset (JoinedVertex × JoinedVertex)).filter
      fun p => joinedArc p.1 p.2).card = 95 := by
  decide

private theorem same_half_adjacency :
    ∀ (b : Bool) (x y : GadgetVertex), joinedAdj (b, x) (b, y) = stubAdj x y := by
  decide

private theorem extract_inner :
    ∀ x y : JoinedVertex, innerAdj x y =
      (joinedAdj x y && !decide (joinedDegree x ≤ 4 ∧ joinedDegree y ≤ 4)) := by
  decide

private theorem unerased_cross_false :
    ∀ x y : JoinedVertex, joinedAdj x y = true → x.1 ≠ y.1 →
      (x = (true, terminal false) ∨ x = (true, terminal true) ∨
       y = (true, terminal false) ∨ y = (true, terminal true)) := by
  decide

private theorem preserved_halves (e : Equiv.Perm JoinedVertex)
    (h : ∀ x y, joinedAdj (e x) (e y) = joinedAdj x y) :
    ∀ b x y, (e (b, x)).1 = (e (b, y)).1 := by
  have hd (x : JoinedVertex) : joinedDegree (e x) = joinedDegree x := by
    unfold joinedDegree
    apply Fintype.sum_equiv e.symm
    intro y
    have he := h x (e.symm y)
    rw [e.apply_symm_apply] at he
    rw [he]
  have hi (x y : JoinedVertex) : innerAdj (e x) (e y) = innerAdj x y := by
    simp only [extract_inner, hd, h]
  intro b x y
  have path := stub_connected_after_deletion none (x := x) (y := y) (by simp) (by simp)
  induction path with
  | refl => rfl
  | @tail v w _ edge ih =>
      have he : innerAdj (e (b, v)) (e (b, w)) = true := by
        rw [hi]
        simpa [innerAdj] using edge.2.2
      have hsame : (e (b, v)).1 = (e (b, w)).1 := by
        by_contra hn
        simp [innerAdj, hn] at he
      exact ih.trans hsame

/-- The joins can be recognized from degrees, leaving two connected rigid
copies. Swapping the copies would send the third join to a missing pair. -/
theorem joined_rigid (e : Equiv.Perm JoinedVertex)
    (h : ∀ x y, joinedAdj (e x) (e y) = joinedAdj x y) : ∀ x, e x = x := by
  let half (b : Bool) := (e (b, terminal false)).1
  have first (b : Bool) (x : GadgetVertex) : (e (b, x)).1 = half b :=
    preserved_halves e h b x (terminal false)
  have second (b : Bool) (x : GadgetVertex) : (e (b, x)).2 = x := by
    let g (y : GadgetVertex) := (e (b, y)).2
    have injective : Function.Injective g := by
      intro y z hyz
      have he := e.injective (Prod.ext ((first b y).trans (first b z).symm) hyz)
      exact congrArg Prod.snd he
    let p := Equiv.ofBijective g (Finite.bijective_of_injective injective)
    apply stub_rigid p _ x
    intro y z
    have hy : e (b, y) = (half b, g y) := Prod.ext (first b y) rfl
    have hz : e (b, z) = (half b, g z) := Prod.ext (first b z) rfl
    have he := h (b, y) (b, z)
    rw [hy, hz, same_half_adjacency, same_half_adjacency] at he
    exact he
  have form (b : Bool) (x : GadgetVertex) : e (b, x) = (half b, x) :=
    Prod.ext (first b x) (second b x)
  have hdiff : half false ≠ half true := by
    intro he
    have eq := e.injective
      ((form false (terminal false)).trans
        ((congrArg (fun a => (a, terminal false)) he).trans (form true (terminal false)).symm))
    exact (by decide : false ≠ true) (congrArg Prod.fst eq)
  have hf : half false = false := by
    cases hzero : half false with
    | false => rfl
    | true =>
        have hone : half true = false := by cases he : half true <;> simp_all
        have hj := h (false, terminal true) (true, terminal false)
        rw [form, form, hzero, hone] at hj
        simp [joinedAdj, joinedArc, terminal] at hj
  have ht : half true = true := by cases he : half true <;> simp_all
  rintro ⟨b, x⟩
  cases b
  · rw [form, hf]
  · rw [form, ht]

theorem joined_not_isomorphic_to_reverse (e : Equiv.Perm JoinedVertex) :
    ¬ ∀ x y, joinedArc (e x) (e y) = joinedArc y x := by
  intro h
  have und (x y) : joinedAdj (e x) (e y) = joinedAdj x y := by
    unfold joinedAdj
    rw [h, h, Bool.or_comm]
  have fix := joined_rigid e und
  have he := h (false, terminal false) (true, terminal false)
  rw [fix, fix] at he
  simp [joinedArc, terminal] at he

private theorem project_deleted (deleted : Option JoinedVertex) (b : Bool) (x : GadgetVertex) :
    x ∉ (deleted.bind fun p => if p.1 = b then some p.2 else none).toFinset ↔
      (b, x) ∉ deleted.toFinset := by
  cases deleted with
  | none => simp
  | some p =>
      obtain ⟨c, u⟩ := p
      by_cases hc : c = b
      · subst c
        simp
      · simp [hc, Ne.symm hc]

private theorem walk_in_half (deleted : Option JoinedVertex) (b : Bool)
    {x y : GadgetVertex} (hx : (b, x) ∉ deleted.toFinset)
    (hy : (b, y) ∉ deleted.toFinset) :
    Relation.ReflTransGen
      (fun a c : JoinedVertex => a ∉ deleted.toFinset ∧ c ∉ deleted.toFinset ∧
        joinedAdj a c = true) (b, x) (b, y) := by
  let side := deleted.bind fun p => if p.1 = b then some p.2 else none
  have p := stub_connected_after_deletion side (x := x) (y := y)
    ((project_deleted deleted b x).2 hx) ((project_deleted deleted b y).2 hy)
  induction p with
  | refl => exact .refl
  | tail _ h ih =>
      refine .tail ih ⟨(project_deleted deleted b _).1 h.1,
        (project_deleted deleted b _).1 h.2.1, ?_⟩
      rw [same_half_adjacency]
      exact h.2.2

private theorem surviving_join :
    ∀ deleted : Option JoinedVertex, ∃ t : Bool,
      (false, terminal t) ∉ deleted.toFinset ∧ (true, terminal t) ∉ deleted.toFinset := by
  decide

/-- Deleting any one vertex leaves both halves connected and preserves
at least one of the two vertex-disjoint joins. -/
theorem joined_connected_after_one (deleted : Option JoinedVertex) {x y : JoinedVertex}
    (hx : x ∉ deleted.toFinset) (hy : y ∉ deleted.toFinset) :
    Relation.ReflTransGen
      (fun a b : JoinedVertex => a ∉ deleted.toFinset ∧ b ∉ deleted.toFinset ∧
        joinedAdj a b = true) x y := by
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  by_cases hij : i = j
  · subst j
    exact walk_in_half deleted i hx hy
  · obtain ⟨t, h0, h1⟩ := surviving_join deleted
    cases i <;> cases j <;> simp_all only [ne_eq, not_true_eq_false]
    · have p := walk_in_half deleted false hx h0
      have q := walk_in_half deleted true h1 hy
      exact (p.tail ⟨h0, h1, by cases t <;> decide⟩).trans q
    · have p := walk_in_half deleted true hx h1
      have q := walk_in_half deleted false h0 hy
      exact (p.tail ⟨h1, h0, by cases t <;> decide⟩).trans q

/-- Deleting the two receiving terminals destroys all cross edges. -/
theorem receiving_terminals_separate {x y : JoinedVertex}
    (hx : x.1 ≠ y.1) :
    ¬ Relation.ReflTransGen
      (fun a b : JoinedVertex =>
        a ∉ ({(true, terminal false), (true, terminal true)} : Finset JoinedVertex) ∧
        b ∉ ({(true, terminal false), (true, terminal true)} : Finset JoinedVertex) ∧
        joinedAdj a b = true) x y := by
  intro p
  apply hx
  induction p with
  | refl => rfl
  | tail _ h ih =>
      refine ih.trans ?_
      by_contra hne
      rcases unerased_cross_false _ _ h.2.2 hne with ht | ht | ht | ht
      · exact h.1 (by simp [ht])
      · exact h.1 (by simp [ht])
      · exact h.2.1 (by simp [ht])
      · exact h.2.1 (by simp [ht])

end EqualBOrientations
