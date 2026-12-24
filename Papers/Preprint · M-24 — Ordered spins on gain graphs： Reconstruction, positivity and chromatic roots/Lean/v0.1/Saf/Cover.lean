import Saf.Reversal

namespace Saf

variable {V E G : Type*} [Group G]

/-- The selected arc set retains all vertices, including isolated ones.
Gain products are taken in the direction in which arcs are traversed. -/
inductive GainWalk (D : GainDigraph V E G) (A : Set E) : V → V → G → ℕ → Prop
  | nil (v : V) : GainWalk D A v v 1 0
  | cons (e : E) {v g n} : e ∈ A → GainWalk D A (D.head e) v g n →
      GainWalk D A (D.tail e) v (D.gain e * g) (n+1)

def LiftArc (D : GainDigraph V E G) (A : Set E) (x y : V × G) : Prop :=
  ∃ e ∈ A, D.tail e = x.1 ∧ D.head e = y.1 ∧ x.2 = D.gain e * y.2

inductive WalkLength {α : Type*} (r : α → α → Prop) : α → α → ℕ → Prop
  | nil (x : α) : WalkLength r x x 0
  | cons {x y z n} : r x y → WalkLength r y z n → WalkLength r x z (n+1)

theorem GainWalk.lift {D : GainDigraph V E G} {A : Set E} {v w : V} {g : G} {n : ℕ}
    (p : GainWalk D A v w g n) (h : G) : WalkLength (LiftArc D A) (v,g*h) (w,h) n := by
  induction p with
  | nil v => simpa only [one_mul] using WalkLength.nil (r := LiftArc D A) (v,h)
  | @cons e v g n he p ih =>
    rw [mul_assoc]
    exact .cons ⟨e, he, rfl, rfl, rfl⟩ ih

theorem LiftArc.project {D : GainDigraph V E G} {A : Set E} {x y : V × G} {n : ℕ}
    (p : WalkLength (LiftArc D A) x y n) :
    ∃ g, GainWalk D A x.1 y.1 g n ∧ x.2 = g*y.2 := by
  induction p with
  | nil x => exact ⟨1, .nil x.1, (one_mul x.2).symm⟩
  | @cons x y z n hxy _ ih =>
    obtain ⟨e, he, htail, hhead, hg⟩ := hxy
    obtain ⟨g, hp, hy⟩ := ih
    refine ⟨D.gain e * g, ?_, ?_⟩
    · rw [← htail]
      exact .cons e he (by simpa only [hhead] using hp)
    · rw [hg, hy, mul_assoc]

theorem lifted_walk_iff {D : GainDigraph V E G} {A : Set E} {v w : V} {g h : G} {n : ℕ} :
    WalkLength (LiftArc D A) (v,g*h) (w,h) n ↔ GainWalk D A v w g n := by
  constructor
  · intro p
    obtain ⟨q, hq, heq⟩ := LiftArc.project p
    have hg : g = q := mul_right_cancel heq
    simpa only [hg] using hq
  · exact fun p => p.lift h

/-- Positive-length reachability in the regular cover is the strict
order for acyclic D. -/
def LiftLess (D : GainDigraph V E G) (A : Set E) (x y : V × G) : Prop :=
  ∃ n, 0 < n ∧ WalkLength (LiftArc D A) x y n

def BalancedShortcut (D : GainDigraph V E G) (A : Set E) (e : E) : Prop :=
  ∃ n, 2 ≤ n ∧ GainWalk D A (D.tail e) (D.head e) (D.gain e) n

theorem WalkLength.append {α : Type*} {r : α → α → Prop} {x y z : α} {n m : ℕ}
    (p : WalkLength r x y n) (q : WalkLength r y z m) : WalkLength r x z (n+m) := by
  revert z m
  induction p with
  | nil =>
    intro z m q
    simpa only [Nat.zero_add] using q
  | @cons x y w n h p ih =>
    intro z m q
    simpa only [Nat.succ_add] using WalkLength.cons h (ih q)

theorem WalkLength.split_positive {α : Type*} {r : α → α → Prop} {x z : α} {n : ℕ}
    (p : WalkLength r x z n) (hn : 2 ≤ n) :
    ∃ y m, 0 < m ∧ WalkLength r x y 1 ∧ WalkLength r y z m := by
  cases p with
  | nil => omega
  | @cons x y z n h q => exact ⟨y, n, by omega, .cons h (.nil _), q⟩

/-- The generating lift of a selected arc is a cover exactly when the
unlifted arc has no balanced shortcut in the selected set. In a DAG
the gain walks witnessing shortcuts are automatically directed paths. -/
theorem lift_cover_iff_no_shortcut (D : GainDigraph V E G) (A : Set E) (e : E)
    (he : e ∈ A) (h : G) :
    (LiftLess D A (D.tail e, D.gain e * h) (D.head e,h) ∧
      ¬ ∃ y, LiftLess D A (D.tail e, D.gain e * h) y ∧
        LiftLess D A y (D.head e,h)) ↔ ¬ BalancedShortcut D A e := by
  have hedge : LiftArc D A (D.tail e,D.gain e * h) (D.head e,h) := ⟨e,he,rfl,rfl,rfl⟩
  constructor
  · rintro ⟨_, hcover⟩ ⟨n, hn, p⟩
    obtain ⟨y, m, hm, hfirst, hrest⟩ := (p.lift h).split_positive hn
    exact hcover ⟨y, ⟨1, by decide, hfirst⟩, ⟨m, hm, hrest⟩⟩
  · intro hshort
    refine ⟨⟨1, by decide, .cons hedge (.nil _)⟩, ?_⟩
    rintro ⟨y, ⟨n, hn, hfirst⟩, ⟨m, hm, hrest⟩⟩
    exact hshort ⟨n+m, by omega, lifted_walk_iff.mp (hfirst.append hrest)⟩

/-- A weak base-spin constraint on every edge of a gain walk implies
the transported constraint from its start to its end. -/
theorem GainWalk.ordered {Q : Type*} [PartialOrder Q] (S : RightAction G Q)
    {D : GainDigraph V E G} {A : Set E} {v w : V} {g : G} {n : ℕ}
    (p : GainWalk D A v w g n) (b : V → Q)
    (hb : ∀ e ∈ A, S.act (b (D.tail e)) (D.gain e) ≤ b (D.head e)) :
    S.act (b v) g ≤ b w := by
  induction p with
  | nil v => simpa only [S.act_one] using le_refl (b v)
  | @cons e v g n he p ih =>
    rw [← S.act_mul]
    exact ((S.act_le_iff _ _ _).mpr (hb e he)).trans ih

/-- Adding only arcs implied by gain walks does not change the weak
spin tests imposed by a selected set. -/
theorem selected_constraints_of_closure {Q : Type*} [PartialOrder Q] (S : RightAction G Q)
    (D : GainDigraph V E G) {A B : Set E} (hAB : A ⊆ B)
    (hB : ∀ e ∈ B, e ∈ A ∨ BalancedShortcut D A e) (b : V → Q) :
    (∀ e ∈ B, S.act (b (D.tail e)) (D.gain e) ≤ b (D.head e)) ↔
      (∀ e ∈ A, S.act (b (D.tail e)) (D.gain e) ≤ b (D.head e)) := by
  refine ⟨fun h e he => h e (hAB he), ?_⟩
  intro h e he
  rcases hB e he with ha | ⟨_, _, p⟩
  · exact h e ha
  · exact p.ordered S b h

end Saf
