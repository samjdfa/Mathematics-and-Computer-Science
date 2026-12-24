import Saf.ShiftRatio

open scoped BigOperators

namespace Saf.Scalar

variable {A : Type*} [PartialOrder A]

abbrev Anchors (A : Type*) [PartialOrder A] := {p : A × A // p.1 < p.2}

abbrev Marked (v : Anchors A → ℕ) := A ⊕ (Σ p : Anchors A, Fin (v p))

def lower {v : Anchors A → ℕ} : Marked v → A :=
  Sum.elim id (fun m => m.1.val.1)

def upper {v : Anchors A → ℕ} : Marked v → A :=
  Sum.elim id (fun m => m.1.val.2)

theorem lower_le_upper {v : Anchors A → ℕ} (x : Marked v) : lower x ≤ upper x := by
  rcases x with x | ⟨p,i⟩
  · exact le_rfl
  · exact p.property.le

def MarkedLE {v : Anchors A → ℕ} (x y : Marked v) : Prop :=
  x = y ∨ upper x ≤ lower y

def markerOrder (v : Anchors A → ℕ) : PartialOrder (Marked v) where
  le := MarkedLE
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | h₁
    · exact hyz
    · rcases hyz with rfl | h₂
      · exact Or.inr h₁
      · exact Or.inr (h₁.trans ((lower_le_upper y).trans h₂))
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | h₁
    · rfl
    · rcases hyx with rfl | h₂
      · rfl
      · have h₃ : upper x ≤ lower x := h₁.trans ((lower_le_upper y).trans h₂)
        have h₄ : upper y ≤ lower y := h₂.trans ((lower_le_upper x).trans h₁)
        rcases x with x | ⟨p,i⟩
        · rcases y with y | ⟨q,j⟩
          · exact congrArg Sum.inl (le_antisymm h₁ h₂)
          · exact (q.property.not_ge h₄).elim
        · exact (p.property.not_ge h₃).elim

inductive MarkerEdge {v : Anchors A → ℕ} : Marked v → Marked v → Prop
  | base {x y : A} : x < y → MarkerEdge (.inl x) (.inl y)
  | enter (m : Σ p : Anchors A, Fin (v p)) : MarkerEdge (.inl m.1.val.1) (.inr m)
  | exit (m : Σ p : Anchors A, Fin (v p)) : MarkerEdge (.inr m) (.inl m.1.val.2)

/-- The order obtained by adding only the two anchor inequalities
for each marker, as in the scalar construction. -/
theorem marker_generates {v : Anchors A → ℕ} (x y : Marked v) :
    Relation.ReflTransGen MarkerEdge x y ↔ MarkedLE x y := by
  constructor
  · intro h
    letI := markerOrder v
    change x ≤ y
    induction h with
    | refl => exact le_rfl
    | tail _ h ih =>
      apply ih.trans
      cases h with
      | base h => exact Or.inr h.le
      | enter m => exact Or.inr le_rfl
      | exit m => exact Or.inr le_rfl
  · rintro (rfl | h)
    · exact .refl
    · have h₁ (z : Marked v) : Relation.ReflTransGen MarkerEdge z (.inl (upper z)) := by
        cases z with
        | inl z => exact .refl
        | inr m => exact .single (.exit m)
      have h₂ (z : Marked v) : Relation.ReflTransGen MarkerEdge (.inl (lower z)) z := by
        cases z with
        | inl z => exact .refl
        | inr m => exact .single (.enter m)
      have h₃ : Relation.ReflTransGen MarkerEdge (.inl (upper x)) (.inl (lower y)) := by
        rcases lt_or_eq_of_le h with h | h
        · exact .single (.base h)
        · rw [h]
      exact (h₁ x).trans (h₃.trans (h₂ y))

theorem le_from_base {v : Anchors A → ℕ} (a : A) (x : Marked v) :
    MarkedLE (.inl a) x ↔ a ≤ lower x := by
  constructor
  · rintro (h | h)
    · rw [← h]
    · exact h
  · exact Or.inr

theorem le_to_base {v : Anchors A → ℕ} (a : A) (x : Marked v) :
    MarkedLE x (.inl a) ↔ upper x ≤ a := by
  constructor
  · rintro (h | h)
    · rw [h]
    · exact h
  · exact Or.inr

def InInterval {v : Anchors A → ℕ} (x y z : Marked v) :=
  MarkedLE x z ∧ MarkedLE z y

/-- A strict interval is its forced base interval and the marker
endpoints. This holds also when the two forced anchors coincide. -/
theorem interval_anchor_split {v : Anchors A → ℕ} {x y : Marked v}
    (h : MarkedLE x y) (hne : x ≠ y) (z : Marked v) :
    InInterval x y z ↔
      InInterval (.inl (upper x)) (.inl (lower y)) z ∨
        (∃ m : Σ p : Anchors A, Fin (v p), x = .inr m ∧ z = x) ∨
        (∃ m : Σ p : Anchors A, Fin (v p), y = .inr m ∧ z = y) := by
  have hxy := h.resolve_left hne
  constructor
  · rintro ⟨hx,hy⟩
    by_cases hzx : z = x
    · subst z
      cases x with
      | inl a => exact Or.inl ⟨Or.inl rfl,Or.inr hxy⟩
      | inr m => exact Or.inr (Or.inl ⟨m,rfl,rfl⟩)
    · by_cases hzy : z = y
      · subst z
        cases y with
        | inl a => exact Or.inl ⟨Or.inr hxy,Or.inl rfl⟩
        | inr m => exact Or.inr (Or.inr ⟨m,rfl,rfl⟩)
      · exact Or.inl ⟨Or.inr (hx.resolve_left hzx.symm),Or.inr (hy.resolve_left hzy)⟩
  · rintro (⟨hx,hy⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩)
    · exact ⟨Or.inr ((le_from_base _ _).mp hx),Or.inr ((le_to_base _ _).mp hy)⟩
    · exact ⟨Or.inl rfl,h⟩
    · exact ⟨h,Or.inl rfl⟩

theorem marker_inside {v : Anchors A → ℕ} (x y : A) (m : Σ p : Anchors A, Fin (v p)) :
    InInterval (.inl x) (.inl y) (.inr m) ↔ x ≤ m.1.val.1 ∧ m.1.val.2 ≤ y :=
  and_congr (le_from_base _ _) (le_to_base _ _)

section Action

variable {G : Type*} [Group G]

def actedAnchors (B : RightAction G A) (p : Anchors A) (h : G) : Anchors A :=
  ⟨(B.act p.val.1 h,B.act p.val.2 h),by
    simpa only [lt_iff_le_not_le,B.act_le_iff] using p.property⟩

def markedAct (B : RightAction G A) (v : Anchors A → ℕ)
    (hv : ∀ p h, v (actedAnchors B p h) = v p) (x : Marked v) (h : G) : Marked v :=
  match x with
  | .inl a => .inl (B.act a h)
  | .inr ⟨p,i⟩ => .inr ⟨actedAnchors B p h,Fin.cast (hv p h).symm i⟩

theorem markedAct_coordinates (B : RightAction G A) (v : Anchors A → ℕ)
    (hv : ∀ p h, v (actedAnchors B p h) = v p) (x : Marked v) (h : G) :
    lower (markedAct B v hv x h) = B.act (lower x) h ∧
    upper (markedAct B v hv x h) = B.act (upper x) h := by
  cases x <;> exact ⟨rfl,rfl⟩

def markerRightAction (B : RightAction G A) (v : Anchors A → ℕ)
    (hv : ∀ p h, v (actedAnchors B p h) = v p) :
    letI := markerOrder v
    RightAction G (Marked v) := by
  letI := markerOrder v
  have hinj (h : G) : Function.Injective (fun x => markedAct B v hv x h) := by
    rintro (a | ⟨p,i⟩) (b | ⟨q,j⟩) he
    · exact congrArg Sum.inl ((B.translate h).injective (Sum.inl.inj he))
    · contradiction
    · contradiction
    · have hq : p=q := by
        have hp := congrArg Sigma.fst (Sum.inr.inj he)
        apply Subtype.ext
        exact Prod.ext ((B.translate h).injective (congrArg (fun x => x.val.1) hp))
          ((B.translate h).injective (congrArg (fun x => x.val.2) hp))
      subst q
      have hval := congrArg (fun m : Σ p : Anchors A, Fin (v p) => m.2.val) (Sum.inr.inj he)
      exact congrArg Sum.inr (congrArg (Sigma.mk p) (Fin.ext hval))
  refine
    { act := markedAct B v hv
      act_one := ?_
      act_mul := ?_
      act_le_iff := ?_ }
  · rintro (a | ⟨p,i⟩)
    · simp [markedAct,B.act_one]
    · have hp : actedAnchors B p 1 = p := by apply Subtype.ext; simp [actedAnchors,B.act_one]
      exact congrArg Sum.inr (Sigma.ext hp (by
        cases hp
        exact heq_of_eq (Fin.ext rfl)))
  · rintro (a | ⟨p,i⟩) g h
    · simp [markedAct,B.act_mul]
    · have hp : actedAnchors B (actedAnchors B p g) h = actedAnchors B p (g*h) := by
        apply Subtype.ext
        simp [actedAnchors,B.act_mul]
      exact congrArg Sum.inr (Sigma.ext hp (by
        cases hp
        exact heq_of_eq (Fin.ext rfl)))
  · intro x y h
    change MarkedLE (markedAct B v hv x h) (markedAct B v hv y h) ↔ MarkedLE x y
    unfold MarkedLE
    rw [(markedAct_coordinates B v hv x h).2,(markedAct_coordinates B v hv y h).1,B.act_le_iff]
    exact or_congr (hinj h).eq_iff Iff.rfl

theorem marker_action_free (B : RightAction G A) (hB : Free B)
    (v : Anchors A → ℕ) (hv : ∀ p h, v (actedAnchors B p h) = v p) :
    letI := markerOrder v
    Free (markerRightAction B v hv) := by
  intro x h hh
  have he := congrArg lower hh
  rw [(markedAct_coordinates B v hv x h).1] at he
  exact hB (lower x) h he

end Action
end Saf.Scalar
