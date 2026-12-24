import EqualBOrientations.CompleteJoin

namespace EqualBOrientations

open Finset
open scoped BigOperators Classical

noncomputable section

abbrev DigonExterior (m : ℕ) := Bool ⊕ Fin m
abbrev DigonGraph (m : ℕ) := GadgetVertex ⊕ DigonExterior m

def digonExtraArc {m : ℕ} : DigonExterior m → DigonExterior m → Bool
  | .inl a, .inl b => a != b
  | .inr _, .inl b => !b
  | _, _ => false

def isTerminal : GadgetVertex → Bool
  | .inr _ => true
  | _ => false

def exteriorToOld {m : ℕ} : DigonExterior m → Bool → Bool
  | .inl false, b => b
  | _, _ => false

def digonArc {m : ℕ} (d : Bool) : DigonGraph m → DigonGraph m → Bool :=
  cutArc (gadgetArc d) digonExtraArc isTerminal (fun _ _ => false) exteriorToOld

private theorem terminalWeighted_gadget_identity {Q A : Type*}
    [Fintype Q] [CommSemiring A] (M : Q → Q → A) (x z : Q → A) (d : Bool) :
    colorPartition (gadgetArc d) M (fun v => if isTerminal v then x * z else x) =
      ∑ p : Q × Q, z p.1 * z p.2 * conditionedSum M x x x p.1 p.2 *
        (if d then M p.1 p.2 else M p.2 p.1) := by
  unfold colorPartition conditionedSum
  simp only [mul_sum, sum_mul, ← Fintype.sum_prod_type]
  apply Fintype.sum_equiv gadgetColorEquiv
  intro f
  have weight :
      (∏ v : GadgetVertex, (if isTerminal v then x * z else x) (f v)) =
        (∏ v : GadgetVertex, classWeight x x x v (f v)) *
          z (f (terminal false)) * z (f (terminal true)) := by
    simp only [GadgetVertex, Fintype.prod_sum_type, Fintype.prod_bool, isTerminal, Pi.mul_apply,
      terminal, classWeight, sourceWeight, prod_mul_distrib]
    ac_rfl
  rw [weight, vertex_product_frame, frame_arcs_product]
  unfold conditionedWeight frameWeight
  change _ =
    z (f (terminal false)) * z (f (terminal true)) *
      ((∏ a : FrameSource, sourceWeight x x a (f (.inl (.inl a)))) *
        (∏ b : FrameSink, x (f (.inl (.inr b)))) *
        (∏ a : FrameSource, ∏ b : FrameSink,
          if frameArc a b then M (f (.inl (.inl a))) (f (.inl (.inr b))) else 1) *
        terminalWeight M (f (terminal false)) (f (terminal true)) (fun k => f (rootVertex k)) *
        x (f (terminal false)) * x (f (terminal true))) *
      (if d then M (f (terminal false)) (f (terminal true)) else M (f (terminal true)) (f (terminal false)))
  ac_rfl

/-- The exterior sends one identical extra factor to each terminal.
This preserves the terminal-swap cancellation for every palette. -/
theorem digon_partition_eq {Q A : Type*} [Fintype Q] [LinearOrder Q] [CommSemiring A]
    (m : ℕ) (y z : A) (x : Q → A) :
    colorPartition (digonArc (m := m) true) (comparisonWeight y z) (fun _ => x) =
    colorPartition (digonArc (m := m) false) (comparisonWeight y z) (fun _ => x) := by
  unfold digonArc
  rw [partition_cut_slice, partition_cut_slice]
  apply sum_congr rfl
  intro f _
  congr 1
  let M := comparisonWeight (Q := Q) y z
  let u : Q → A := fun c => M (f (.inl false)) c
  have hw (i : GadgetVertex) :
      insideWeight M x f (fun _ _ => false) exteriorToOld (isTerminal i) =
        if isTerminal i then x * u else x := by
    funext c
    rcases i with i | b <;>
      simp [insideWeight, DigonExterior, Fintype.prod_sum_type, Fintype.prod_bool,
        isTerminal, exteriorToOld, u, Pi.mul_apply]
  simp_rw [hw]
  rw [terminalWeighted_gadget_identity, terminalWeighted_gadget_identity]
  simp only [if_true, Bool.false_eq_true, if_false]
  apply oneArc_partition_eq M (fun s t => u s * u t * conditionedSum M x x x s t)
  intro s t _
  rw [conditioned_comparison_swap y z x x x s t, mul_comm (u s) (u t)]

theorem digon_BSeries_eq (m : ℕ) :
    directedBSeries (digonArc (m := m) true) = directedBSeries (digonArc (m := m) false) := by
  apply BSeries.ext_palette
  intro q
  exact digon_partition_eq m
    (MvPolynomial.X (.inr false) : MvPolynomial (Fin q ⊕ Bool) ℕ)
    (MvPolynomial.X (.inr true)) (fun c => MvPolynomial.X (.inl c))

def digonPotential {m : ℕ} (d : Bool) : DigonGraph m → ℕ
  | .inl a => 2 + gadgetLevel d a
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

private theorem digon_potential_arc {m : ℕ} (d : Bool) {a b : DigonGraph m}
    (h : digonArc d a b = true) :
    digonPotential d a ≤ digonPotential d b ∧
      (digonPotential d a = digonPotential d b → ∃ k : Bool, a = .inr (.inl k) ∧ b = .inr (.inl (!k))) := by
  rcases a with a | (a | a) <;> rcases b with b | (b | b)
  · have hh := gadgetArc_level d a b h
    simp only [digonPotential]
    exact ⟨by omega, by omega⟩
  · simp [digonArc, cutArc] at h
  · simp [digonArc, cutArc] at h
  · simp [digonPotential]
  · cases a <;> cases b <;> simp_all [digonArc, cutArc, digonExtraArc, digonPotential]
  · simp [digonArc, cutArc, digonExtraArc] at h
  · cases a <;> simp [digonArc, cutArc, exteriorToOld] at h
  · simp [digonPotential]
  · simp [digonArc, cutArc, digonExtraArc] at h

/-- An arc is on a directed cycle exactly when it is one of the
two designated opposite arcs. In particular there is one digon
and no directed cycle with three or more distinct vertices. -/
theorem digon_cycle_edges {m : ℕ} (d : Bool) (a b : DigonGraph m) :
    (digonArc d a b = true ∧ Relation.ReflTransGen (fun x y => digonArc d x y = true) b a) ↔
      ∃ k : Bool, a = .inr (.inl k) ∧ b = .inr (.inl (!k)) := by
  constructor
  · rintro ⟨he, hp⟩
    have hmono : digonPotential d b ≤ digonPotential d a := by
      induction hp with
      | refl => exact le_rfl
      | tail _ h ih => exact ih.trans (digon_potential_arc d h).1
    exact (digon_potential_arc d he).2 (le_antisymm (digon_potential_arc d he).1 hmono)
  · rintro ⟨k, rfl, rfl⟩
    cases k <;> exact ⟨rfl, Relation.ReflTransGen.single rfl⟩

private def oldRegion {m : ℕ} (d : Bool) (a : DigonGraph m) : Prop :=
  (¬ ∃ b, digonArc d a b = true ∧ digonArc d b a = true) ∧
  (¬ ∃ b, digonArc d a b = true ∧
    ∃ c, digonArc d b c = true ∧ digonArc d c b = true)

private theorem old_region_iff {m : ℕ} (d : Bool) (a : DigonGraph m) :
    oldRegion d a ↔ ∃ v, a = Sum.inl v := by
  constructor
  · intro h
    rcases a with a | (b | j)
    · exact ⟨a, rfl⟩
    · exact (h.1 ⟨.inr (.inl (!b)), by cases b <;> decide, by cases b <;> decide⟩).elim
    · exact (h.2 ⟨.inr (.inl false), rfl, .inr (.inl true), rfl, rfl⟩).elim
  · rintro ⟨v, rfl⟩
    constructor
    · rintro ⟨z, h₁,h₂⟩
      obtain ⟨_, he, _⟩ := (digon_cycle_edges d _ _).1 ⟨h₁, Relation.ReflTransGen.single h₂⟩
      cases he
    · rintro ⟨z, hz, w, h₁, h₂⟩
      obtain ⟨k, rfl, _⟩ := (digon_cycle_edges d _ _).1 ⟨h₁, Relation.ReflTransGen.single h₂⟩
      simp [digonArc, cutArc] at hz

private theorem old_region_iso {m : ℕ} {d e : Bool} (f : Equiv.Perm (DigonGraph m))
    (hf : ∀ a b, digonArc d (f a) (f b) = digonArc e a b) (x : DigonGraph m) :
    oldRegion d (f x) ↔ oldRegion e x := by
  unfold oldRegion
  constructor
  · intro hx
    exact ⟨fun ⟨y, h₁, h₂⟩ => hx.1 ⟨f y, (hf x y).trans h₁, (hf y x).trans h₂⟩,
      fun ⟨y, h₁, z, h₂, h₃⟩ => hx.2 ⟨f y, (hf x y).trans h₁, f z, (hf y z).trans h₂, (hf z y).trans h₃⟩⟩
  · intro hx
    constructor
    · rintro ⟨y, h₁, h₂⟩
      obtain ⟨y, rfl⟩ := f.surjective y
      exact hx.1 ⟨y, (hf x y).symm.trans h₁, (hf y x).symm.trans h₂⟩
    · rintro ⟨y, h₁, z, h₂, h₃⟩
      obtain ⟨y, rfl⟩ := f.surjective y
      obtain ⟨z, rfl⟩ := f.surjective z
      exact hx.2 ⟨y, (hf x y).symm.trans h₁, z, (hf y z).symm.trans h₂, (hf z y).symm.trans h₃⟩

theorem digon_not_isomorphic (m : ℕ) (f : Equiv.Perm (DigonGraph m)) :
    ¬ ∀ a b, digonArc true (f a) (f b) = digonArc false a b := by
  intro h
  have maps (x : GadgetVertex) : ∃ y, f (.inl x) = .inl y :=
    (old_region_iff true _).1 ((old_region_iso f h _).2 ((old_region_iff false _).2 ⟨x, rfl⟩))
  let g : GadgetVertex → GadgetVertex := fun x => (maps x).choose
  have hg (x : GadgetVertex) : f (.inl x) = .inl (g x) := (maps x).choose_spec
  let e := Equiv.ofBijective g (Finite.bijective_of_injective fun x y he =>
    Sum.inl.inj (f.injective ((hg x).trans ((congrArg Sum.inl he).trans (hg y).symm))))
  apply (gadget_not_iso true e).1
  intro x y
  have he := h (.inl x) (.inl y)
  rw [hg x, hg y] at he
  exact he


private theorem gadget_connected (x y : GadgetVertex) :
    Relation.ReflTransGen (fun a b => gadgetAdj a b = true) x y := by
  classical
  have cardPair : ({x,y} : Finset GadgetVertex).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have third : ∃ z : GadgetVertex, z ≠ x ∧ z ≠ y := by
    by_contra! h
    have cover : (univ : Finset GadgetVertex) ⊆ {x,y} := by
      intro z _
      simpa using h z
    have hc := card_le_card cover
    rw [card_univ, gadget_card] at hc
    omega
  obtain ⟨a,hx,hy⟩ := third
  have hx' : x ∉ ({a,a} : Finset GadgetVertex) := by simp [Ne.symm hx]
  have hy' : y ∉ ({a,a} : Finset GadgetVertex) := by simp [Ne.symm hy]
  have p := gadget_connected_after_two a a hx' hy'
  induction p with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact ih.tail h.2.2

def digonAdj {m : ℕ} (d : Bool) (x y : DigonGraph m) : Bool :=
  digonArc d x y || digonArc d y x

theorem digon_connected {m : ℕ} (d : Bool) (a b : DigonGraph m) :
    Relation.ReflTransGen (fun x y => digonAdj d x y = true) a b := by
  let p : DigonGraph m := .inr (.inl false)
  let rel (x y : DigonGraph m) : Prop := digonAdj d x y = true
  have symm {x y} (h : rel x y) : rel y x := (Bool.or_comm _ _).trans h
  have reverse {x y} (h : Relation.ReflTransGen rel x y) : Relation.ReflTransGen rel y x := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih => exact (Relation.ReflTransGen.single (symm h)).trans ih
  have toP (x : DigonGraph m) : Relation.ReflTransGen rel x p := by
    rcases x with x | (b | j)
    · have hw := gadget_connected x (terminal false)
      have h' : Relation.ReflTransGen rel (Sum.inl x) (Sum.inl (terminal false)) := by
        induction hw with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ h ih =>
            apply ih.tail
            change (gadgetArc d _ _ || gadgetArc d _ _) = true
            rwa [gadget_underlying]
      exact h'.tail rfl
    · cases b
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single rfl
    · exact Relation.ReflTransGen.single rfl
  exact (toP a).trans (reverse (toP b))

private theorem gadget_diff_exact :
    ∀ x y : GadgetVertex, gadgetArc true x y ≠ gadgetArc false x y ↔
      (x = terminal false ∧ y = terminal true) ∨ (x = terminal true ∧ y = terminal false) := by decide

theorem digon_arc_difference {m : ℕ} (x y : DigonGraph m) :
    digonArc true x y ≠ digonArc false x y ↔
      (x = .inl (terminal false) ∧ y = .inl (terminal true)) ∨
      (x = .inl (terminal true) ∧ y = .inl (terminal false)) := by
  rcases x with x | x <;> rcases y with y | y
  · simpa [digonArc, cutArc] using gadget_diff_exact x y
  · simp [digonArc, cutArc]
  · simp [digonArc, cutArc]
  · simp [digonArc, cutArc]

theorem digon_vertex_count (m : ℕ) : Fintype.card (DigonGraph m) = 23 + m := by
  simp [DigonGraph, DigonExterior, gadget_card, Nat.add_assoc, Nat.add_comm]

/-- The family realizes every order from 23 onward and differs only
on the two directions of one underlying edge. -/
theorem digon_family (m : ℕ) :
    Fintype.card (DigonGraph m) = 23 + m ∧
    (∀ d : Bool, ∀ x y : DigonGraph m,
      Relation.ReflTransGen (fun a b => digonAdj d a b = true) x y) ∧
    directedBSeries (digonArc (m := m) true) = directedBSeries (digonArc (m := m) false) ∧
    (∀ e : Equiv.Perm (DigonGraph m), ¬ ∀ x y, digonArc true (e x) (e y) = digonArc false x y) ∧
    (∀ d : Bool, ∀ x y : DigonGraph m,
      digonArc d x y = true ∧ Relation.ReflTransGen (fun a b => digonArc d a b = true) y x ↔
        ∃ k : Bool, x = .inr (.inl k) ∧ y = .inr (.inl (!k))) ∧
    (∀ x y : DigonGraph m, digonArc true x y ≠ digonArc false x y ↔
      (x = .inl (terminal false) ∧ y = .inl (terminal true)) ∨
      (x = .inl (terminal true) ∧ y = .inl (terminal false))) :=
  ⟨digon_vertex_count m, digon_connected, digon_BSeries_eq m,
    digon_not_isomorphic m, digon_cycle_edges, digon_arc_difference⟩

end
end EqualBOrientations
