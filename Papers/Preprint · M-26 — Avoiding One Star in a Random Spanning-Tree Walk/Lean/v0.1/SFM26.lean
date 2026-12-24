namespace SFM26

universe u v w
variable {Guard : Type u} {Tree : Type v}

inductive Reach {State : Type w} (step : State → State → Prop) : State → State → Prop
  | refl (x) : Reach step x x
  | next {x y z} : step x y → Reach step y z → Reach step x z

theorem Reach.trans {State : Type w} {step : State → State → Prop} {x y z : State}
    (first : Reach step x y) (second : Reach step y z) : Reach step x z := by
  induction first with
  | refl => exact second
  | next edge _ ih => exact .next edge (ih second)

/-- Routes along the link graph carry between any tree in the initial fibre
and any tree in the terminal fibre. This is the reachability part of the
connected-families argument, before incorporating transition probabilities. -/
theorem lift_link_route (inFibre : Guard → Tree → Prop) (link : Guard → Guard → Prop)
    (step : Guard × Tree → Guard × Tree → Prop)
    (within : ∀ {g x y}, inFibre g x → inFibre g y → Reach step (g, x) (g, y))
    (shared : ∀ {g h}, link g h → ∃ t, inFibre g t ∧ inFibre h t)
    (switch : ∀ {g h t}, link g h → inFibre g t → inFibre h t → step (g, t) (h, t))
    {g h : Guard} (route : Reach link g h) :
    ∀ {x y}, inFibre g x → inFibre h y → Reach step (g, x) (h, y) := by
  induction route with
  | refl => exact within
  | next edge _ ih =>
    intro x y hx hy
    obtain ⟨t, ht, ht'⟩ := shared edge
    exact (within hx ht).trans (.next (switch edge ht ht') (ih ht' hy))

/-- A blocker motion is an adjacency-respecting bijection on the two
source and destination sets, represented by subtypes when needed. -/
structure Motion {A : Type u} {B : Type v} (adjacent : A → B → Prop) where
  assign : A → B
  restore : B → A
  restore_assign : ∀ a, restore (assign a) = a
  assign_restore : ∀ b, assign (restore b) = b
  respects : ∀ a, adjacent a (assign a)

def Motion.reverse {A : Type u} {B : Type v} {adjacent : A → B → Prop}
    (motion : Motion adjacent) : Motion (fun b a => adjacent a b) where
  assign := motion.restore
  restore := motion.assign
  restore_assign := motion.assign_restore
  assign_restore := motion.restore_assign
  respects b := by
    have allowed := motion.respects (motion.restore b)
    rw [motion.assign_restore b] at allowed
    exact allowed

/-- A partition into adjacent pairs gives a motion to the same guard via
the involution that swaps each pair. -/
def pairSwap {A : Type u} {adjacent : A → A → Prop} (mate : A → A)
    (back : ∀ a, mate (mate a) = a) (touches : ∀ a, adjacent a (mate a)) :
    Motion adjacent :=
  ⟨mate, mate, back, back, touches⟩

end SFM26
