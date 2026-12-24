import Mathlib

open scoped BigOperators

namespace Saf

/-- An edge-indexed gain digraph. Reversal and the spin counts below
apply in particular to the manuscript's simple acyclic inputs. -/
structure GainDigraph (V E G : Type*) where
  tail : E → V
  head : E → V
  gain : E → G

def GainDigraph.reverse {V E G : Type*} [Group G] (D : GainDigraph V E G) :
    GainDigraph V E G := ⟨D.head, D.tail, fun e => (D.gain e)⁻¹⟩

/-- The order-preserving right action of the gain group on spins. -/
structure RightAction (G Q : Type*) [Group G] [PartialOrder Q] where
  act : Q → G → Q
  act_one : ∀ x, act x 1 = x
  act_mul : ∀ x g h, act (act x g) h = act x (g * h)
  act_le_iff : ∀ x y g, act x g ≤ act y g ↔ x ≤ y

structure Duality {G Q : Type*} [Group G] [PartialOrder Q] (A : RightAction G Q) where
  equiv : Q ≃ Q
  order : ∀ x y, equiv x ≤ equiv y ↔ y ≤ x
  equivariant : ∀ x g, equiv (A.act x g) = A.act (equiv x) g

variable {V E G Q : Type*} [Group G] [PartialOrder Q]

def RightAction.translate (A : RightAction G Q) (g : G) : Q ≃ Q where
  toFun x := A.act x g
  invFun x := A.act x g⁻¹
  left_inv x := by
    change A.act (A.act x g) g⁻¹ = x
    rw [A.act_mul, mul_inv_cancel, A.act_one]
  right_inv x := by
    change A.act (A.act x g⁻¹) g = x
    rw [A.act_mul, inv_mul_cancel, A.act_one]

/-- Level, palette copy, base spin, and position. -/
abbrev Label (Q : Type*) (ℓ k m : ℕ) := Fin ℓ × Fin k × Q × Fin m

namespace Label

variable {ℓ k m : ℕ}

def level (x : Label Q ℓ k m) := x.1
def copy (x : Label Q ℓ k m) := x.2.1
def spin (x : Label Q ℓ k m) := x.2.2.1
def position (x : Label Q ℓ k m) := x.2.2.2

private def revFin (n : ℕ) : Fin n ≃ Fin n :=
  ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

def reverseEquiv (τ : Q ≃ Q) : Label Q ℓ k m ≃ Label Q ℓ k m :=
  (revFin ℓ).prodCongr ((Equiv.refl (Fin k)).prodCongr (τ.prodCongr (revFin m)))

@[simp] theorem level_reverse (τ : Q ≃ Q) (x : Label Q ℓ k m) :
    (reverseEquiv τ x).level = x.level.rev := rfl
@[simp] theorem copy_reverse (τ : Q ≃ Q) (x : Label Q ℓ k m) :
    (reverseEquiv τ x).copy = x.copy := rfl
@[simp] theorem spin_reverse (τ : Q ≃ Q) (x : Label Q ℓ k m) :
    (reverseEquiv τ x).spin = τ x.spin := rfl
@[simp] theorem position_reverse (τ : Q ≃ Q) (x : Label Q ℓ k m) :
    (reverseEquiv τ x).position = x.position.rev := rfl

end Label

def positionTest {m : ℕ} (strict : Bool) (x y : Q) (i j : Fin m) : Prop :=
  x < y ∨ (x = y ∧ if strict then i < j else i ≤ j)

def successful {ℓ k m : ℕ} (A : RightAction G Q) (strict : Bool) (g : G)
    (x y : Label Q ℓ k m) : Prop :=
  x.level = y.level ∧ x.copy = y.copy ∧
    positionTest strict (A.act x.spin g) y.spin x.position y.position

def intervalSize [Fintype Q] [DecidableLE Q] (x y : Q) : ℕ :=
  Fintype.card {q : Q // x ≤ q ∧ q ≤ y}

def arcInterval [Fintype Q] [DecidableLE Q] {ℓ k m : ℕ}
    (A : RightAction G Q) (D : GainDigraph V E G) (f : V → Label Q ℓ k m) (e : E) : ℕ :=
  intervalSize (A.act (f (D.tail e)).spin (D.gain e)) (f (D.head e)).spin

noncomputable def successes [Fintype E] {ℓ k m : ℕ}
    (A : RightAction G Q) (D : GainDigraph V E G) (strict : Bool)
    (f : V → Label Q ℓ k m) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => successful A strict (D.gain e) (f (D.tail e)) (f (D.head e)))

/-- The refined SAF weight, evaluated at nonnegative integer level,
copy and position parameters and arbitrary weights in a commutative semiring. -/
noncomputable def refined [Fintype V] [Fintype E] [Fintype Q] [DecidableLE Q]
    {R : Type*} [CommSemiring R] (A : RightAction G Q) (D : GainDigraph V E G)
    (strict : Bool) (ℓ k m : ℕ) (t u : R) : R := by
  classical
  exact ∑ f : V → Label Q ℓ k m,
    if ∀ e : E, (f (D.tail e)).level ≤ (f (D.head e)).level then
      t ^ (successes A D strict f).card *
        u ^ (∑ e ∈ successes A D strict f, arcInterval A D f e)
    else 0

private theorem positionTest_reverse {m : ℕ} (e : Q ≃ Q)
    (he : ∀ x y, e x ≤ e y ↔ y ≤ x) (strict : Bool) (x y : Q) (i j : Fin m) :
    positionTest strict (e y) (e x) j.rev i.rev ↔ positionTest strict x y i j := by
  have hlt (x y : Q) : e y < e x ↔ x < y := by simp [lt_iff_le_not_ge, he]
  have heq : e y = e x ↔ x = y := ⟨fun h => (e.injective h).symm, fun h => congrArg e h.symm⟩
  cases strict <;> simp [positionTest, hlt, heq]

private theorem intervalSize_reverse [Fintype Q] [DecidableLE Q] (e : Q ≃ Q)
    (he : ∀ x y, e x ≤ e y ↔ y ≤ x) (x y : Q) :
    intervalSize x y = intervalSize (e y) (e x) := by
  let f : {b : Q // x ≤ b ∧ b ≤ y} ≃ {b : Q // e y ≤ b ∧ b ≤ e x} :=
    { toFun := fun b => ⟨e b, (he _ _).mpr b.property.2, (he _ _).mpr b.property.1⟩
      invFun := fun b => ⟨e.symm b, (he _ _).mp (by simpa using b.property.2),
        (he _ _).mp (by simpa using b.property.1)⟩
      left_inv := fun b => Subtype.ext (e.symm_apply_apply b)
      right_inv := fun b => Subtype.ext (e.apply_symm_apply b) }
  exact Fintype.card_congr f

/-- Apply the duality and then translate by the inverse edge gain.
This is the interval bijection for the reversed edge. -/
private def arcDual (A : RightAction G Q) (τ : Duality A) (g : G) : Q ≃ Q :=
  τ.equiv.trans (A.translate g⁻¹)

private theorem arcDual_order (A : RightAction G Q) (τ : Duality A) (g : G) (x y : Q) :
    arcDual A τ g x ≤ arcDual A τ g y ↔ y ≤ x :=
  (A.act_le_iff _ _ _).trans (τ.order x y)

private theorem arcDual_tail (A : RightAction G Q) (τ : Duality A) (g : G) (x : Q) :
    arcDual A τ g (A.act x g) = τ.equiv x := by
  change A.act (τ.equiv (A.act x g)) g⁻¹ = τ.equiv x
  rw [τ.equivariant, A.act_mul, mul_inv_cancel, A.act_one]

private theorem arcDual_head (A : RightAction G Q) (τ : Duality A) (g : G) (y : Q) :
    arcDual A τ g y = A.act (τ.equiv y) g⁻¹ := rfl

theorem successful_reverse {ℓ k m : ℕ} (A : RightAction G Q) (τ : Duality A) (strict : Bool)
    (g : G) (x y : Label Q ℓ k m) :
    successful A strict g⁻¹ (Label.reverseEquiv τ.equiv y) (Label.reverseEquiv τ.equiv x) ↔
      successful A strict g x y := by
  have ht := positionTest_reverse (arcDual A τ g) (arcDual_order A τ g) strict
    (A.act x.spin g) y.spin x.position y.position
  rw [arcDual_tail, arcDual_head] at ht
  simp only [successful, Label.level_reverse, Label.copy_reverse, Label.spin_reverse,
    Label.position_reverse, Fin.rev_inj, ht]
  exact ⟨fun h => ⟨h.1.symm, h.2.1.symm, h.2.2⟩, fun h => ⟨h.1.symm, h.2.1.symm, h.2.2⟩⟩

/-- The forward implication of the reversal theorem, including both
comparisons and both weights. -/
theorem refined_reverse [Fintype V] [Fintype E] [Fintype Q] [DecidableLE Q]
    {R : Type*} [CommSemiring R] (A : RightAction G Q) (τ : Duality A)
    (D : GainDigraph V E G) (strict : Bool) (ℓ k m : ℕ) (t u : R) :
    refined A D strict ℓ k m t u = refined A D.reverse strict ℓ k m t u := by
  classical
  unfold refined
  refine Fintype.sum_equiv (Equiv.piCongrRight (fun _ : V => Label.reverseEquiv τ.equiv)) _ _ ?_
  intro f
  let f' : V → Label Q ℓ k m := fun v => Label.reverseEquiv τ.equiv (f v)
  change (if ∀ e, (f (D.tail e)).level ≤ (f (D.head e)).level then
    t ^ (successes A D strict f).card * u ^ (∑ e ∈ successes A D strict f, arcInterval A D f e)
    else 0) = (if ∀ e, (f' (D.reverse.tail e)).level ≤ (f' (D.reverse.head e)).level then
    t ^ (successes A D.reverse strict f').card *
      u ^ (∑ e ∈ successes A D.reverse strict f', arcInterval A D.reverse f' e) else 0)
  have hlevels :
      (∀ e, (f' (D.reverse.tail e)).level ≤ (f' (D.reverse.head e)).level) ↔
        (∀ e, (f (D.tail e)).level ≤ (f (D.head e)).level) := by
    simp [f', GainDigraph.reverse]
  have hsuccess : successes A D.reverse strict f' = successes A D strict f := by
    ext e
    simp only [successes, Finset.mem_filter, Finset.mem_univ, true_and]
    exact successful_reverse A τ strict (D.gain e) (f (D.tail e)) (f (D.head e))
  have hinterv : ∀ e, arcInterval A D f e = arcInterval A D.reverse f' e := by
    intro e
    have h := intervalSize_reverse (arcDual A τ (D.gain e)) (arcDual_order A τ (D.gain e))
      (A.act (f (D.tail e)).spin (D.gain e)) (f (D.head e)).spin
    rw [arcDual_tail, arcDual_head] at h
    simpa [arcInterval, GainDigraph.reverse, f'] using h
  by_cases hf : ∀ e, (f (D.tail e)).level ≤ (f (D.head e)).level
  · rw [if_pos hf, if_pos (hlevels.mpr hf), hsuccess]
    have hw : (∑ e ∈ successes A D strict f, arcInterval A D f e) =
        ∑ e ∈ successes A D strict f, arcInterval A D.reverse f' e :=
      Finset.sum_congr rfl (fun e _ => hinterv e)
    rw [hw]
  · rw [if_neg hf, if_neg (fun h => hf (hlevels.mp h))]

end Saf
