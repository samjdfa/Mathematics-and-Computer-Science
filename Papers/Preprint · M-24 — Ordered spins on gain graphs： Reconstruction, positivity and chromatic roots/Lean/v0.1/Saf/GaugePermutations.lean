import Saf.ComponentMonomials

namespace Saf.Scalar

variable {V G : Type*} [Group G]

private def spinMove (x : V × G) (g : G) : V × G := (x.1,x.2*g)

/-- Permutations of sheets commuting with the free right action.
Their order is |G|^|V| times |V|!. -/
def gaugePermutations (V G : Type*) [Group G] : Subgroup (Equiv.Perm (V × G)) where
  carrier := {f | ∀ x g, f (spinMove x g) = spinMove (f x) g}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro f h hf hh x g
    change f (h (spinMove x g)) = spinMove (f (h x)) g
    rw [hh,hf]
  inv_mem' := by
    intro f hf x g
    change f.symm (spinMove x g) = spinMove (f.symm x) g
    apply f.injective
    rw [Equiv.apply_symm_apply,hf,Equiv.apply_symm_apply]

namespace GaugePermutations

abbrev Gauge (V G : Type*) [Group G] := ↥(gaugePermutations V G)

private theorem at_spin (f : Gauge V G) (x : V) (g : G) :
    f.val (x,g) = ((f.val (x,1)).1,(f.val (x,1)).2*g) := by
  simpa [spinMove] using f.property (x,1) g

def vertices (f : Gauge V G) : Equiv.Perm V where
  toFun x := (f.val (x,1)).1
  invFun x := (f.val.symm (x,1)).1
  left_inv x := by
    let y := f.val (x,1)
    have h := congrArg Prod.fst (at_spin f⁻¹ y.1 y.2)
    change (f.val.symm (y.1,y.2)).1 = (f.val.symm (y.1,1)).1 at h
    rw [Prod.eta] at h
    exact h.symm.trans (by simp [y])
  right_inv x := by
    let y := f.val.symm (x,1)
    have h := congrArg Prod.fst (at_spin f y.1 y.2)
    rw [Prod.eta] at h
    exact h.symm.trans (by simp [y])

def multiplier (f : Gauge V G) (x : V) : G := (f.val (x,1)).2

theorem image (f : Gauge V G) (x : V) (g : G) :
    f.val (x,g) = (vertices f x,multiplier f x*g) :=
  at_spin f x g

def fromData (σ : Equiv.Perm V) (h : V → G) : Gauge V G := by
  let f : Equiv.Perm (V × G) :=
    ⟨fun x => (σ x.1,h x.1*x.2),
      fun y => (σ.symm y.1,(h (σ.symm y.1))⁻¹*y.2),
      by rintro ⟨x,g⟩; simp [mul_assoc], by rintro ⟨x,g⟩; simp [mul_assoc]⟩
  exact ⟨f,fun x g => by simp [f,spinMove,mul_assoc]⟩

def dataEquiv : Gauge V G ≃ (Equiv.Perm V) × (V → G) where
  toFun f := (vertices f,multiplier f)
  invFun x := fromData x.1 x.2
  left_inv f := by
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨x,g⟩
    exact (image f x g).symm
  right_inv x := by
    apply Prod.ext
    · apply Equiv.ext
      intro v
      rfl
    · funext v
      simp [multiplier,fromData]

noncomputable instance [Fintype V] [Fintype G] : Fintype (Gauge V G) :=
  Fintype.ofEquiv _ dataEquiv.symm

theorem card_gauge [Fintype V] [Fintype G] :
    Fintype.card (Gauge V G) = (Fintype.card G)^(Fintype.card V)*(Fintype.card V)! := by
  classical
  rw [Fintype.card_congr (dataEquiv (V := V) (G := G)),Fintype.card_prod,Fintype.card_perm,
    Fintype.card_fun,mul_comm]

/-- Even without choosing a graph presentation, the stabilizer of
any binary relation on the free sheets is a finite subgroup. -/
def relationStabilizer (R : V × G → V × G → Prop) : Subgroup (Gauge V G) where
  carrier := {f | ∀ x y, R (f.val x) (f.val y) ↔ R x y}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := by
    intro f h hf hh x y
    exact (hf (h.val x) (h.val y)).trans (hh x y)
  inv_mem' := by
    intro f hf x y
    simpa only [Equiv.apply_symm_apply] using (hf (f.val.symm x) (f.val.symm y)).symm

theorem card_relationStabilizer_dvd [Fintype V] [Fintype G] (R : V × G → V × G → Prop) :
    Nat.card (relationStabilizer R) ∣
      (Fintype.card G)^(Fintype.card V)*(Fintype.card V)! := by
  classical
  rw [← card_gauge (V := V) (G := G),← Nat.card_eq_fintype_card]
  exact Subgroup.card_subgroup_dvd_card _

/-- Primes larger than the number of sheets and vertices cannot
cancel a stabilizer coset count in a full-row coefficient. -/
theorem stabilizer_cast_ne_zero [Fintype V] [Fintype G] (R : V × G → V × G → Prop)
    (p : ℕ) (hp : p.Prime) (hq : Fintype.card G < p) (hv : Fintype.card V < p) :
    (Nat.card (relationStabilizer R) : ZMod p) ≠ 0 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  intro h
  have hdiv : p ∣ Nat.card (relationStabilizer R) := by
    have hz := congrArg ZMod.val h
    rw [ZMod.val_natCast,ZMod.val_zero] at hz
    exact Nat.dvd_of_mod_eq_zero hz
  have hf := hdiv.trans (card_relationStabilizer_dvd R)
  rcases (hp.dvd_mul.mp hf) with hq' | hv'
  · have hq'' := hp.dvd_of_dvd_pow hq'
    have hp' := Nat.le_of_dvd (Fintype.card_pos_iff.mpr ⟨(1:G)⟩) hq''
    omega
  · exact (Nat.not_le_of_gt hv) (hp.dvd_factorial.mp hv')

end GaugePermutations
end Saf.Scalar
