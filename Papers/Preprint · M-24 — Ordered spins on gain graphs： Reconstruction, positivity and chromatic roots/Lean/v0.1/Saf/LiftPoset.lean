import Saf.DualityWitness

namespace Saf

variable {V E G : Type*} [Group G]

structure RankedDigraph (V E G : Type*) where
  digraph : GainDigraph V E G
  rank : V → ℕ
  increases : ∀ e, rank (digraph.tail e) < rank (digraph.head e)

structure Lifted (D : RankedDigraph V E G) (S : Set E) where
  coord : V × G

variable {D : RankedDigraph V E G} {S : Set E}

private theorem liftLess_trans {x y z : V × G}
    (hxy : LiftLess D.digraph S x y) (hyz : LiftLess D.digraph S y z) :
    LiftLess D.digraph S x z := by
  obtain ⟨n,hn,p⟩ := hxy
  obtain ⟨m,hm,q⟩ := hyz
  exact ⟨n+m,by omega,p.append q⟩

private theorem liftLess_rank {x y : V × G} (h : LiftLess D.digraph S x y) :
    D.rank x.1 < D.rank y.1 := by
  obtain ⟨n,hn,p⟩ := h
  obtain ⟨g,hg,_⟩ := LiftArc.project p
  exact (hg.rank_bounds D.rank D.increases).2 hn

instance : PartialOrder (Lifted D S) where
  le x y := x = y ∨ LiftLess D.digraph S x.coord y.coord
  le_refl _ := Or.inl rfl
  le_trans x y z h g := by
    rcases h with rfl | h <;> rcases g with rfl | g
    · exact Or.inl rfl
    · exact Or.inr g
    · exact Or.inr h
    · exact Or.inr (liftLess_trans h g)
  le_antisymm x y h g := by
    rcases h with rfl | h
    · rfl
    · rcases g with rfl | g
      · rfl
      · exact (Nat.lt_asymm (liftLess_rank h) (liftLess_rank g)).elim

instance [Fintype V] [Fintype G] : Fintype (Lifted D S) :=
  Fintype.ofEquiv (V × G) ⟨Lifted.mk,Lifted.coord,fun _ => rfl,fun _ => rfl⟩

private theorem translate_walk (g : G) {x y : V × G} {n : ℕ}
    (h : WalkLength (LiftArc D.digraph S) x y n) :
    WalkLength (LiftArc D.digraph S) (x.1,x.2*g) (y.1,y.2*g) n := by
  induction h with
  | nil => exact .nil _
  | @cons x y z n he p ih =>
    obtain ⟨e,he,ht,hh,hg⟩ := he
    exact .cons ⟨e,he,ht,hh,by rw [hg,mul_assoc]⟩ ih

private theorem translate_less (g : G) {x y : V × G} :
    LiftLess D.digraph S (x.1,x.2*g) (y.1,y.2*g) ↔ LiftLess D.digraph S x y := by
  constructor
  · rintro ⟨n,hn,h⟩
    exact ⟨n,hn,by simpa only [Prod.fst,Prod.snd,mul_assoc,mul_inv_cancel,mul_one,Prod.eta]
      using translate_walk g⁻¹ h⟩
  · rintro ⟨n,hn,h⟩
    exact ⟨n,hn,translate_walk g h⟩

/-- Right multiplication in the second coordinate preserves the
lifted order and acts freely. -/
def liftAction (D : RankedDigraph V E G) (S : Set E) : RightAction G (Lifted D S) where
  act x g := ⟨(x.coord.1,x.coord.2*g)⟩
  act_one x := by cases x; simp
  act_mul x g h := by cases x; simp [mul_assoc]
  act_le_iff x y g := by
    change (_ ∨ _) ↔ (_ ∨ _)
    have heq : (⟨(x.coord.1,x.coord.2*g)⟩ : Lifted D S) = ⟨(y.coord.1,y.coord.2*g)⟩ ↔ x = y := by
      constructor
      · intro h
        cases x with
        | mk x =>
          cases y with
          | mk y =>
            have he := congrArg Lifted.coord h
            have hxy : x = y := Prod.ext (congrArg Prod.fst he)
              (mul_right_cancel (congrArg Prod.snd he))
            cases hxy
            rfl
      · rintro rfl; rfl
    exact or_congr heq (translate_less g)

theorem liftAction_free (D : RankedDigraph V E G) (S : Set E) : Free (liftAction D S) := by
  intro x g h
  have he : x.coord.2 * g = x.coord.2 * 1 := by
    rw [mul_one]
    exact congrArg (fun x : Lifted D S => x.coord.2) h
  exact mul_left_cancel he

section Orbits

variable {Q : Type*} [PartialOrder Q]

def OrbitSetoid (A : RightAction G Q) : Setoid Q where
  r := fun x y => ∃ g, A.act x g = y
  iseqv :=
    ⟨fun x => ⟨1,A.act_one x⟩,
      fun x y h => by
        obtain ⟨g,hg⟩ := h
        exact ⟨g⁻¹,by rw [← hg,A.act_mul,mul_inv_cancel,A.act_one]⟩,
      fun x y z h h' => by
        obtain ⟨g,hg⟩ := h
        obtain ⟨k,hk⟩ := h'
        exact ⟨g*k,by rw [← A.act_mul,hg,hk]⟩⟩

abbrev Orbits (A : RightAction G Q) := Quotient (OrbitSetoid A)

/-- Choosing one point per orbit identifies any free action with
the product of its orbit set and the right-regular action. -/
noncomputable def freeOrbitCoordinates (A : RightAction G Q) (hf : Free A) :
    (Orbits A × G) ≃ Q := by
  classical
  let r : Orbits A → Q := Quotient.out
  have hr (i : Orbits A) : Quotient.mk (OrbitSetoid A) (r i) = i := Quotient.out_eq i
  let f (p : Orbits A × G) := A.act (r p.1) p.2
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    have horbit (p : Orbits A × G) : Quotient.mk (OrbitSetoid A) (f p) = p.1 :=
      (Quotient.sound (show (OrbitSetoid A).r (r p.1) (f p) from ⟨p.2,rfl⟩)).symm.trans (hr p.1)
    have h1 : x.1 = y.1 :=
      (horbit x).symm.trans ((congrArg (Quotient.mk (OrbitSetoid A)) h).trans (horbit y))
    have h' : A.act (r x.1) x.2 = A.act (r x.1) y.2 := by simpa only [f, ← h1] using h
    have hg : A.act (r x.1) (x.2*y.2⁻¹) = r x.1 := by
      rw [← A.act_mul,h',A.act_mul,mul_inv_cancel,A.act_one]
    have hk := hf _ _ hg
    exact Prod.ext h1 ((mul_inv_eq_one.mp hk))
  · intro x
    let i := Quotient.mk (OrbitSetoid A) x
    have he : Quotient.mk (OrbitSetoid A) (r i) = Quotient.mk (OrbitSetoid A) x := hr i
    obtain ⟨g,hg⟩ := Quotient.exact he
    exact ⟨(i,g),hg⟩

theorem free_card [Finite Q] [Finite G] (A : RightAction G Q) (hf : Free A) :
    Nat.card Q = Nat.card (Orbits A) * Nat.card G := by
  rw [← Nat.card_congr (freeOrbitCoordinates A hf), Nat.card_prod]

end Orbits

/-- For the regular lift, the orbits are the original vertices. -/
def liftedOrbits (D : RankedDigraph V E G) (S : Set E) :
    Orbits (liftAction D S) ≃ V where
  toFun := Quotient.lift (fun x => x.coord.1) (fun x y h => by
    obtain ⟨g,hg⟩ := h
    exact congrArg (fun p : Lifted D S => p.coord.1) hg)
  invFun v := Quotient.mk _ ⟨(v,1)⟩
  left_inv q := by
    refine Quotient.inductionOn q (fun x => ?_)
    exact Quotient.sound ⟨x.coord.2,by cases x; simp [liftAction]⟩
  right_inv _ := rfl

end Saf
