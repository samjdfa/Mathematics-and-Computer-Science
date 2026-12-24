import Saf.LiftPoset

open scoped BigOperators

namespace Saf

variable {V E G Q : Type*} [Group G] [PartialOrder Q]

def liftMap_to_spinHom (D : RankedDigraph V E G) (S : Set E) (A : RightAction G Q) :
    LiftMap A D.digraph S ≃ SpinHom (liftAction D S) A where
  toFun f :=
    { map := fun x => f.map x.coord
      mono := fun _ _ h => h.elim (fun he => he ▸ le_rfl) (fun hp => f.mono _ _ hp)
      equivariant := fun x g => f.equivariant x.coord g }
  invFun f :=
    { map := fun x => f.map ⟨x⟩
      mono := fun _ _ h => f.mono (Or.inr h)
      equivariant := fun x g => f.equivariant ⟨x⟩ g }
  left_inv f := by cases f; rfl
  right_inv f := SpinHom.ext (funext (fun x => by cases x; rfl))

def onePositionIso (A : RightAction G Q) : SpinIso (layeredAction A 1) A where
  equiv := ⟨Layer.spin,fun x => ⟨x,0⟩,fun x => by cases x; congr; exact Subsingleton.elim _ _,
    fun _ => rfl⟩
  order x y := by
    change x.spin ≤ y.spin ↔ x.spin < y.spin ∨ (x.spin = y.spin ∧ x.position ≤ y.position)
    constructor
    · intro h
      rcases lt_or_eq_of_le h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h,(Subsingleton.elim x.position y.position).le⟩
    · rintro (h | ⟨h,_⟩)
      · exact h.le
      · exact h.le
  action _ _ := rfl

def SpinIso.homEquiv {P Q R : Type*} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
    (A : RightAction G P) {B : RightAction G Q} {C : RightAction G R}
    (e : SpinIso B C) : SpinHom A B ≃ SpinHom A C where
  toFun f := f.push e
  invFun f := f.push e.symm
  left_inv f := SpinHom.ext (funext (fun x => e.equiv.symm_apply_apply _))
  right_inv f := SpinHom.ext (funext (fun x => e.equiv.apply_symm_apply _))

theorem one_position_spinCount [Fintype V] [Fintype Q] [Fintype G]
    (D : RankedDigraph V E G) (S : Set E) (A : RightAction G Q) :
    spinCount A D.digraph S 1 = Fintype.card (SpinHom (liftAction D S) A) := by
  rw [spinCount, Nat.card_congr ((liftMap_to_spinHom D S (layeredAction A 1)).trans
    ((onePositionIso A).homEquiv (liftAction D S))), Nat.card_eq_fintype_card]

/-- In the profile used to recover the table, the copy factor is one
and the spin count is the ordinary free equivariant hom count. -/
theorem table_profile_formula [Fintype V] [Fintype E] [Fintype Q] [Fintype G]
    [DecidableEq E] [DecidableLE Q] {R : Type*} [CommRing R]
    (D : RankedDigraph V E G) (A : RightAction G Q)
    (hsimple : ∀ e f, D.digraph.tail e = D.digraph.tail f → D.digraph.head e = D.digraph.head f → e = f)
    (ℓ : ℕ) (t : R) :
    refined A D.digraph false ℓ 1 1 t 1 =
      ∑ B ∈ ((Finset.univ : Finset E).powerset.filter (fun B => Reduced D.digraph (↑B))),
        (t-1)^B.card * t^(impliedOmissions D.digraph B).card *
          (levelCount D.digraph (↑B) ℓ : R) *
          (Fintype.card (SpinHom (liftAction D (↑B)) A) : R) := by
  classical
  rw [grouped_expansion A D.digraph D.rank D.increases hsimple]
  apply Finset.sum_congr rfl
  intro B _
  rw [selected_count_factor, one_pow, mul_one, one_position_spinCount,Nat.cast_mul]
  ring

section QuotientProfiles

universe u

variable {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → Type u) [∀ i, PartialOrder (P i)] [∀ i, Fintype (P i)]
    (A : ∀ i, RightAction G (P i))

def SpinIso.trans {X Y Z : Type*} [PartialOrder X] [PartialOrder Y] [PartialOrder Z]
    {A : RightAction G X} {B : RightAction G Y} {C : RightAction G Z}
    (e : SpinIso A B) (f : SpinIso B C) : SpinIso A C where
  equiv := e.equiv.trans f.equiv
  order x y := (f.order _ _).trans (e.order x y)
  action x g := by
    change f.equiv (e.equiv (A.act x g)) = _
    rw [e.action,f.action]
    rfl

def typeSetoid : Setoid I where
  r i j := Nonempty (SpinIso (A i) (A j))
  iseqv :=
    ⟨fun _ => ⟨⟨Equiv.refl _,fun _ _ => Iff.rfl,fun _ _ => rfl⟩⟩,
      fun _ _ ⟨e⟩ => ⟨e.symm⟩,fun _ _ _ ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev Types := Quotient (typeSetoid P A)

/-- Equal right profiles determine the coefficient of each type even
when the initial sum lists the same type several times. -/
theorem grouped_profile_injective (a : I → ℚ) (N : ℕ)
    (hfree : ∀ i, Free (A i)) (hsize : ∀ i, Fintype.card (P i) ≤ N)
    (h : ∀ (T : Type u) [PartialOrder T] [Fintype T] (B : RightAction G T),
      Free B → Fintype.card T ≤ N →
      (∑ i : I, a i * (Fintype.card (SpinHom (A i) B) : ℚ)) = 0) :
    ∀ q : Types P A, ∑ i ∈ Finset.univ.filter (fun i => Quotient.mk (typeSetoid P A) i = q), a i = 0 := by
  classical
  let τ : I → Types P A := Quotient.mk _
  let rep : Types P A → I := Quotient.out
  letI : Fintype (Types P A) := Fintype.ofFinite _
  let coeff (q : Types P A) := ∑ i ∈ Finset.univ.filter (fun i => τ i = q), a i
  have eqType (i : I) : Nonempty (SpinIso (A i) (A (rep (τ i)))) :=
    Quotient.exact ((Quotient.out_eq (τ i)).symm)
  have hinj (q r : Types P A) (he : Nonempty (SpinIso (A (rep q)) (A (rep r)))) : q = r :=
    (Quotient.out_eq q).symm.trans ((Quotient.sound he).trans (Quotient.out_eq r))
  have hprofile (T : Type u) [PartialOrder T] [Fintype T] (B : RightAction G T)
      (hB : Free B) (hT : Fintype.card T ≤ N) :
      (∑ q : Types P A, coeff q * (Fintype.card (SpinHom (A (rep q)) B) : ℚ)) = 0 := by
    have hhom (i : I) : Fintype.card (SpinHom (A i) B) =
        Fintype.card (SpinHom (A (rep (τ i))) B) := by
      obtain ⟨e⟩ := eqType i
      let f : SpinHom (A i) B ≃ SpinHom (A (rep (τ i))) B :=
        { toFun := fun f =>
            ⟨f.map ∘ e.equiv.symm, fun _ _ h => f.mono ((e.symm.order _ _).mpr h),
              fun x g => by rw [Function.comp_apply,e.symm.action]; exact f.equivariant _ _⟩
          invFun := fun f =>
            ⟨f.map ∘ e.equiv,fun _ _ h => f.mono ((e.order _ _).mpr h),
              fun x g => by rw [Function.comp_apply,e.action]; exact f.equivariant _ _⟩
          left_inv f := SpinHom.ext (funext (fun x => by simp))
          right_inv f := SpinHom.ext (funext (fun x => by simp)) }
      exact Fintype.card_congr f
    simp only [coeff, Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    have hfiber (i : I) :
        (∑ q : Types P A, if τ i = q then a i * (Fintype.card (SpinHom (A (rep q)) B) : ℚ) else 0) =
          a i * (Fintype.card (SpinHom (A i) B) : ℚ) := by
      rw [hhom]
      simp [eq_comm]
    simp only [ite_mul,zero_mul,hfiber]
    exact h T B hB hT
  exact finite_free_profile_injective (P ∘ rep) (fun q => A (rep q)) coeff N
    (fun _ => hfree _) (fun _ => hsize _) hinj hprofile

end QuotientProfiles

/-- The known number of arcs of a reduced type gives the common
nonzero factor (t-1)^b, so the coefficients of the remaining
polynomial are determined individually. -/
theorem table_coefficients {R : Type*} [CommRing R] [IsDomain R]
    (b : ℕ) (p q : R[X])
    (h : (Polynomial.X - 1)^b * p = (Polynomial.X - 1)^b * q) :
    ∀ j, p.coeff j = q.coeff j := by
  have hn : (Polynomial.X - (1 : R[X]))^b ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr Polynomial.X_ne_one)
  have he : p = q := mul_left_cancel₀ hn h
  intro j
  exact congrArg (fun f : R[X] => f.coeff j) he

end Saf
