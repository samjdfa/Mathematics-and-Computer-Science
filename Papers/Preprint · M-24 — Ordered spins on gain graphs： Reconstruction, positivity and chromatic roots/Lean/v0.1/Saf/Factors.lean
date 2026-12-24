import Saf.Expansion

namespace Saf

variable {V E G Q : Type*} [Group G] [PartialOrder Q]

/-- Undirected connectedness of the selected spanning subgraph. -/
def selectedEdge (D : GainDigraph V E G) (A : Set E) (x y : V) : Prop :=
  ∃ e ∈ A, D.tail e = x ∧ D.head e = y

def componentSetoid (D : GainDigraph V E G) (A : Set E) : Setoid V where
  r := Relation.EqvGen (selectedEdge D A)
  iseqv :=
    ⟨fun x => Relation.EqvGen.refl x,
      fun _ _ h => Relation.EqvGen.symm _ _ h,
      fun _ _ _ h h' => Relation.EqvGen.trans _ _ _ h h'⟩

def Components (D : GainDigraph V E G) (A : Set E) := Quotient (componentSetoid D A)

noncomputable instance [Finite V] (D : GainDigraph V E G) (A : Set E) :
    Fintype (Components D A) := Fintype.ofFinite _

def Ties {T : Type*} (D : GainDigraph V E G) (A : Set E) (f : V → T) : Prop :=
  ∀ e ∈ A, f (D.tail e) = f (D.head e)

theorem Ties.component_constant {T : Type*} {D : GainDigraph V E G} {A : Set E}
    {f : V → T} (ht : Ties D A f) {x y : V} (h : (componentSetoid D A).r x y) :
    f x = f y := by
  change Relation.EqvGen (selectedEdge D A) x y at h
  induction h with
  | rel x y h =>
    obtain ⟨e,he,rfl,rfl⟩ := h
    exact ht e he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Colors in a copy can be chosen independently once for each
component of the selected arcs. -/
def copyChoiceEquiv (D : GainDigraph V E G) (A : Set E) (k : ℕ) :
    {f : V → Fin k // Ties D A f} ≃ (Components D A → Fin k) where
  toFun f := Quotient.lift f.val (fun _ _ h => f.property.component_constant h)
  invFun f := ⟨fun v => f (Quotient.mk _ v), fun e he =>
    congrArg f (Quotient.sound (Relation.EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩))⟩
  left_inv f := Subtype.ext rfl
  right_inv f := funext (fun p => Quotient.inductionOn p (fun _ => rfl))

/-- Directed reachability after allowing each selected edge to be
crossed backwards. Its mutual-reachability quotient is the poset
obtained by contracting selected arcs and then collapsing SCCs. -/
def levelEdge (D : GainDigraph V E G) (A : Set E) (x y : V) : Prop :=
  selectedEdge D Set.univ x y ∨ selectedEdge D A y x

def LevelReach (D : GainDigraph V E G) (A : Set E) :=
  Relation.ReflTransGen (levelEdge D A)

def levelSetoid (D : GainDigraph V E G) (A : Set E) : Setoid V where
  r := fun x y => LevelReach D A x y ∧ LevelReach D A y x
  iseqv :=
    ⟨fun _ => ⟨.refl,.refl⟩,
      fun _ _ h => ⟨h.2,h.1⟩,
      fun _ _ _ h h' => ⟨h.1.trans h'.1,h'.2.trans h.2⟩⟩

def LevelQuotient (D : GainDigraph V E G) (A : Set E) := Quotient (levelSetoid D A)

noncomputable instance [Finite V] (D : GainDigraph V E G) (A : Set E) :
    Fintype (LevelQuotient D A) := Fintype.ofFinite _

def levelLE {D : GainDigraph V E G} {A : Set E} (x y : LevelQuotient D A) : Prop :=
  Quotient.liftOn₂ x y (LevelReach D A) (by
    intro x y x' y' hx hy
    exact propext ⟨fun h => hx.2.trans (h.trans hy.1), fun h => hx.1.trans (h.trans hy.2)⟩)

instance (D : GainDigraph V E G) (A : Set E) : PartialOrder (LevelQuotient D A) where
  le := levelLE
  le_refl x := Quotient.inductionOn x (fun _ => Relation.ReflTransGen.refl)
  le_trans x y z := by
    refine Quotient.inductionOn x (fun x => ?_)
    refine Quotient.inductionOn y (fun y => ?_)
    refine Quotient.inductionOn z (fun z h h' => ?_)
    exact (show LevelReach D A x y from h).trans h'
  le_antisymm x y := by
    refine Quotient.inductionOn x (fun x => ?_)
    refine Quotient.inductionOn y (fun y h h' => ?_)
    exact Quotient.sound ⟨h,h'⟩

def ValidLevels {T : Type*} [Preorder T] (D : GainDigraph V E G) (A : Set E) (f : V → T) : Prop :=
  (∀ e, f (D.tail e) ≤ f (D.head e)) ∧ Ties D A f

theorem ValidLevels.reach_mono {T : Type*} [Preorder T] {D : GainDigraph V E G} {A : Set E}
    {f : V → T} (hf : ValidLevels D A f) {x y : V} (h : LevelReach D A x y) :
    f x ≤ f y := by
  induction h with
  | refl => exact le_rfl
  | tail _ he ih =>
    apply ih.trans
    rcases he with ⟨e,_,rfl,rfl⟩ | ⟨e,he,rfl,rfl⟩
    · exact hf.1 e
    · exact (hf.2 e he).ge

/-- The order-polynomial evaluation for levels counts precisely the
weakly increasing maps on the contraction quotient. -/
def levelChoiceEquiv (D : GainDigraph V E G) (A : Set E) (ℓ : ℕ) :
    {f : V → Fin ℓ // ValidLevels D A f} ≃ (LevelQuotient D A →o Fin ℓ) where
  toFun f :=
    { toFun := Quotient.lift f.val (fun _ _ h =>
        le_antisymm (f.property.reach_mono h.1) (f.property.reach_mono h.2))
      monotone' := by
        intro x y
        refine Quotient.inductionOn x (fun _ => ?_)
        refine Quotient.inductionOn y (fun _ h => ?_)
        exact f.property.reach_mono h }
  invFun f :=
    ⟨fun v => f (Quotient.mk _ v),
      fun e => f.monotone (Relation.ReflTransGen.single (Or.inl ⟨e, trivial,rfl,rfl⟩)),
      fun e he => congrArg f (Quotient.sound
        ⟨Relation.ReflTransGen.single (Or.inl ⟨e,trivial,rfl,rfl⟩),
          Relation.ReflTransGen.single (Or.inr ⟨e,he,rfl,rfl⟩)⟩)⟩
  left_inv f := Subtype.ext rfl
  right_inv f := by
    apply OrderHom.ext
    intro p
    exact Quotient.inductionOn p (fun _ => rfl)

structure Layer (Q : Type*) (m : ℕ) where
  spin : Q
  position : Fin m

instance [Fintype Q] (m : ℕ) : Fintype (Layer Q m) :=
  Fintype.ofEquiv (Q × Fin m) ⟨fun p => ⟨p.1,p.2⟩,fun p => (p.spin,p.position),
    fun _ => rfl, fun _ => rfl⟩

instance (m : ℕ) : PartialOrder (Layer Q m) where
  le x y := positionTest false x.spin y.spin x.position y.position
  le_refl x := Or.inr ⟨rfl,le_rfl⟩
  le_trans x y z hx hy := by
    rcases hx with hx | ⟨hx, hxp⟩ <;> rcases hy with hy | ⟨hy, hyp⟩
    · exact Or.inl (hx.trans hy)
    · exact Or.inl (hx.trans_le hy.le)
    · exact Or.inl (hx.le.trans_lt hy)
    · exact Or.inr ⟨hx.trans hy, hxp.trans hyp⟩
  le_antisymm x y hx hy := by
    rcases hx with hx | ⟨hx, hxp⟩ <;> rcases hy with hy | ⟨hy, hyp⟩
    · exact (lt_asymm hx hy).elim
    · exact (hx.not_ge hy.le).elim
    · exact (hy.not_ge hx.le).elim
    · cases x
      cases y
      congr
      exact le_antisymm hxp hyp

def layeredAction (A : RightAction G Q) (m : ℕ) : RightAction G (Layer Q m) where
  act x g := ⟨A.act x.spin g,x.position⟩
  act_one x := by cases x; simp [A.act_one]
  act_mul x g h := by cases x; simp [A.act_mul]
  act_le_iff x y g := by
    have he : A.act x.spin g = A.act y.spin g ↔ x.spin = y.spin :=
      (A.translate g).injective.eq_iff
    have hl : A.act x.spin g < A.act y.spin g ↔ x.spin < y.spin := by
      simp only [lt_iff_le_not_le, A.act_le_iff]
    change positionTest false (A.act x.spin g) (A.act y.spin g) x.position y.position ↔
      positionTest false x.spin y.spin x.position y.position
    simp only [positionTest, hl, he]

/-- Selected weak assignments factor into independent level, copy,
and layered-spin choices. -/
def selectedFactorEquiv (A : RightAction G Q) (D : GainDigraph V E G) (S : Finset E)
    (ℓ k m : ℕ) :
    {f : V → Label Q ℓ k m //
      (∀ e, (f (D.tail e)).level ≤ (f (D.head e)).level) ∧
      (∀ e ∈ S, successful A false (D.gain e) (f (D.tail e)) (f (D.head e)))} ≃
      {l : V → Fin ℓ // ValidLevels D (↑S) l} ×
      {c : V → Fin k // Ties D (↑S) c} ×
      {b : V → Layer Q m // BaseTests (layeredAction A m) D (↑S) b} where
  toFun f :=
    (⟨fun v => (f.val v).level, f.property.1, fun e he => (f.property.2 e he).1⟩,
      ⟨fun v => (f.val v).copy, fun e he => (f.property.2 e he).2.1⟩,
      ⟨fun v => ⟨(f.val v).spin,(f.val v).position⟩, fun e he => (f.property.2 e he).2.2⟩)
  invFun p :=
    ⟨fun v => (p.1.val v,p.2.1.val v,(p.2.2.val v).spin,(p.2.2.val v).position),
      p.1.property.1, fun e he => ⟨p.1.property.2 e he,p.2.1.property e he,p.2.2.property e he⟩⟩
  left_inv f := Subtype.ext (funext (fun v => by rcases f.val v with ⟨_,_,_,_⟩; rfl))
  right_inv p := by
    apply Prod.ext
    · exact Subtype.ext rfl
    · apply Prod.ext
      · exact Subtype.ext rfl
      · exact Subtype.ext (funext (fun v => by cases p.2.2.val v; rfl))

/-- The factorization used in the weak subset expansion, as an
equivalence of finite assignment types. -/
def selectedOrderEquiv (A : RightAction G Q) (D : GainDigraph V E G) (S : Finset E)
    (ℓ k m : ℕ) :
    {f : V → Label Q ℓ k m //
      (∀ e, (f (D.tail e)).level ≤ (f (D.head e)).level) ∧
      (∀ e ∈ S, successful A false (D.gain e) (f (D.tail e)) (f (D.head e)))} ≃
      (LevelQuotient D (↑S) →o Fin ℓ) × (Components D (↑S) → Fin k) ×
        LiftMap (layeredAction A m) D (↑S) :=
  (selectedFactorEquiv A D S ℓ k m).trans
    ((levelChoiceEquiv D (↑S) ℓ).prodCongr
      ((copyChoiceEquiv D (↑S) k).prodCongr (liftMapEquiv (layeredAction A m) D (↑S)).symm))

end Saf
