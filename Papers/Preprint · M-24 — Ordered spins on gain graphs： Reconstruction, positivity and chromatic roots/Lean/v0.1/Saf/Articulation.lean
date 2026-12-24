import Saf.MarkedSquare

namespace Saf.Articulation

variable {X Y Z : Type*}

abbrev Join (X Y : Type*) (y : Y) := X ⊕ {v : Y // v≠y}

def rightIn [DecidableEq Y] (x : X) (y : Y) (v : Y) : Join X Y y :=
  if h : v=y then .inl x else .inr ⟨v,h⟩

theorem rightIn_root [DecidableEq Y] (x : X) (y : Y) :
    rightIn x y y=.inl x := by simp [rightIn]

def joinFunction {x : X} {y : Y} (f : X → Z) (g : Y → Z) : Join X Y y → Z :=
  Sum.elim f (g ∘ Subtype.val)

@[simp] theorem joinFunction_left {y : Y} (f : X → Z) (g : Y → Z) (v : X) :
    joinFunction (y := y) f g (.inl v)=f v := rfl

theorem joinFunction_right [DecidableEq Y] {x : X} {y : Y} (f : X → Z) (g : Y → Z)
    (h : f x=g y) (v : Y) : joinFunction f g (rightIn x y v)=g v := by
  by_cases hv : v=y
  · subst v
    simp [rightIn,h]
  · simp [rightIn,hv,joinFunction]

theorem joinFunction_ext [DecidableEq Y] {x : X} {y : Y} {f g : Join X Y y → Z}
    (hl : ∀ v, f (.inl v)=g (.inl v)) (hr : ∀ v, f (rightIn x y v)=g (rightIn x y v)) :
    f=g := by
  funext v
  cases v with
  | inl v => exact hl v
  | inr v => simpa [rightIn,v.property] using hr v.val

variable {E F G : Type*} [Group G] [DecidableEq Y]

def glue (x : X) (y : Y) (D : GainDigraph X E G) (H : GainDigraph Y F G) :
    GainDigraph (Join X Y y) (E ⊕ F) G where
  tail := Sum.elim (Sum.inl ∘ D.tail) (rightIn x y ∘ H.tail)
  head := Sum.elim (Sum.inl ∘ D.head) (rightIn x y ∘ H.head)
  gain := Sum.elim D.gain H.gain

theorem dijoin_glue_iff (x : X) (y : Y) (D : GainDigraph X E G) (H : GainDigraph Y F G)
    (J : Set (E ⊕ F)) :
    Dijoin (glue x y D H) J ↔ Dijoin D (Sum.inl ⁻¹' J) ∧ Dijoin H (Sum.inr ⁻¹' J) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro U hU
      let U' : Set (Join X Y y) := joinFunction U (fun _ => x∈U)
      have hR (v : Y) : rightIn x y v∈U' ↔ x∈U := by
        change joinFunction U (fun _ => x∈U) (rightIn x y v) ↔ _
        rw [joinFunction_right _ _ rfl]
      have hCut : DirectedCut (glue x y D H) U' := by
        obtain ⟨e,he,he'⟩ := hU.1
        refine ⟨⟨.inl e,he,he'⟩,?_⟩
        rintro (e|e) hh
        · exact hU.2 e hh
        · exact (hR _).mpr ((hR _).mp hh)
      obtain ⟨e,he,ht,hh⟩ := h U' hCut
      cases e with
      | inl e => exact ⟨e,he,ht,hh⟩
      | inr e => exact (hh ((hR _).mpr ((hR _).mp ht))).elim
    · intro U hU
      let U' : Set (Join X Y y) := joinFunction (fun _ => y∈U) U
      have hR (v : Y) : rightIn x y v∈U' ↔ v∈U := by
        change joinFunction (fun _ => y∈U) U (rightIn x y v) ↔ _
        rw [joinFunction_right _ _ rfl]
      have hCut : DirectedCut (glue x y D H) U' := by
        obtain ⟨e,he,he'⟩ := hU.1
        refine ⟨⟨.inr e,(hR _).mpr he,fun h => he' ((hR _).mp h)⟩,?_⟩
        rintro (e|e) hh
        · exact hh
        · exact (hR _).mpr (hU.2 e ((hR _).mp hh))
      obtain ⟨e,he,ht,hh⟩ := h U' hCut
      cases e with
      | inl e => exact (hh ht).elim
      | inr e => exact ⟨e,he,(hR _).mp ht,fun h => hh ((hR _).mpr h)⟩
  · rintro ⟨hL,hR⟩ U hU
    obtain ⟨e,ht,hh⟩ := hU.1
    cases e with
    | inl e =>
      let U' := Sum.inl ⁻¹' U
      have hCut : DirectedCut D U' := ⟨⟨e,ht,hh⟩,fun j hj => hU.2 (.inl j) hj⟩
      obtain ⟨j,hj,hjt,hjh⟩ := hL U' hCut
      exact ⟨.inl j,hj,hjt,hjh⟩
    | inr e =>
      let U' := rightIn x y ⁻¹' U
      have hCut : DirectedCut H U' := ⟨⟨e,ht,hh⟩,fun j hj => hU.2 (.inr j) hj⟩
      obtain ⟨j,hj,hjt,hjh⟩ := hR U' hCut
      exact ⟨.inr j,hj,hjt,hjh⟩

theorem component_map {X Y E F : Type*} {D : GainDigraph X E G} {H : GainDigraph Y F G}
    {J : Set E} {K : Set F} (v : X → Y) (e : E → F)
    (hm : ∀ i∈J, e i∈K) (ht : ∀ i, H.tail (e i)=v (D.tail i))
    (hh : ∀ i, H.head (e i)=v (D.head i))
    {a b : X} (h : (componentSetoid D J).r a b) : (componentSetoid H K).r (v a) (v b) := by
  change Relation.EqvGen (selectedEdge D J) a b at h
  induction h with
  | rel a b h =>
    obtain ⟨i,hi,rfl,rfl⟩ := h
    exact Relation.EqvGen.rel _ _ ⟨e i,hm i hi,ht i,hh i⟩
  | refl a => exact (componentSetoid H K).iseqv.refl _
  | symm _ _ _ ih => exact (componentSetoid H K).iseqv.symm ih
  | trans _ _ _ _ _ ih ih' => exact (componentSetoid H K).iseqv.trans ih ih'

/-- The joined component relation identifies only the classes of
the two shared vertices. All other component classes survive. -/
noncomputable def glueComponents (x : X) (y : Y) (D : GainDigraph X E G) (H : GainDigraph Y F G)
    (J : Set (E ⊕ F)) :
    Components (glue x y D H) J ≃
      Join (Components D (Sum.inl ⁻¹' J)) (Components H (Sum.inr ⁻¹' J))
        (Quotient.mk _ y) := by
  classical
  let C₁ := Components D (Sum.inl ⁻¹' J)
  let C₂ := Components H (Sum.inr ⁻¹' J)
  let C := Components (glue x y D H) J
  let q₁ : X → C₁ := Quotient.mk _
  let q₂ : Y → C₂ := Quotient.mk _
  let q : Join X Y y → C := Quotient.mk _
  let f : Join X Y y → Join C₁ C₂ (q₂ y) :=
    joinFunction (Sum.inl ∘ q₁) (rightIn (q₁ x) (q₂ y) ∘ q₂)
  have hf (v : Y) : f (rightIn x y v)=rightIn (q₁ x) (q₂ y) (q₂ v) :=
    joinFunction_right _ _ (rightIn_root _ _).symm v
  have hTies : Ties (glue x y D H) J f := by
    rintro (e|e) he
    · exact congrArg Sum.inl (Quotient.sound (Relation.EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩))
    · change f (rightIn x y (H.tail e))=f (rightIn x y (H.head e))
      rw [hf,hf]
      exact congrArg (rightIn (q₁ x) (q₂ y))
        (Quotient.sound (Relation.EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩))
  let f' : C → Join C₁ C₂ (q₂ y) :=
    Quotient.lift f (fun _ _ h => hTies.component_constant h)
  let g₁ : C₁ → C := Quotient.lift (q ∘ Sum.inl) fun _ _ h =>
    Quotient.sound (component_map Sum.inl Sum.inl (fun _ he => he) (fun _ => rfl) (fun _ => rfl) h)
  let g₂ : C₂ → C := Quotient.lift (q ∘ rightIn x y) fun _ _ h =>
    Quotient.sound (component_map (rightIn x y) Sum.inr (fun _ he => he) (fun _ => rfl) (fun _ => rfl) h)
  have hg : g₁ (q₁ x)=g₂ (q₂ y) := by
    change q (.inl x)=q (rightIn x y y)
    rw [rightIn_root]
  let g := joinFunction (y := q₂ y) g₁ g₂
  have hg₂ (v : C₂) : g (rightIn (q₁ x) (q₂ y) v)=g₂ v := joinFunction_right _ _ hg v
  refine ⟨f',g,?_,?_⟩
  · have he : g ∘ f=q := by
      apply joinFunction_ext (x := x)
      · intro v; rfl
      · intro v
        change g (f (rightIn x y v))=q (rightIn x y v)
        rw [hf,hg₂]
        rfl
    exact fun v => Quotient.inductionOn v (fun v => congrFun he v)
  · have he : f' ∘ g=id := by
      apply joinFunction_ext (x := q₁ x)
      · exact fun v => Quotient.inductionOn v (fun _ => rfl)
      · intro v
        change f' (g (rightIn (q₁ x) (q₂ y) v))=rightIn (q₁ x) (q₂ y) v
        rw [hg₂]
        exact Quotient.inductionOn v (fun w => hf w)
    exact fun v => congrFun he v

theorem components_glue_add [Finite X] [Finite Y] [DecidableEq E] [DecidableEq F]
    (x : X) (y : Y) (D : GainDigraph X E G) (H : GainDigraph Y F G)
    (J : Finset (E ⊕ F)) (J₁ : Finset E) (J₂ : Finset F)
    (h₁ : Sum.inl ⁻¹' (↑J : Set (E ⊕ F))=↑J₁)
    (h₂ : Sum.inr ⁻¹' (↑J : Set (E ⊕ F))=↑J₂) :
    componentsCard (glue x y D H) J-1 =
      (componentsCard D J₁-1)+(componentsCard H J₂-1) := by
  classical
  let T := glueComponents x y D H (↑J)
  obtain h := Fintype.card_congr T
  rw [Fintype.card_sum,card_erase_point] at h
  change componentsCard (glue x y D H) J=
    Fintype.card (Components D (Sum.inl ⁻¹' (↑J : Set (E ⊕ F))))+
    (Fintype.card (Components H (Sum.inr ⁻¹' (↑J : Set (E ⊕ F))))-1) at h
  rw [h₁,h₂] at h
  have hL : 0<componentsCard D J₁ := Fintype.card_pos_iff.mpr ⟨Quotient.mk _ x⟩
  have hR : 0<componentsCard H J₂ := Fintype.card_pos_iff.mpr ⟨Quotient.mk _ y⟩
  change componentsCard (glue x y D H) J = componentsCard D J₁+(componentsCard H J₂-1) at h
  omega

end Saf.Articulation
