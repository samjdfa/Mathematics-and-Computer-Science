import Saf.OrderedFResidual

open scoped BigOperators

namespace Saf.OrderedWitness

open FVertex FArc

abbrev FSite := Bool × Bool
abbrev FArmLabel (r : ℕ) := FSite × Fin (2*r) × Bool
abbrev FDecoratedVertex (r : ℕ) := FVertex ⊕ FArmLabel r
abbrev FDecoratedEdge (r : ℕ) := FArc ⊕ FArmLabel r

def fSiteRoot : FSite → FVertex
  | (false,false) => source
  | (false,true) => extraSource
  | (true,false) => first
  | (true,true) => third

def fDecorated (G : Type*) [Group G] (r : ℕ) :
    GainDigraph (FDecoratedVertex r) (FDecoratedEdge r) G where
  tail
    | .inl e => .inl ((fCore G).tail e)
    | .inr ((false,b),i,f) => .inr ((false,b),i,f)
    | .inr ((true,b),i,false) => .inl (fSiteRoot (true,b))
    | .inr ((true,b),i,true) => .inr ((true,b),i,false)
  head
    | .inl e => .inl ((fCore G).head e)
    | .inr ((false,b),i,false) => .inl (fSiteRoot (false,b))
    | .inr ((false,b),i,true) => .inr ((false,b),i,false)
    | .inr ((true,b),i,f) => .inr ((true,b),i,f)
  gain _ := 1

def fCoreColor : FVertex → Bool
  | source | middle | sink | extraSource => false
  | first | third | short | extraMiddle => true

def fDecoratedColor : FDecoratedVertex r → Bool
  | .inl x => fCoreColor x
  | .inr (s,_,f) => if f then fCoreColor (fSiteRoot s) else !(fCoreColor (fSiteRoot s))

theorem fDecorated_bipartite (G : Type*) [Group G] (r : ℕ) (e : FDecoratedEdge r) :
    fDecoratedColor ((fDecorated G r).tail e)≠fDecoratedColor ((fDecorated G r).head e) := by
  rcases e with (e|⟨⟨(_|_),(_|_)⟩,i,(_|_)⟩)
  · cases e <;> decide
  all_goals decide

theorem fDecorated_order (r : ℕ) :
    Fintype.card (FDecoratedVertex r)=16*r+8 ∧ Fintype.card (FDecoratedEdge r)=16*r+8 := by
  have hV : Fintype.card FVertex=8 := by decide
  have hE : Fintype.card FArc=8 := by decide
  simp [FDecoratedVertex,FDecoratedEdge,FArmLabel,FSite,hV,hE]
  omega

def fRoot (r : ℕ) : FDecoratedVertex r → FVertex :=
  Sum.elim id (fun a => fSiteRoot a.1)

private def fArmSide {r : ℕ} (a : FArmLabel r) : Set (FDecoratedVertex r)
  | .inl _ => False
  | .inr b => a.1=b.1 ∧ a.2.1=b.2.1 ∧ (a.2.2=false ∨ b.2.2=true)

private theorem fArmSide_crosses {G : Type*} [Group G] {r : ℕ} (a : FArmLabel r) :
    let D := fDecorated G r
    ¬ (D.tail (.inr a)∈fArmSide a ↔ D.head (.inr a)∈fArmSide a) := by
  rcases a with ⟨⟨(_|_),b⟩,i,(_|_)⟩ <;> simp [fDecorated,fArmSide]

private theorem fArmSide_preserved {G : Type*} [Group G] {r : ℕ} (a : FArmLabel r)
    (e : FDecoratedEdge r) (he : e≠.inr a) :
    let D := fDecorated G r
    D.tail e∈fArmSide a ↔ D.head e∈fArmSide a := by
  rcases a with ⟨⟨(_|_),b⟩,i,(_|_)⟩ <;>
    rcases e with (_|⟨⟨(_|_),c⟩,j,(_|_)⟩) <;>
    simp_all [fDecorated,fArmSide,eq_comm]

theorem fDecorated_arms_forced (G : Type*) [Group G] (r : ℕ)
    (S : Set (FDecoratedEdge r)) (h : Dijoin (fDecorated G r) S) (a : FArmLabel r) :
    Sum.inr a∈S := by
  classical
  let D := fDecorated G r
  let U := if D.tail (.inr a)∈fArmSide a then fArmSide a else (fArmSide a)ᶜ
  have hF : D.tail (.inr a)∈U ∧ D.head (.inr a)∉U := by
    have hN := fArmSide_crosses (G := G) a
    change ¬ (D.tail (.inr a)∈fArmSide a ↔ D.head (.inr a)∈fArmSide a) at hN
    by_cases hh : D.tail (.inr a)∈fArmSide a
    · rw [show U=fArmSide a by simp [U,hh]]
      exact ⟨hh,fun hHead => hN (iff_of_true hh hHead)⟩
    · rw [show U=(fArmSide a)ᶜ by simp [U,hh]]
      exact ⟨hh,by exact not_not_intro (by by_contra hn; exact hN (iff_of_false hh hn))⟩
  have hOther (e : FDecoratedEdge r) (he : e≠.inr a) :
      D.tail e∈U ↔ D.head e∈U := by
    unfold U
    split
    · exact fArmSide_preserved a e he
    · exact not_congr (fArmSide_preserved a e he)
  have hCut : DirectedCut D U := by
    refine ⟨⟨.inr a,hF⟩,?_⟩
    intro e he
    by_cases heq : e=.inr a
    · exact heq.symm ▸ hF.1
    · exact (hOther e heq).mpr he
  obtain ⟨e,he,ht,hh⟩ := h U hCut
  have hEq : e=.inr a := by
    by_contra hn
    exact hh ((hOther e hn).mp ht)
  exact hEq ▸ he

theorem fDecorated_dijoin (G : Type*) [Group G] (r : ℕ) (S : Set (FDecoratedEdge r)) :
    Dijoin (fDecorated G r) S ↔
      (∀ a : FArmLabel r, Sum.inr a∈S) ∧ Dijoin (fCore G) (Sum.inl ⁻¹' S) := by
  classical
  let D := fDecorated G r
  have hRoot (e : FArmLabel r) : fRoot r (D.tail (.inr e))=fRoot r (D.head (.inr e)) := by
    rcases e with ⟨⟨(_|_),b⟩,i,(_|_)⟩ <;> rfl
  constructor
  · intro h
    refine ⟨fDecorated_arms_forced G r S h,?_⟩
    intro U hU
    let W := fRoot r ⁻¹' U
    have hW : DirectedCut D W := by
      obtain ⟨e,he⟩ := hU.1
      refine ⟨⟨.inl e,he⟩,?_⟩
      intro a ha
      cases a with
      | inl e => exact hU.2 e ha
      | inr a => exact (hRoot a).symm ▸ ha
    obtain ⟨e,he,ht,hh⟩ := h W hW
    cases e with
    | inl e => exact ⟨e,he,ht,hh⟩
    | inr e => exact (hh ((hRoot e) ▸ ht)).elim
  · rintro ⟨hArms,hCore⟩ W hW
    obtain ⟨e,ht,hh⟩ := hW.1
    cases e with
    | inr e => exact ⟨.inr e,hArms e,ht,hh⟩
    | inl e =>
      let U := Sum.inl ⁻¹' W
      have hU : DirectedCut (fCore G) U :=
        ⟨⟨e,ht,hh⟩,fun e => hW.2 (.inl e)⟩
      obtain ⟨a,ha,ht',hh'⟩ := hCore U hU
      exact ⟨.inl a,ha,ht',hh'⟩

def fInCore (r : ℕ) (J : Finset FArc) : Finset (FDecoratedEdge r) :=
  J.map ⟨Sum.inl,Sum.inl_injective⟩ ∪ Finset.univ.map ⟨Sum.inr,Sum.inr_injective⟩

theorem fInCore_card (r : ℕ) (J : Finset FArc) :
    (fInCore r J).card=J.card+16*r := by
  have hDis : Disjoint (J.map (⟨Sum.inl,Sum.inl_injective⟩ : FArc ↪ FDecoratedEdge r))
      ((Finset.univ : Finset (FArmLabel r)).map ⟨Sum.inr,Sum.inr_injective⟩) :=
    Finset.disjoint_left.mpr (by
      intro a h h'
      obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨y,_,hy⟩ := Finset.mem_map.mp h'
      exact Sum.noConfusion hy)
  unfold fInCore
  rw [Finset.card_union_of_disjoint hDis,Finset.card_map,Finset.card_map,Finset.card_univ]
  simp [FArmLabel,FSite]
  omega

theorem fInCore_mem_left (r : ℕ) (J : Finset FArc) (e : FArc) :
    Sum.inl e∈fInCore r J ↔ e∈J := by
  simp [fInCore,Finset.mem_map]

theorem fInCore_mem_right (r : ℕ) (J : Finset FArc) (e : FArmLabel r) :
    Sum.inr e∈fInCore r J := by
  simp [fInCore,Finset.mem_map]

theorem fInCore_dijoin_iff (G : Type*) [Group G] (r : ℕ) (J : Finset FArc) :
    Dijoin (fDecorated G r) (↑(fInCore r J)) ↔ Dijoin (fCore G) (↑J) := by
  rw [fDecorated_dijoin]
  have he : Sum.inl ⁻¹' (↑(fInCore r J) : Set (FDecoratedEdge r))=↑J :=
    Set.ext (fun e => fInCore_mem_left r J e)
  rw [he]
  exact and_iff_right (fInCore_mem_right r J)

/-- No other directed or undirected path crosses the cut of an
attachment edge. -/
theorem fDecorated_arm_no_alternate (G : Type*) [Group G] (r : ℕ) (a : FArmLabel r) :
    ¬ (componentSetoid (fDecorated G r) {e | e≠Sum.inr a}).r
      ((fDecorated G r).tail (.inr a)) ((fDecorated G r).head (.inr a)) := by
  let D := fDecorated G r
  have hSame {x y : FDecoratedVertex r} (h : (componentSetoid D {e | e≠Sum.inr a}).r x y) :
      x∈fArmSide a ↔ y∈fArmSide a := by
    change Relation.EqvGen (selectedEdge D {e | e≠Sum.inr a}) x y at h
    induction h with
    | rel _ _ h =>
      obtain ⟨e,he,rfl,rfl⟩ := h
      exact fArmSide_preserved a e he
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact fun h => fArmSide_crosses (G := G) a (hSame h)

private theorem fNoIncoming {X : Type*} (R : X → X → Prop) (y : X) (h : ∀ a, ¬R a y)
    {x : X} (p : Relation.ReflTransGen R x y) : x=y := by
  cases p with
  | refl => rfl
  | tail _ hLast => exact (h _ hLast).elim

private theorem fNoOutgoing {X : Type*} (R : X → X → Prop) (x : X) (h : ∀ a, ¬R x a)
    {y : X} (p : Relation.ReflTransGen R x y) : x=y := by
  induction p with
  | refl => rfl
  | @tail a b _ hLast ih =>
    rw [← ih] at hLast
    exact (h _ hLast).elim

theorem fCore_no_alternate (G : Type*) [Group G] (e : FArc) :
    ¬ Relation.ReflTransGen (selectedEdge (fCore G) {a | a≠e}) ((fCore G).tail e) ((fCore G).head e) := by
  let D := fCore G
  intro h
  have hN : D.tail e≠D.head e := by cases e <;> decide
  apply hN
  have atHead (hE : ∀ a, D.head a=D.head e → a=e) : D.tail e=D.head e :=
    fNoIncoming _ _ (fun _ ⟨a,ha,_,he⟩ => ha (hE a he)) h
  have atTail (hE : ∀ a, D.tail a=D.tail e → a=e) : D.tail e=D.head e :=
    fNoOutgoing _ _ (fun _ ⟨a,ha,he,_⟩ => ha (hE a he)) h
  cases e with
  | long₀ => exact atHead (by intro a; cases a <;> simp [D,fCore])
  | long₁ => exact atTail (by intro a; cases a <;> simp [D,fCore])
  | long₂ => exact atHead (by intro a; cases a <;> simp [D,fCore])
  | long₃ => exact atTail (by intro a; cases a <;> simp [D,fCore])
  | short₀ => exact atHead (by intro a; cases a <;> simp [D,fCore])
  | short₁ => exact atTail (by intro a; cases a <;> simp [D,fCore])
  | extra₀ => exact atTail (by intro a; cases a <;> simp [D,fCore])
  | extra₁ => exact atTail (by intro a; cases a <;> simp [D,fCore])

/-- Contract every attachment to its root in a competing
directed walk. Attachment steps project to equalities and
original cycle and bridge steps keep their edge labels. -/
theorem fDecorated_no_alternate (G : Type*) [Group G] (r : ℕ) (e : FDecoratedEdge r) :
    ¬ Relation.ReflTransGen (selectedEdge (fDecorated G r) {a | a≠e})
      ((fDecorated G r).tail e) ((fDecorated G r).head e) := by
  let D := fDecorated G r
  cases e with
  | inr a =>
    intro p
    apply fDecorated_arm_no_alternate G r a
    induction p with
    | refl => exact Relation.EqvGen.refl _
    | tail _ h ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ h)
  | inl a =>
    intro p
    apply fCore_no_alternate G a
    change Relation.ReflTransGen (selectedEdge D {e | e≠Sum.inl a})
      (Sum.inl ((fCore G).tail a)) (.inl ((fCore G).head a)) at p
    suffices h {x y : FDecoratedVertex r}
        (h : Relation.ReflTransGen (selectedEdge D {e | e≠Sum.inl a}) x y) :
        Relation.ReflTransGen (selectedEdge (fCore G) {e | e≠a}) (fRoot r x) (fRoot r y) from h p
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ he ih =>
      obtain ⟨e,he,rfl,rfl⟩ := he
      cases e with
      | inl e =>
        exact .tail ih ⟨e,fun h => he (congrArg Sum.inl h),rfl,rfl⟩
      | inr e =>
        have heq : fRoot r (D.tail (.inr e))=fRoot r (D.head (.inr e)) := by
          rcases e with ⟨⟨(_|_),b⟩,i,(_|_)⟩ <;> rfl
        exact heq ▸ ih

end Saf.OrderedWitness
