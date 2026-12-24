import Saf.OrderedFDecorated

open scoped BigOperators

namespace Saf.OrderedWitness

open FVertex FArc

variable {G : Type*} [Group G]

private def cycleVertexIndex : FVertex → ℕ
  | source => 0 | first => 1 | middle => 2 | third => 3 | sink => 4 | short => 5
  | extraSource | extraMiddle => 2

private def cycleEdgeIndex : FArc → ℕ
  | long₀ => 1 | long₁ => 2 | long₂ => 3 | long₃ => 4 | short₁ => 5 | short₀ => 0
  | extra₀ | extra₁ => 6

private def coreSeparation (e f : FArc) (x : FVertex) : Prop :=
  match e with
  | extra₀ => x=extraSource
  | extra₁ => x=extraSource ∨ x=extraMiddle
  | _ => min (cycleEdgeIndex e) (cycleEdgeIndex f) ≤ cycleVertexIndex x ∧
      cycleVertexIndex x < max (cycleEdgeIndex e) (cycleEdgeIndex f)

private theorem coreSeparation_crosses (e f : FArc) (hf : f∈fCycle) (hne : e≠f) :
    ¬ (coreSeparation e f ((fCore G).tail e) ↔ coreSeparation e f ((fCore G).head e)) := by
  cases e <;> cases f <;>
    simp_all [fCycle,coreSeparation,fCore,cycleVertexIndex,cycleEdgeIndex] <;> omega

private theorem coreSeparation_preserves (e f a : FArc) (hf : f∈fCycle)
    (he : e≠f) (ha : a≠e) (hb : a≠f) :
    coreSeparation e f ((fCore G).tail a) ↔ coreSeparation e f ((fCore G).head a) := by
  cases e <;> cases f <;> cases a <;>
    simp_all [fCycle,coreSeparation,fCore,cycleVertexIndex,cycleEdgeIndex] <;> omega

/-- Removing any one cycle edge leaves a forest, including
the two off-cycle bridges. The separation interval has only
the queried edge and the missing edge on its boundary. -/
theorem fCore_forest_of_missing [LinearOrder FArc] (J : Finset FArc)
    (f : FArc) (hf : f∈fCycle) (hMissing : f∉J) :
    SpanningForest (fCore G) J := by
  classical
  intro e he hPath
  have hne : e≠f := fun h => hMissing (h ▸ he)
  let D := fCore G
  have same {x y : FVertex} (h : (componentSetoid D (↑(J.erase e))).r x y) :
      coreSeparation e f x ↔ coreSeparation e f y := by
    change Relation.EqvGen (selectedEdge D (↑(J.erase e))) x y at h
    induction h with
    | rel x y h =>
      obtain ⟨a,ha,rfl,rfl⟩ := h
      exact coreSeparation_preserves (G := G) e f a hf hne (Finset.mem_erase.mp ha).1
        (fun h => hMissing (h ▸ (Finset.mem_erase.mp ha).2))
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact coreSeparation_crosses (G := G) e f hf hne (same hPath)

theorem fCore_connected (G : Type*) [Group G] : Connected (fCore G) := by
  let D := fCore G
  let S := componentSetoid D Set.univ
  have step (e : FArc) : S.r (D.tail e) (D.head e) :=
    Relation.EqvGen.rel _ _ ⟨e,trivial,rfl,rfl⟩
  have h₁ : S.r source first := step long₀
  have h₂ : S.r source middle := S.iseqv.trans h₁ (step long₁)
  have h₃ : S.r source third := S.iseqv.trans h₂ (step long₂)
  have h₄ : S.r source sink := S.iseqv.trans h₃ (step long₃)
  have hE : S.r source extraMiddle := S.iseqv.trans h₂ (S.iseqv.symm (step extra₁))
  have reaches (v : FVertex) : S.r source v := by
    cases v
    · exact S.iseqv.refl _
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact step short₀
    · exact S.iseqv.trans hE (S.iseqv.symm (step extra₀))
    · exact hE
  intro a b
  exact S.iseqv.trans (S.iseqv.symm (reaches a)) (reaches b)

private theorem fDecorated_component_project (r : ℕ) (J : Finset FArc) {x y : FDecoratedVertex r}
    (h : (componentSetoid (fDecorated G r) (↑(fInCore r J))).r x y) :
    (componentSetoid (fCore G) (↑J)).r (fRoot r x) (fRoot r y) := by
  let S := componentSetoid (fCore G) (↑J)
  let D := fDecorated G r
  change Relation.EqvGen (selectedEdge D (↑(fInCore r J))) x y at h
  induction h with
  | rel x y h =>
    obtain ⟨e,he,rfl,rfl⟩ := h
    cases e with
    | inl e => exact Relation.EqvGen.rel _ _ ⟨e,(fInCore_mem_left r J e).mp he,rfl,rfl⟩
    | inr e =>
      have hEq : fRoot r (D.tail (.inr e))=fRoot r (D.head (.inr e)) := by
        rcases e with ⟨⟨(_|_),b⟩,i,(_|_)⟩ <;> rfl
      rw [hEq]
      exact S.iseqv.refl _
  | refl => exact S.iseqv.refl _
  | symm _ _ _ ih => exact S.iseqv.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact S.iseqv.trans ih₁ ih₂

private theorem fDecorated_component_inject (r : ℕ) (J : Finset FArc) {x y : FVertex}
    (h : (componentSetoid (fCore G) (↑J)).r x y) :
    (componentSetoid (fDecorated G r) (↑(fInCore r J))).r (.inl x) (.inl y) := by
  let S := componentSetoid (fDecorated G r) (↑(fInCore r J))
  change Relation.EqvGen (selectedEdge (fCore G) (↑J)) x y at h
  induction h with
  | rel x y h =>
    obtain ⟨e,he,rfl,rfl⟩ := h
    exact Relation.EqvGen.rel _ _ ⟨.inl e,(fInCore_mem_left r J e).mpr he,rfl,rfl⟩
  | refl => exact S.iseqv.refl _
  | symm _ _ _ ih => exact S.iseqv.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact S.iseqv.trans ih₁ ih₂

private theorem fDecorated_arm_reaches_root (r : ℕ) (J : Finset FArc) (x : FDecoratedVertex r) :
    (componentSetoid (fDecorated G r) (↑(fInCore r J))).r x (.inl (fRoot r x)) := by
  let D := fDecorated G r
  let S := componentSetoid D (↑(fInCore r J))
  have step (a : FArmLabel r) : S.r (D.tail (.inr a)) (D.head (.inr a)) :=
    Relation.EqvGen.rel _ _ ⟨.inr a,fInCore_mem_right r J a,rfl,rfl⟩
  rcases x with (_|⟨⟨(_|_),b⟩,i,(_|_)⟩)
  · exact S.iseqv.refl _
  · exact step ((false,b),i,false)
  · exact S.iseqv.trans (step ((false,b),i,true)) (step ((false,b),i,false))
  · exact S.iseqv.symm (step ((true,b),i,false))
  · exact S.iseqv.symm (S.iseqv.trans (step ((true,b),i,false)) (step ((true,b),i,true)))

theorem fDecorated_components (r : ℕ) (J : Finset FArc)
    [LinearOrder (FDecoratedEdge r)] [LinearOrder FArc] :
    componentsCard (fDecorated G r) (fInCore r J) = componentsCard (fCore G) J := by
  let D := fDecorated G r
  let C := fCore G
  refine Fintype.card_congr
    { toFun := Quotient.lift (fun x => Quotient.mk (componentSetoid C (↑J)) (fRoot r x))
        (fun _ _ h => Quotient.sound (fDecorated_component_project r J h))
      invFun := Quotient.lift (fun x => Quotient.mk (componentSetoid D (↑(fInCore r J))) (.inl x))
        (fun _ _ h => Quotient.sound (fDecorated_component_inject r J h))
      left_inv := fun q => Quotient.inductionOn q (fun x => Quotient.sound
        ((componentSetoid D (↑(fInCore r J))).iseqv.symm (fDecorated_arm_reaches_root r J x)))
      right_inv := fun q => Quotient.inductionOn q (fun _ => rfl) }

theorem fDecorated_connected (G : Type*) [Group G] (r : ℕ) : Connected (fDecorated G r) := by
  have hAll : fInCore r (Finset.univ : Finset FArc)=Finset.univ := by
    ext e
    cases e with
    | inl a => simp [fInCore_mem_left]
    | inr a => simp [fInCore_mem_right]
  let S := componentSetoid (fDecorated G r) (↑(fInCore r (Finset.univ : Finset FArc)))
  intro x y
  have hx := fDecorated_arm_reaches_root (G := G) r Finset.univ x
  have hy := fDecorated_arm_reaches_root (G := G) r Finset.univ y
  have h := fDecorated_component_inject r Finset.univ
    (fCore_connected G (fRoot r x) (fRoot r y))
  have hxy := S.iseqv.trans hx (S.iseqv.trans h (S.iseqv.symm hy))
  simpa [S,hAll] using hxy

/-- The complete cycle gives one component. Every proper
cycle selection has one component per omitted cycle edge,
before and after attaching the forced paths. -/
theorem fDecorated_component_number (r : ℕ) [LinearOrder (FDecoratedEdge r)] [LinearOrder FArc]
    (S : Finset FArc) (hS : S⊆fCycle) :
    componentsCard (fDecorated G r) (fInCore r (fChosen S)) = max 1 (fMissing S) := by
  classical
  have hInventory : fRequired∪fCycle=Finset.univ := by
    ext e
    cases e <;> simp [fRequired,fCycle]
  have hDis : Disjoint fRequired S := Finset.disjoint_left.mpr (fun e he hs => by
    have hC := hS hs
    cases e <;> simp_all [fRequired,fCycle])
  rw [fDecorated_components]
  by_cases h : fMissing S=0
  · have hEmpty : fCycle \ S=∅ := Finset.card_eq_zero.mp h
    have hEq : S=fCycle := Finset.Subset.antisymm hS (fun e he => by
      by_contra hn
      have hh : e∈fCycle \ S := Finset.mem_sdiff.mpr ⟨he,hn⟩
      simpa [hEmpty] using hh)
    have hConnected := fCore_connected G
    letI : Subsingleton (Components (fCore G) Set.univ) :=
      ⟨fun x y => Quotient.inductionOn₂ x y (fun a b => Quotient.sound (hConnected a b))⟩
    letI : Nonempty (Components (fCore G) Set.univ) := ⟨Quotient.mk _ source⟩
    rw [h,hEq,fChosen,hInventory]
    exact Fintype.card_unique
  · obtain ⟨f,hf,hfS⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    have hMissing : f∉fChosen S := by
      intro hm
      rcases Finset.mem_union.mp hm with hm|hm
      · cases f <;> simp_all [fCycle,fRequired]
      · exact hfS hm
    have hRank := forest_card_rank (fCore G) (fChosen S) (fCore_forest_of_missing _ f hf hMissing)
    have hCard : (fChosen S).card=2+S.card := by
      rw [fChosen,Finset.card_union_of_disjoint hDis]
      rfl
    have hN : Fintype.card FVertex=8 := by decide
    have hCycle : fCycle.card=6 := by decide
    have hMiss := Finset.card_sdiff_add_card_eq_card hS
    change fMissing S+S.card=fCycle.card at hMiss
    rw [hN,hCard] at hRank
    rw [hCycle] at hMiss
    omega

end Saf.OrderedWitness
