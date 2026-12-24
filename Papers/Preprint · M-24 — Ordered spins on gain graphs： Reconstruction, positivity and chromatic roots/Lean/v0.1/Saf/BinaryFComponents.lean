import Saf.BinaryFWitnessGraph

open scoped BigOperators

namespace Saf.OrderedWitness

variable {G : Type*} [Group G]

def binaryFInCore (h : ℕ) (J : Finset FArc) : Finset (BinaryFEdge h) :=
  J.map ⟨Sum.inl,Sum.inl_injective⟩ ∪ Finset.univ.map ⟨Sum.inr,Sum.inr_injective⟩

theorem binaryFInCore_left (h : ℕ) (J : Finset FArc) (e : FArc) :
    Sum.inl e∈binaryFInCore h J ↔ e∈J := by simp [binaryFInCore,Finset.mem_map]

theorem binaryFInCore_right (h : ℕ) (J : Finset FArc) (e : BinaryFArm h) :
    Sum.inr e∈binaryFInCore h J := by simp [binaryFInCore,Finset.mem_map]

theorem binaryFInCore_card (h : ℕ) (J : Finset FArc) :
    (binaryFInCore h J).card=J.card+4*Fintype.card (BinaryVertex h) := by
  have hD : Disjoint (J.map (⟨Sum.inl,Sum.inl_injective⟩ : FArc ↪ BinaryFEdge h))
      ((Finset.univ : Finset (BinaryFArm h)).map ⟨Sum.inr,Sum.inr_injective⟩) :=
    Finset.disjoint_left.mpr (by
      intro x hx hy
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b,_,he⟩ := Finset.mem_map.mp hy
      exact Sum.noConfusion he)
  rw [binaryFInCore,Finset.card_union_of_disjoint hD,Finset.card_map,Finset.card_map,Finset.card_univ]
  simp [BinaryFArm,FSite,binaryEdge_count]

private theorem binaryF_project (h : ℕ) (J : Finset FArc) {x y : BinaryFVertex h}
    (hPath : (componentSetoid (binaryFGraph G h) (↑(binaryFInCore h J))).r x y) :
    (componentSetoid (fCore G) (↑J)).r (binaryFRoot h x) (binaryFRoot h y) := by
  let D := binaryFGraph G h
  let S := componentSetoid (fCore G) (↑J)
  change Relation.EqvGen (selectedEdge D (↑(binaryFInCore h J))) x y at hPath
  induction hPath with
  | rel _ _ he =>
    obtain ⟨e,he,rfl,rfl⟩ := he
    cases e with
    | inl e => exact Relation.EqvGen.rel _ _ ⟨e,(binaryFInCore_left h J e).mp he,rfl,rfl⟩
    | inr e =>
      rw [binaryF_arm_root_eq G h e]
      exact S.iseqv.refl _
  | refl => exact S.iseqv.refl _
  | symm _ _ _ ih => exact S.iseqv.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact S.iseqv.trans ih₁ ih₂

private theorem binaryF_inject (h : ℕ) (J : Finset FArc) {x y : FVertex}
    (hPath : (componentSetoid (fCore G) (↑J)).r x y) :
    (componentSetoid (binaryFGraph G h) (↑(binaryFInCore h J))).r (.inl x) (.inl y) := by
  let S := componentSetoid (binaryFGraph G h) (↑(binaryFInCore h J))
  change Relation.EqvGen (selectedEdge (fCore G) (↑J)) x y at hPath
  induction hPath with
  | rel _ _ he =>
    obtain ⟨e,he,rfl,rfl⟩ := he
    exact Relation.EqvGen.rel _ _ ⟨.inl e,(binaryFInCore_left h J e).mpr he,rfl,rfl⟩
  | refl => exact S.iseqv.refl _
  | symm _ _ _ ih => exact S.iseqv.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact S.iseqv.trans ih₁ ih₂

private theorem binaryF_to_root (h : ℕ) (J : Finset FArc) (x : BinaryFVertex h) :
    (componentSetoid (binaryFGraph G h) (↑(binaryFInCore h J))).r x (.inl (binaryFRoot h x)) := by
  let D := binaryFGraph G h
  let S := componentSetoid D (↑(binaryFInCore h J))
  cases x with
  | inl x => exact S.iseqv.refl _
  | inr p =>
    obtain ⟨site,x⟩ := p
    have lift {a b : BinaryVertex h}
        (hPath : (componentSetoid (binaryGraph G h (!site.1)) Set.univ).r a b) :
        S.r (.inr (site,a)) (.inr (site,b)) := by
      change Relation.EqvGen (selectedEdge (binaryGraph G h (!site.1)) Set.univ) a b at hPath
      induction hPath with
      | rel _ _ hp =>
        obtain ⟨e,_,rfl,rfl⟩ := hp
        exact Relation.EqvGen.rel _ _ ⟨.inr (site,.inr e),binaryFInCore_right h J _,rfl,rfl⟩
      | refl => exact S.iseqv.refl _
      | symm _ _ _ ih => exact S.iseqv.symm ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact S.iseqv.trans ih₁ ih₂
    have hTree := lift (binaryGraph_connected G h (!site.1) x (binaryRoot h))
    have hAttach : S.r (.inr (site,binaryRoot h)) (.inl (fSiteRoot site)) := by
      have hEdge : S.r (D.tail (.inr (site,.inl ()))) (D.head (.inr (site,.inl ()))) :=
        Relation.EqvGen.rel _ _ ⟨_,binaryFInCore_right h J _,rfl,rfl⟩
      rcases site with ⟨(_|_),b⟩
      · exact hEdge
      · exact S.iseqv.symm hEdge
    exact S.iseqv.trans hTree hAttach

theorem binaryF_components (h : ℕ) (J : Finset FArc)
    [LinearOrder (BinaryFEdge h)] [LinearOrder FArc] :
    componentsCard (binaryFGraph G h) (binaryFInCore h J)=componentsCard (fCore G) J := by
  let D := binaryFGraph G h
  let C := fCore G
  refine Fintype.card_congr
    { toFun := Quotient.lift (fun x => Quotient.mk (componentSetoid C (↑J)) (binaryFRoot h x))
        (fun _ _ he => Quotient.sound (binaryF_project h J he))
      invFun := Quotient.lift (fun x => Quotient.mk (componentSetoid D (↑(binaryFInCore h J))) (.inl x))
        (fun _ _ he => Quotient.sound (binaryF_inject h J he))
      left_inv := fun q => Quotient.inductionOn q (fun x => Quotient.sound
        ((componentSetoid D (↑(binaryFInCore h J))).iseqv.symm (binaryF_to_root h J x)))
      right_inv := fun q => Quotient.inductionOn q (fun _ => rfl) }

theorem binaryF_connected (G : Type*) [Group G] (h : ℕ) : Connected (binaryFGraph G h) := by
  have hAll : binaryFInCore h (Finset.univ : Finset FArc)=Finset.univ := by
    ext a
    cases a with
    | inl e => simp [binaryFInCore_left]
    | inr e => simp [binaryFInCore_right]
  let T := componentSetoid (binaryFGraph G h) (↑(binaryFInCore h (Finset.univ : Finset FArc)))
  intro a b
  have ha := binaryF_to_root (G := G) h Finset.univ a
  have hb := binaryF_to_root (G := G) h Finset.univ b
  have hab := binaryF_inject h Finset.univ (fCore_connected G (binaryFRoot h a) (binaryFRoot h b))
  have h := T.iseqv.trans ha (T.iseqv.trans hab (T.iseqv.symm hb))
  simpa [T,hAll] using h

theorem binaryF_no_alternate (G : Type*) [Group G] (h : ℕ) (e : BinaryFEdge h) :
    ¬ Relation.ReflTransGen (selectedEdge (binaryFGraph G h) {f | f≠e})
      ((binaryFGraph G h).tail e) ((binaryFGraph G h).head e) := by
  let D := binaryFGraph G h
  intro p
  cases e with
  | inr e =>
    have hSame {x y : BinaryFVertex h}
        (p : Relation.ReflTransGen (selectedEdge D {f | f≠Sum.inr e}) x y) :
        x∈binaryFArmSide h e ↔ y∈binaryFArmSide h e := by
      induction p with
      | refl => exact Iff.rfl
      | tail _ h ih =>
        obtain ⟨f,hf,rfl,rfl⟩ := h
        exact ih.trans (binaryFArmSide_other G _ e f hf)
    exact binaryFArmSide_own G h e (hSame p)
  | inl e =>
    have hLift {a b : BinaryFVertex h}
        (p : Relation.ReflTransGen (selectedEdge D {f | f≠Sum.inl e}) a b) :
        Relation.ReflTransGen (selectedEdge (fCore G) {f | f≠e}) (binaryFRoot h a) (binaryFRoot h b) := by
      induction p with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hEdge ih =>
        obtain ⟨f,hf,rfl,rfl⟩ := hEdge
        cases f with
        | inl f => exact .tail ih ⟨f,fun h => hf (congrArg Sum.inl h),rfl,rfl⟩
        | inr f => exact binaryF_arm_root_eq G h f ▸ ih
    exact fCore_no_alternate G e (hLift p)

end Saf.OrderedWitness
