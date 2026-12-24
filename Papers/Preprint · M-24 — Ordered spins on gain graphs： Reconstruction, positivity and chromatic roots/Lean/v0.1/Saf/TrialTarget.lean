import Saf.ScalarDecoder

namespace Saf.Scalar

variable {G : Type*} [Group G] [Fintype G] {L : ℕ}

theorem invariant_marked_interval {A : Type*} [PartialOrder A] (B : RightAction G A)
    (v : Anchors A → ℕ) (hV : ∀ a g, v (actedAnchors B a g) = v a)
    (x y : Marked v) (g : G) :
    markedIntervalCount (markedAct B v hV x g) (markedAct B v hV y g) = markedIntervalCount x y := by
  letI := markerOrder v
  let A := markerRightAction B v hV
  let e := A.translate g
  have h (z : Marked v) :
      InInterval x y z ↔ InInterval (e x) (e y) (e z) :=
    and_congr (A.act_le_iff x z g).symm (A.act_le_iff z y g).symm
  let E : {z // InInterval x y z} ≃ {z // InInterval (e x) (e y) z} :=
    { toFun := fun z => ⟨e z.val,(h z.val).mp z.property⟩
      invFun := fun z => ⟨e.symm z.val,(h _).mpr (by simpa using z.property)⟩
      left_inv := fun z => Subtype.ext (e.symm_apply_apply z.val)
      right_inv := fun z => Subtype.ext (e.apply_symm_apply z.val) }
  exact (Nat.card_congr E).symm

/-- The triangular residue solution applies to all anchor pairs,
including every gain translate of the chosen representative. -/
theorem prescribed_all_row_residues (M p : ℕ) [NeZero M] (hp : 0 < p)
    (hcop : p.Coprime M) (target : RowType L G → ℕ) :
    ∃ v : RowType L G → ℕ, (∀ s, p ∣ v s) ∧ (∀ s, v s < p*M) ∧
      ∀ a : Anchors (RowPoint L G),
        (markedIntervalCount (v := fun q => v (pairType q)) (.inl a.val.1) (.inl a.val.2) : ZMod M) =
          target (pairType a) := by
  classical
  obtain ⟨v,hP,hBound,hRep⟩ := prescribed_row_residues M p hp hcop target
  let f (p : Anchors (RowPoint L G)) := v (pairType p)
  have hAct (a : Anchors (RowPoint L G)) (g : G) : f (actedAnchors (rowAction L) a g) = f a :=
    congrArg v (pairType_invariant a g)
  refine ⟨v,hP,hBound,fun a => ?_⟩
  let s := pairType a
  let g := a.val.2.sheet
  have he : actedAnchors (rowAction L) (representative s) g = a := by
    apply (pairTypeEquiv L).injective
    apply Prod.ext
    · rw [show ((pairTypeEquiv L) (actedAnchors (rowAction L) (representative s) g)).1 =
        pairType (actedAnchors (rowAction L) (representative s) g) from rfl,pairType_invariant]
      exact congrArg Prod.fst ((pairTypeEquiv L).apply_symm_apply (s,1))
    · simp [pairTypeEquiv,representative,pairFromType,actedAnchors,rowAction,g]
  have hI := invariant_marked_interval (rowAction L) f hAct
    (.inl (representative s).val.1) (.inl (representative s).val.2) g
  change markedIntervalCount (v := f) (.inl (actedAnchors (rowAction L) (representative s) g).val.1)
    (.inl (actedAnchors (rowAction L) (representative s) g).val.2) = _ at hI
  rw [he] at hI
  exact (congrArg (fun n : ℕ => (n:ZMod M)) hI).trans (hRep s)

section Blocks

variable {J : Type*} [Fintype J]

structure TrialBase (J : Type*) (L : ℕ) (G : Type*) where
  block : J
  point : RowPoint L G

instance : Fintype (TrialBase J L G) :=
  Fintype.ofEquiv (J × RowPoint L G)
    ⟨fun x => ⟨x.1,x.2⟩,fun x => (x.block,x.point),fun _ => rfl,fun _ => rfl⟩

instance : PartialOrder (TrialBase J L G) where
  le x y := x.block = y.block ∧ x.point ≤ y.point
  le_refl _ := ⟨rfl,le_rfl⟩
  le_trans x y z h h' := ⟨h.1.trans h'.1,h.2.trans h'.2⟩
  le_antisymm x y h h' := by
    cases x
    cases y
    congr
    · exact h.1
    · exact le_antisymm h.2 h'.2

theorem trialBase_lt (x y : TrialBase J L G) :
    x < y ↔ x.block = y.block ∧ x.point < y.point := by
  constructor
  · intro h
    exact ⟨h.le.1,lt_of_le_not_le h.le.2 (fun h' => h.not_ge ⟨h.le.1.symm,h'⟩)⟩
  · rintro ⟨h,h'⟩
    exact lt_of_le_not_le ⟨h,h'.le⟩ (fun h => h'.not_ge h.2)

def trialAction : RightAction G (TrialBase J L G) where
  act x g := ⟨x.block,(rowAction L).act x.point g⟩
  act_one x := by cases x; simp [RightAction.act_one]
  act_mul x g h := by cases x; simp [RightAction.act_mul]
  act_le_iff x y g := and_congr Iff.rfl ((rowAction L).act_le_iff x.point y.point g)

theorem trial_action_free : Free (trialAction (J := J) (L := L) (G := G)) := by
  intro x g h
  exact row_action_free L x.point g (congrArg TrialBase.point h)

def anchorsByBlock : Anchors (TrialBase J L G) ≃ J × Anchors (RowPoint L G) where
  toFun a := (a.val.1.block,⟨(a.val.1.point,a.val.2.point),(trialBase_lt _ _).mp a.property |>.2⟩)
  invFun a := ⟨(⟨a.1,a.2.val.1⟩,⟨a.1,a.2.val.2⟩),(trialBase_lt _ _).mpr ⟨rfl,a.2.property⟩⟩
  left_inv a := by
    obtain ⟨⟨⟨b,x⟩,⟨b',y⟩⟩,h⟩ := a
    have hb : b=b' := ((trialBase_lt _ _).mp h).1
    subst b'
    rfl
  right_inv _ := rfl

def trialMultiplicity (v : J → RowType L G → ℕ) (a : Anchors (TrialBase J L G)) : ℕ :=
  v (anchorsByBlock a).1 (pairType (anchorsByBlock a).2)

theorem trialMultiplicity_invariant (v : J → RowType L G → ℕ)
    (a : Anchors (TrialBase J L G)) (g : G) :
    trialMultiplicity v (actedAnchors trialAction a g) = trialMultiplicity v a := by
  unfold trialMultiplicity
  have h : (anchorsByBlock (actedAnchors trialAction a g)).2 =
      actedAnchors (rowAction L) (anchorsByBlock a).2 g := rfl
  rw [h,pairType_invariant]
  rfl

private def markedBlockEquiv (v : J → RowType L G → ℕ) :
    Marked (trialMultiplicity v) ≃ (Σ j : J, Marked (fun a => v j (pairType a))) where
  toFun x := match x with
    | .inl a => ⟨a.block,.inl a.point⟩
    | .inr ⟨a,i⟩ => ⟨(anchorsByBlock a).1,.inr ⟨(anchorsByBlock a).2,i⟩⟩
  invFun x := match x with
    | ⟨j,.inl a⟩ => .inl ⟨j,a⟩
    | ⟨j,.inr ⟨a,i⟩⟩ =>
      let A := (anchorsByBlock (J := J)).symm (j,a)
      let h : trialMultiplicity v A = v j (pairType a) := by
        unfold trialMultiplicity A
        rw [Equiv.apply_symm_apply]
      .inr ⟨A,Fin.cast h.symm i⟩
  left_inv x := by
    cases x with
    | inl a => cases a; rfl
    | inr m =>
      obtain ⟨a,i⟩ := m
      obtain ⟨⟨⟨j,a⟩,⟨j',b⟩⟩,h⟩ := a
      have hj : j=j' := ((trialBase_lt _ _).mp h).1
      subst j'
      rfl
  right_inv x := by
    rcases x with ⟨j,x⟩
    cases x with
    | inl a => rfl
    | inr m =>
      obtain ⟨a,i⟩ := m
      rfl

/-- A base interval in the marked trial target is exactly the
interval in its own block. Other blocks contribute no colors. -/
theorem trial_interval_count (v : J → RowType L G → ℕ) (a : Anchors (TrialBase J L G)) :
    markedIntervalCount (v := trialMultiplicity v) (.inl a.val.1) (.inl a.val.2) =
      markedIntervalCount (v := fun p => v (anchorsByBlock a).1 (pairType p))
        (.inl (anchorsByBlock a).2.val.1) (.inl (anchorsByBlock a).2.val.2) := by
  obtain ⟨⟨⟨j,x⟩,⟨j',y⟩⟩,h⟩ := a
  have hj : j=j' := ((trialBase_lt _ _).mp h).1
  subst j'
  let e := markedBlockEquiv v
  let F (z : Marked (trialMultiplicity v)) := (e z).1
  have hE (z : Marked (trialMultiplicity v)) :
      InInterval (.inl ⟨j,x⟩) (.inl ⟨j,y⟩) z ↔
        ∃ (h' : (e z).1 = j), InInterval (.inl x) (.inl y) (h' ▸ (e z).2) := by
    rw [show InInterval (.inl ⟨j,x⟩) (.inl ⟨j,y⟩) z ↔
      (⟨j,x⟩ : TrialBase J L G) ≤ lower z ∧ upper z ≤ ⟨j,y⟩ from
      and_congr (le_from_base _ _) (le_to_base _ _)]
    cases z with
    | inl z =>
      obtain ⟨k,z⟩ := z
      change (j=k ∧ x ≤ z) ∧ (k=j ∧ z ≤ y) ↔ _
      constructor
      · rintro ⟨⟨rfl,h₁⟩,_,h₂⟩
        exact ⟨rfl,(le_from_base _ _).mpr h₁,(le_to_base _ _).mpr h₂⟩
      · rintro ⟨rfl,h₁,h₂⟩
        exact ⟨⟨rfl,(le_from_base _ _).mp h₁⟩,rfl,(le_to_base _ _).mp h₂⟩
    | inr z =>
      obtain ⟨⟨⟨⟨k,l⟩,⟨k',r⟩⟩,hk⟩,i⟩ := z
      have hk' : k=k' := ((trialBase_lt _ _).mp hk).1
      subst k'
      change (j=k ∧ x ≤ l) ∧ (k=j ∧ r ≤ y) ↔ _
      constructor
      · rintro ⟨⟨rfl,h₁⟩,_,h₂⟩
        exact ⟨rfl,(le_from_base _ _).mpr h₁,(le_to_base _ _).mpr h₂⟩
      · rintro ⟨rfl,h₁,h₂⟩
        exact ⟨⟨rfl,(le_from_base _ _).mp h₁⟩,rfl,(le_to_base _ _).mp h₂⟩
  let E : {z : Marked (trialMultiplicity v) // InInterval (.inl ⟨j,x⟩) (.inl ⟨j,y⟩) z} ≃
      {z : Marked (fun a => v j (pairType a)) // InInterval (.inl x) (.inl y) z} :=
    { toFun := fun z => ⟨(Classical.choose ((hE z.val).mp z.property)) ▸ (e z.val).2,
        Classical.choose_spec ((hE z.val).mp z.property)⟩
      invFun := fun z => ⟨e.symm ⟨j,z.val⟩,(hE _).mpr (by rw [e.apply_symm_apply]; exact ⟨rfl,z.property⟩)⟩
      left_inv := fun z => Subtype.ext (e.injective (by
        rw [e.apply_symm_apply]
        exact (Sigma.ext (Classical.choose ((hE z.val).mp z.property)) (by rfl)).symm))
      right_inv := fun z => Subtype.ext (by
        generalize he : e (e.symm ⟨j,z.val⟩) = a
        have hEq := e.apply_symm_apply (⟨j,z.val⟩ : Σ j : J, Marked (fun a => v j (pairType a)))
        rw [he] at hEq
        subst a
        rfl) }
  exact Nat.card_congr E

end Blocks
end Saf.Scalar
