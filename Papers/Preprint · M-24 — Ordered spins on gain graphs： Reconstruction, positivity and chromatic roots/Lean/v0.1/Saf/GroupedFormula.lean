import Saf.Grouping

open scoped BigOperators

namespace Saf

variable {V E G Q : Type*} [Group G] [PartialOrder Q]

theorem GainWalk.component {D : GainDigraph V E G} {B : Set E} {u v : V}
    {g : G} {n : ℕ} (p : GainWalk D B u v g n) : (componentSetoid D B).r u v := by
  induction p with
  | nil => exact (componentSetoid D B).iseqv.refl _
  | @cons e v g n he p ih =>
    exact (componentSetoid D B).iseqv.trans
      (Relation.EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩) ih

private theorem GainWalk.reverse_level {D : GainDigraph V E G} {B : Set E} {u v : V}
    {g : G} {n : ℕ} (p : GainWalk D B u v g n) : LevelReach D B v u := by
  induction p with
  | nil => exact .refl
  | @cons e v g n he p ih => exact .tail ih (Or.inr ⟨e,he,rfl,rfl⟩)

theorem core_components (D : GainDigraph V E G) (A : Set E) (rank : V → ℕ)
    (hr : ∀ e, rank (D.tail e) < rank (D.head e)) : componentSetoid D (core D A) = componentSetoid D A := by
  apply Setoid.ext
  intro x y
  have transport {S T : Set E}
      (h : ∀ x y, selectedEdge D S x y → (componentSetoid D T).r x y)
      {x y : V} (p : (componentSetoid D S).r x y) : (componentSetoid D T).r x y := by
    change Relation.EqvGen (selectedEdge D S) x y at p
    induction p with
    | rel x y p => exact h x y p
    | refl => exact (componentSetoid D T).iseqv.refl _
    | symm _ _ _ ih => exact (componentSetoid D T).iseqv.symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact (componentSetoid D T).iseqv.trans ih₁ ih₂
  constructor
  · exact transport (fun x y ⟨e,he,hx,hy⟩ => Relation.EqvGen.rel x y ⟨e,he.1,hx,hy⟩)
  · apply transport
    rintro _ _ ⟨e,he,rfl,rfl⟩
    obtain ⟨_,_,p⟩ := core_generates D A rank hr e he
    exact p.component

theorem core_level_reach (D : GainDigraph V E G) (A : Set E) (rank : V → ℕ)
    (hr : ∀ e, rank (D.tail e) < rank (D.head e)) (x y : V) :
    LevelReach D (core D A) x y ↔ LevelReach D A x y := by
  have transport {S T : Set E}
      (h : ∀ x y, levelEdge D S x y → LevelReach D T x y)
      {x y : V} (p : LevelReach D S x y) : LevelReach D T x y := by
    induction p with
    | refl => exact .refl
    | tail _ he ih => exact ih.trans (h _ _ he)
  constructor
  · apply transport
    rintro x y (he | ⟨e,hc,ht,hh⟩)
    · exact .single (Or.inl he)
    · exact .single (Or.inr ⟨e,hc.1,ht,hh⟩)
  · apply transport
    rintro x y (he | ⟨e,he,rfl,rfl⟩)
    · exact .single (Or.inl he)
    · obtain ⟨_,_,p⟩ := core_generates D A rank hr e he
      exact p.reverse_level

noncomputable def levelCount [Fintype V] (D : GainDigraph V E G) (A : Set E) (ℓ : ℕ) : ℕ :=
  Nat.card (LevelQuotient D A →o Fin ℓ)

noncomputable def spinCount [Fintype V] [Fintype Q] (A : RightAction G Q)
    (D : GainDigraph V E G) (S : Set E) (m : ℕ) : ℕ :=
  Nat.card (LiftMap (layeredAction A m) D S)

/-- Numerical factorization of the selected assignment count. -/
theorem selected_count_factor [Fintype V] [Fintype Q]
    (A : RightAction G Q) (D : GainDigraph V E G) (S : Finset E) (ℓ k m : ℕ) :
    selectedCount A D false ℓ k m S =
      levelCount D (↑S) ℓ * k^(Fintype.card (Components D (↑S))) * spinCount A D (↑S) m := by
  classical
  let P (f : V → Label Q ℓ k m) : Prop :=
    (∀ e, (f (D.tail e)).level ≤ (f (D.head e)).level) ∧
      (∀ e ∈ S, successful A false (D.gain e) (f (D.tail e)) (f (D.head e)))
  let selected := (Finset.univ : Finset (V → Label Q ℓ k m)).filter P
  have he (f : V → Label Q ℓ k m) : f ∈ selected ↔ P f := by simp [selected]
  let e : selected ≃ {f : V → Label Q ℓ k m // P f} :=
    Equiv.subtypeEquivRight he
  have h := Nat.card_congr (e.trans (selectedOrderEquiv A D S ℓ k m))
  change selected.card = _
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, h]
  rw [Nat.card_prod, Nat.card_prod, ← Nat.mul_assoc, Nat.card_fun,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

section Finite

variable [Fintype V] [Fintype E] [Fintype Q] [DecidableLE Q] [DecidableEq E]

/-- The grouped common-weight polynomial, indexed by reduced spanning
arc sets. Specializing t=0 leaves exactly the reduced sets with no
implied omissions. -/
theorem grouped_expansion {R : Type*} [CommRing R]
    (A : RightAction G Q) (D : GainDigraph V E G) (rank : V → ℕ)
    (hr : ∀ e, rank (D.tail e) < rank (D.head e))
    (hsimple : ∀ e f, D.tail e = D.tail f → D.head e = D.head f → e = f)
    (ℓ k m : ℕ) (t : R) :
    refined A D false ℓ k m t 1 =
      ∑ B ∈ ((Finset.univ : Finset E).powerset.filter (fun B => Reduced D (↑B))),
        (t-1)^B.card * t^(impliedOmissions D B).card *
          (selectedCount A D false ℓ k m B : R) := by
  classical
  let all := (Finset.univ : Finset E).powerset
  let val (S : Finset E) := (t-1)^S.card * (selectedCount A D false ℓ k m S : R)
  have hall (S : Finset E) : S ∈ all := by simp [all]
  rw [subset_expansion]
  change (∑ S ∈ all, val S) = _
  have hsplit :
      (∑ S ∈ all, val S) = ∑ B ∈ all, ∑ S ∈ all, if coreFin D S = B then val S else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    symm
    apply Finset.sum_eq_single (coreFin D S)
    · intro B hB he
      exact if_neg (Ne.symm he)
    · intro hn
      exact (hn (hall _)).elim
  rw [hsplit, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro B _
  by_cases hB : Reduced D (↑B)
  · rw [if_pos hB, ← Finset.sum_filter]
    have hval :
        (∑ S ∈ all.filter (fun S => coreFin D S = B), val S) =
        (∑ S ∈ all.filter (fun S => coreFin D S = B), (t-1)^S.card) *
          (selectedCount A D false ℓ k m B : R) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro S hS
      have he := (Finset.mem_filter.mp hS).2
      have hc := selectedCount_core A D rank hr S ℓ k m
      rw [he] at hc
      simp only [val,hc]
    rw [hval]
    exact congrArg (fun w => w * (selectedCount A D false ℓ k m B : R))
      (grouped_fiber_weight D rank hr hsimple B hB t)
  · rw [if_neg hB]
    apply Finset.sum_eq_zero
    intro S _
    have hn : coreFin D S ≠ B := by
      intro he
      have hh : core D (↑S) = (↑B : Set E) := by rw [← coe_coreFin,he]
      exact hB (hh ▸ core_reduced D (↑S))
    exact if_neg hn

end Finite

end Saf
