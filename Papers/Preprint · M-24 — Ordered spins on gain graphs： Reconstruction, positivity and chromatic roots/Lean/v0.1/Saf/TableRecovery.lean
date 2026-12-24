import Saf.ExtractTable

open scoped BigOperators

namespace Saf

universe u

variable {V W E F G : Type u} [Group G] [Fintype G]

theorem core_strict_iff (D : RankedDigraph V E G) (B : Set E)
    (x y : Lifted D B) : x < y ↔ LiftLess D.digraph B x.coord y.coord := by
  constructor
  · intro h
    rcases h.le with he | hlt
    · exact (h.ne he).elim
    · exact hlt
  · intro h
    refine lt_of_le_of_ne (Or.inr h) ?_
    intro he
    subst y
    obtain ⟨n,hn,p⟩ := h
    obtain ⟨g,pg,_⟩ := LiftArc.project p
    exact (Nat.lt_irrefl _) ((pg.rank_bounds D.rank D.increases).2 hn)

private def Cover (D : RankedDigraph V E G) (B : Set E) (x y : Lifted D B) : Prop :=
  x < y ∧ ¬ ∃ z, x < z ∧ z < y

/-- Each selected arc of a reduced simple digraph contributes one
cover on every sheet of its regular lift. -/
noncomputable def coverOrbitEquiv (D : RankedDigraph V E G) (B : Finset E)
    (hr : Reduced D.digraph (↑B))
    (hs : ∀ e f, D.digraph.tail e = D.digraph.tail f → D.digraph.head e = D.digraph.head f → e = f) :
    (B × G) ≃ {p : Lifted D (↑B) × Lifted D (↑B) // Cover D (↑B) p.1 p.2} := by
  let f (a : B × G) : {p : Lifted D (↑B) × Lifted D (↑B) // Cover D (↑B) p.1 p.2} :=
    ⟨(⟨(D.digraph.tail a.1.val,D.digraph.gain a.1.val*a.2)⟩,⟨(D.digraph.head a.1.val,a.2)⟩), by
      have h := (lift_cover_iff_no_shortcut D.digraph (↑B) a.1.val a.1.property a.2).mpr
        (hr a.1.val a.1.property)
      refine ⟨(core_strict_iff _ _ _ _).mpr h.1,?_⟩
      rintro ⟨z,h₁,h₂⟩
      exact h.2 ⟨z.coord,(core_strict_iff _ _ _ _).mp h₁,(core_strict_iff _ _ _ _).mp h₂⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    have he := congrArg Subtype.val h
    have ht : D.digraph.tail a.1.val = D.digraph.tail b.1.val :=
      congrArg (fun p => p.1.coord.1) he
    have hh : D.digraph.head a.1.val = D.digraph.head b.1.val :=
      congrArg (fun p => p.2.coord.1) he
    exact Prod.ext (Subtype.ext (hs _ _ ht hh)) (congrArg (fun p => p.2.coord.2) he)
  · rintro ⟨⟨x,y⟩,hc⟩
    have hcover : LiftLess D.digraph (↑B) x.coord y.coord ∧
        ¬ ∃ z, LiftLess D.digraph (↑B) x.coord z ∧ LiftLess D.digraph (↑B) z y.coord := by
      refine ⟨(core_strict_iff _ _ _ _).mp hc.1,?_⟩
      rintro ⟨z,h₁,h₂⟩
      exact hc.2 ⟨⟨z⟩,(core_strict_iff _ _ _ _).mpr h₁,(core_strict_iff _ _ _ _).mpr h₂⟩
    obtain ⟨a,ha,ht,hh,hgain⟩ := cover_is_arc hcover.1 hcover.2
    refine ⟨(⟨a,ha⟩,y.coord.2),Subtype.ext (Prod.ext ?_ ?_)⟩
    · cases x
      exact congrArg Lifted.mk (Prod.ext ht hgain.symm)
    · cases y
      exact congrArg Lifted.mk (Prod.ext hh rfl)

private theorem SpinIso.strict {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    {A : RightAction G P} {B : RightAction G Q} (f : SpinIso A B) (x y : P) :
    f.equiv x < f.equiv y ↔ x < y := by
  simp only [lt_iff_le_not_le, f.order]

private def isoCovers {D : RankedDigraph V E G} {D' : RankedDigraph W F G}
    {B : Finset E} {C : Finset F} (f : SpinIso (liftAction D (↑B)) (liftAction D' (↑C))) :
    {p : Lifted D (↑B) × Lifted D (↑B) // Cover D (↑B) p.1 p.2} ≃
      {p : Lifted D' (↑C) × Lifted D' (↑C) // Cover D' (↑C) p.1 p.2} := by
  apply Equiv.subtypeEquiv (f.equiv.prodCongr f.equiv)
  intro p
  constructor
  · rintro ⟨h,hn⟩
    refine ⟨(f.strict _ _).mpr h,?_⟩
    rintro ⟨z,hz,hz'⟩
    exact hn ⟨f.equiv.symm z,(f.strict _ _).mp (by simpa using hz),
      (f.strict _ _).mp (by simpa using hz')⟩
  · rintro ⟨h,hn⟩
    refine ⟨(f.strict _ _).mp h,?_⟩
    rintro ⟨z,hz,hz'⟩
    exact hn ⟨f.equiv z,(f.strict _ _).mpr hz,(f.strict _ _).mpr hz'⟩

theorem reduced_arc_count_invariant {D : RankedDigraph V E G} {D' : RankedDigraph W F G}
    {B : Finset E} {C : Finset F}
    (hr : Reduced D.digraph (↑B)) (hr' : Reduced D'.digraph (↑C))
    (hs : ∀ e f, D.digraph.tail e = D.digraph.tail f → D.digraph.head e = D.digraph.head f → e = f)
    (hs' : ∀ e f, D'.digraph.tail e = D'.digraph.tail f → D'.digraph.head e = D'.digraph.head f → e = f)
    (f : SpinIso (liftAction D (↑B)) (liftAction D' (↑C))) :
    B.card = C.card := by
  let e := (coverOrbitEquiv D B hr hs).trans ((isoCovers f).trans (coverOrbitEquiv D' C hr' hs').symm)
  have h := Fintype.card_congr e
  simp only [Fintype.card_prod,Fintype.card_coe] at h
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos h

theorem sum_over_reduced [Fintype E] [DecidableEq E] (D : GainDigraph V E G)
    (f : Finset E → ℚ) :
    (∑ B ∈ (Finset.univ : Finset E).powerset.filter (fun B => Reduced D (↑B)), f B) =
      ∑ B : {B : Finset E // Reduced D (↑B)}, f B.val := by
  classical
  apply Finset.sum_bij (fun B hB => (⟨B,(Finset.mem_filter.mp hB).2⟩ : {B : Finset E // Reduced D (↑B)}))
  · intro B hB
    exact Finset.mem_univ _
  · rintro B hB C hC he
    exact congrArg Subtype.val he
  · intro B _
    exact ⟨B.val,Finset.mem_filter.mpr ⟨by simp,B.property⟩,Subtype.ext rfl⟩
  · intros
    rfl

section Inputs

variable [Fintype V] [Fintype W] [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

abbrev Joint (D : RankedDigraph V E G) (D' : RankedDigraph W F G) :=
  {B : Finset E // Reduced D.digraph (↑B)} ⊕ {C : Finset F // Reduced D'.digraph (↑C)}

def jointType (D : RankedDigraph V E G) (D' : RankedDigraph W F G) (i : Joint D D') : Type u :=
  i.elim (fun B => Lifted D (↑B.val)) (fun C => Lifted D' (↑C.val))

instance (D : RankedDigraph V E G) (D' : RankedDigraph W F G) (i : Joint D D') :
    PartialOrder (jointType D D' i) := by
  cases i <;> exact inferInstanceAs (PartialOrder (Lifted _ _))

instance (D : RankedDigraph V E G) (D' : RankedDigraph W F G) (i : Joint D D') :
    Fintype (jointType D D' i) := by
  cases i <;> exact inferInstanceAs (Fintype (Lifted _ _))

def jointAction (D : RankedDigraph V E G) (D' : RankedDigraph W F G) (i : Joint D D') :
    RightAction G (jointType D D' i) := by
  cases i with
  | inl B => exact liftAction D (↑B.val)
  | inr C => exact liftAction D' (↑C.val)

noncomputable def jointArcCount (D : RankedDigraph V E G) (D' : RankedDigraph W F G)
    (i : Joint D D') : ℕ := i.elim (fun B => B.val.card) (fun C => C.val.card)

noncomputable def jointOmissions (D : RankedDigraph V E G) (D' : RankedDigraph W F G)
    (i : Joint D D') : ℕ :=
  i.elim (fun B => (impliedOmissions D.digraph B.val).card) (fun C => (impliedOmissions D'.digraph C.val).card)

noncomputable def jointWeight (D : RankedDigraph V E G) (D' : RankedDigraph W F G)
    (ℓ : ℕ) (i : Joint D D') : ℚ :=
  i.elim (fun B => (levelCount D.digraph (↑B.val) ℓ : ℚ))
    (fun C => -(levelCount D'.digraph (↑C.val) ℓ : ℚ))

/-- Recover the numerical table entry at each positive level count:
equality on free targets of at most N orbits gives equal level-map
counts in every reduced-type/omission-count fiber. -/
theorem recover_table_values (D : RankedDigraph V E G) (D' : RankedDigraph W F G)
    (hs : ∀ e f, D.digraph.tail e = D.digraph.tail f → D.digraph.head e = D.digraph.head f → e = f)
    (hs' : ∀ e f, D'.digraph.tail e = D'.digraph.tail f → D'.digraph.head e = D'.digraph.head f → e = f)
    (N ℓ : ℕ) (hV : Fintype.card V ≤ N) (hW : Fintype.card W ≤ N)
    (htest : ∀ (T : Type u) [Fintype T] [PartialOrder T] [DecidableLE T]
      (A : RightAction G T), Free A → Nat.card (Orbits A) ≤ N →
      ∀ t : ℚ, refined A D.digraph false ℓ 1 1 t 1 = refined A D'.digraph false ℓ 1 1 t 1) :
    ∀ (q : Types (jointType D D') (jointAction D D')) (j : ℕ),
      ∑ i ∈ Finset.univ.filter (fun i =>
        Quotient.mk (typeSetoid (jointType D D') (jointAction D D')) i = q ∧ jointOmissions D D' i = j),
        jointWeight D D' ℓ i = 0 := by
  classical
  apply extract_profile_table (jointType D D') (jointAction D D') (jointArcCount D D') (jointOmissions D D')
    (jointWeight D D' ℓ) (N * Fintype.card G)
  · intro i
    cases i with
    | inl B => exact liftAction_free D (↑B.val)
    | inr C => exact liftAction_free D' (↑C.val)
  · intro i
    cases i with
    | inl B =>
      change Fintype.card (Lifted D (↑B.val)) ≤ _
      exact (Fintype.card_congr (⟨Lifted.mk,Lifted.coord,fun _ => rfl,fun _ => rfl⟩ :
        (V × G) ≃ Lifted D (↑B.val))).symm.le.trans (by simpa using Nat.mul_le_mul_right (Fintype.card G) hV)
    | inr C =>
      change Fintype.card (Lifted D' (↑C.val)) ≤ _
      exact (Fintype.card_congr (⟨Lifted.mk,Lifted.coord,fun _ => rfl,fun _ => rfl⟩ :
        (W × G) ≃ Lifted D' (↑C.val))).symm.le.trans (by simpa using Nat.mul_le_mul_right (Fintype.card G) hW)
  · rintro (B | C) (B' | C') ⟨f⟩
    · exact reduced_arc_count_invariant B.property B'.property hs hs f
    · exact reduced_arc_count_invariant B.property C'.property hs hs' f
    · exact reduced_arc_count_invariant C.property B'.property hs' hs f
    · exact reduced_arc_count_invariant C.property C'.property hs' hs' f
  · intro t T _ _ A hfree hT
    have hN : Nat.card (Orbits A) ≤ N := by
      have h := free_card A hfree
      rw [Nat.card_eq_fintype_card (α := T), Nat.card_eq_fintype_card (α := G)] at h
      rw [h] at hT
      exact Nat.le_of_mul_le_mul_right hT Fintype.card_pos
    have hh := htest T A hfree hN t
    rw [table_profile_formula D A hs,table_profile_formula D' A hs',
      sum_over_reduced D.digraph,sum_over_reduced D'.digraph] at hh
    rw [Fintype.sum_sum_type]
    change
      (∑ i : {B : Finset E // Reduced D.digraph (↑B)},
        (t-1)^i.val.card * t^(impliedOmissions D.digraph i.val).card *
          (levelCount D.digraph (↑i.val) ℓ : ℚ) * _) +
      (∑ i : {C : Finset F // Reduced D'.digraph (↑C)},
        (t-1)^i.val.card * t^(impliedOmissions D'.digraph i.val).card *
          -(levelCount D'.digraph (↑i.val) ℓ : ℚ) * _) = 0
    simp only [mul_neg,neg_mul,Finset.sum_neg_distrib]
    exact sub_eq_zero.mpr hh

end Inputs

end Saf
