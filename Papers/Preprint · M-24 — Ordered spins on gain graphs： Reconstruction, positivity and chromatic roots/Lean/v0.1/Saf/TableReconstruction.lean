import Saf.PositionReciprocity

open scoped BigOperators

namespace Saf

universe u
variable {V W E F G Q : Type u} [Group G] [Fintype G] [PartialOrder Q]
variable {D : RankedDigraph V E G} {D' : RankedDigraph W F G}
    {B : Set E} {C : Set F}

def baseVertex (f : SpinIso (liftAction D B) (liftAction D' C)) (v : V) : W :=
  (f.equiv ⟨(v,1)⟩).coord.1

theorem baseVertex_at (f : SpinIso (liftAction D B) (liftAction D' C)) (v : V) (g : G) :
    (f.equiv ⟨(v,g)⟩).coord.1 = baseVertex f v := by
  have he := f.action (⟨(v,1)⟩ : Lifted D B) g
  change f.equiv ⟨(v,1*g)⟩ = ⟨((f.equiv ⟨(v,1)⟩).coord.1,
    (f.equiv ⟨(v,1)⟩).coord.2*g)⟩ at he
  simpa only [one_mul] using congrArg (fun p => p.coord.1) he

def baseVertexEquiv (f : SpinIso (liftAction D B) (liftAction D' C)) : V ≃ W where
  toFun := baseVertex f
  invFun := baseVertex f.symm
  left_inv v := by
    let y := f.equiv (⟨(v,1)⟩ : Lifted D B)
    have h := baseVertex_at f.symm y.coord.1 y.coord.2
    have hy : (⟨(y.coord.1,y.coord.2)⟩ : Lifted D' C) = y := by cases y; rfl
    rw [hy] at h
    exact h.symm.trans (congrArg (fun p => p.coord.1) (f.equiv.symm_apply_apply _))
  right_inv w := by
    let x := f.equiv.symm (⟨(w,1)⟩ : Lifted D' C)
    have h := baseVertex_at f x.coord.1 x.coord.2
    have hx : (⟨(x.coord.1,x.coord.2)⟩ : Lifted D B) = x := by cases x; rfl
    rw [hx] at h
    exact h.symm.trans (congrArg (fun p => p.coord.1) (f.equiv.apply_symm_apply _))

theorem base_components_map (f : SpinIso (liftAction D B) (liftAction D' C))
    {x y : V} (h : (componentSetoid D.digraph B).r x y) :
    (componentSetoid D'.digraph C).r (baseVertex f x) (baseVertex f y) := by
  change Relation.EqvGen (selectedEdge D.digraph B) x y at h
  induction h with
  | rel x y h =>
    obtain ⟨e,he,rfl,rfl⟩ := h
    let a : Lifted D B := ⟨(D.digraph.tail e,D.digraph.gain e)⟩
    let b : Lifted D B := ⟨(D.digraph.head e,1)⟩
    have hArc : LiftArc D.digraph B a.coord b.coord := ⟨e,he,rfl,rfl,by simp [a,b]⟩
    have hab : a < b := (core_strict_iff D B _ _).mpr ⟨1,by omega,.cons hArc (.nil _)⟩
    have h' : f.equiv a < f.equiv b := by
      simpa only [lt_iff_le_not_le,f.order] using hab
    obtain ⟨n,_,p⟩ := (core_strict_iff D' C _ _).mp h'
    obtain ⟨_,w,_⟩ := LiftArc.project p
    have he := w.component
    change (componentSetoid D'.digraph C).r
      (f.equiv ⟨(D.digraph.tail e,D.digraph.gain e)⟩).coord.1
      (f.equiv ⟨(D.digraph.head e,1)⟩).coord.1 at he
    simpa [baseVertex_at f] using he
  | refl => exact (componentSetoid D'.digraph C).iseqv.refl _
  | symm _ _ _ ih => exact (componentSetoid D'.digraph C).iseqv.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact (componentSetoid D'.digraph C).iseqv.trans ih₁ ih₂

def componentTypeEquiv (f : SpinIso (liftAction D B) (liftAction D' C)) :
    Components D.digraph B ≃ Components D'.digraph C where
  toFun := Quotient.map (baseVertex f) (fun _ _ => base_components_map f)
  invFun := Quotient.map (baseVertex f.symm) (fun _ _ => base_components_map f.symm)
  left_inv x := Quotient.inductionOn x (fun v =>
    congrArg (Quotient.mk _) ((baseVertexEquiv f).symm_apply_apply v))
  right_inv x := Quotient.inductionOn x (fun w =>
    congrArg (Quotient.mk _) ((baseVertexEquiv f).apply_symm_apply w))

def sourceIso {P P' Q : Type*} [PartialOrder P] [PartialOrder P'] [PartialOrder Q]
    {A : RightAction G P} {A' : RightAction G P'} (f : SpinIso A A')
    (T : RightAction G Q) : SpinHom A T ≃ SpinHom A' T := by
  let transfer {P P' : Type*} [PartialOrder P] [PartialOrder P']
      {A : RightAction G P} {A' : RightAction G P'} (f : SpinIso A A')
      (g : SpinHom A T) : SpinHom A' T :=
    { map := g.map ∘ f.equiv.symm
      mono := fun h => g.mono ((f.symm.order _ _).mpr h)
      equivariant := fun x s => by
        change g.map (f.equiv.symm (A'.act x s)) = _
        rw [← f.symm.action,g.equivariant] }
  exact
    { toFun := transfer f
      invFun := transfer f.symm
      left_inv := fun g => SpinHom.ext (funext (fun x => by simp [transfer,SpinIso.symm]))
      right_inv := fun g => SpinHom.ext (funext (fun x => by simp [transfer,SpinIso.symm])) }

theorem spin_count_invariant [Fintype V] [Fintype W] [Fintype Q]
    (f : SpinIso (liftAction D B) (liftAction D' C)) (T : RightAction G Q) (m : ℕ) :
    spinCount T D.digraph B m = spinCount T D'.digraph C m := by
  unfold spinCount
  exact Nat.card_congr ((liftMap_to_spinHom D B (layeredAction T m)).trans
    ((sourceIso f (layeredAction T m)).trans (liftMap_to_spinHom D' C (layeredAction T m)).symm))

private theorem sum_fiber_zero {I K : Type*} [Fintype I] [DecidableEq K]
    (key : I → K) (a w : I → ℚ)
    (hw : ∀ i j, key i = key j → w i = w j)
    (h : ∀ k, ∑ i ∈ Finset.univ.filter (fun i => key i = k), a i = 0) :
    ∑ i : I, a i*w i = 0 := by
  classical
  let S := (Finset.univ : Finset I).image key
  have hdecomp : (∑ i : I, a i*w i) =
      ∑ k ∈ S, ∑ i ∈ Finset.univ.filter (fun i => key i = k), a i*w i := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    symm
    rw [Finset.sum_eq_single (key i)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro h
      exact (h (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).elim
  rw [hdecomp]
  refine Finset.sum_eq_zero (fun k hk => ?_)
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hk
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i => key i = key j), a i * w j :=
      Finset.sum_congr rfl (fun i hi => by rw [hw i j (Finset.mem_filter.mp hi).2])
    _ = _ := by rw [← Finset.sum_mul,h,zero_mul]

variable [Fintype V] [Fintype W] [Fintype E] [Fintype F] [Fintype Q] [DecidableLE Q]
  [DecidableEq E] [DecidableEq F]

/-- The reduced-type/omission table determines every positive-level
weak common-weight evaluation, including arbitrary copies and positions. -/
theorem table_determines_weak (D : RankedDigraph V E G) (D' : RankedDigraph W F G)
    (hs : ∀ e f, D.digraph.tail e = D.digraph.tail f → D.digraph.head e = D.digraph.head f → e = f)
    (hs' : ∀ e f, D'.digraph.tail e = D'.digraph.tail f → D'.digraph.head e = D'.digraph.head f → e = f)
    (ℓ k m : ℕ) (t : ℚ) (A : RightAction G Q)
    (h : ∀ (q : Types (jointType D D') (jointAction D D')) (j : ℕ),
      ∑ i ∈ Finset.univ.filter (fun i =>
        Quotient.mk (typeSetoid (jointType D D') (jointAction D D')) i = q ∧ jointOmissions D D' i = j),
        jointWeight D D' ℓ i = 0) :
    refined A D.digraph false ℓ k m t 1 = refined A D'.digraph false ℓ k m t 1 := by
  classical
  let key (i : Joint D D') :=
    (Quotient.mk (typeSetoid (jointType D D') (jointAction D D')) i,jointOmissions D D' i)
  let b (i : Joint D D') : ℕ :=
    i.elim (fun B => Fintype.card (Components D.digraph (↑B.val)))
      (fun C => Fintype.card (Components D'.digraph (↑C.val)))
  let s (i : Joint D D') : ℕ :=
    i.elim (fun B => spinCount A D.digraph (↑B.val) m)
      (fun C => spinCount A D'.digraph (↑C.val) m)
  let w (i : Joint D D') : ℚ :=
    (t-1)^(jointArcCount D D' i)*t^(jointOmissions D D' i)*(k:ℚ)^b i*s i
  have hw (i j : Joint D D') (he : key i = key j) : w i = w j := by
    have hType := Quotient.exact (congrArg Prod.fst he)
    have hO := congrArg Prod.snd he
    change jointOmissions D D' i = jointOmissions D D' j at hO
    obtain ⟨f⟩ := hType
    have h₁ : jointArcCount D D' i = jointArcCount D D' j := by
      rcases i with i | i <;> rcases j with j | j
      · exact reduced_arc_count_invariant i.property j.property hs hs f
      · exact reduced_arc_count_invariant i.property j.property hs hs' f
      · exact reduced_arc_count_invariant i.property j.property hs' hs f
      · exact reduced_arc_count_invariant i.property j.property hs' hs' f
    have h₂ : b i = b j := by
      rcases i with i | i <;> rcases j with j | j <;> exact Fintype.card_congr (componentTypeEquiv f)
    have h₃ : s i = s j := by
      rcases i with i | i <;> rcases j with j | j <;> exact spin_count_invariant f A m
    simp only [w,h₁,hO,h₂,h₃]
  have h₀ : ∑ i : Joint D D', jointWeight D D' ℓ i * w i = 0 := by
    apply sum_fiber_zero key _ w hw
    rintro ⟨q,j⟩
    simpa only [key,Prod.mk.injEq] using h q j
  rw [Fintype.sum_sum_type] at h₀
  rw [grouped_expansion A D.digraph D.rank D.increases hs,
    grouped_expansion A D'.digraph D'.rank D'.increases hs',
    sum_over_reduced,sum_over_reduced]
  simp only [selected_count_factor,Nat.cast_mul,Nat.cast_pow]
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
  convert h₀ using 1
  · congr 1
    · exact Finset.sum_congr rfl (fun i _ => by simp [jointWeight,w,b,s,jointArcCount,jointOmissions]; ring)
    · exact Finset.sum_congr rfl (fun i _ => by simp [jointWeight,w,b,s,jointArcCount,jointOmissions]; ring)

theorem weak_positions_determine_strict [DecidableLE Q] (A : RightAction G Q)
    (D : RankedDigraph V E G) (D' : RankedDigraph W F G) (hsize : Fintype.card V = Fintype.card W)
    (ℓ k : ℕ) (t u : ℚ)
    (hweak : ∀ m : ℕ, 0 < m → refined A D.digraph false ℓ k m t u =
      refined A D'.digraph false ℓ k m t u) (m : ℕ) :
    refined A D.digraph true ℓ k m t u = refined A D'.digraph true ℓ k m t u := by
  have hpoly : refinedPositions A D false ℓ k t u = refinedPositions A D' false ℓ k t u :=
    OrderPolynomial.continuation (fun m hm => by
      rw [refinedPositions_nat,refinedPositions_nat]
      exact hweak m hm)
  rw [← refined_position_reciprocity,← refined_position_reciprocity,hsize,hpoly]

end Saf
