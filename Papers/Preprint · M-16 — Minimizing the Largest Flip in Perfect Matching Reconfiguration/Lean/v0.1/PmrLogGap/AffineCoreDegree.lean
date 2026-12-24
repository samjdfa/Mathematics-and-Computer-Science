import PmrLogGap.AffineSeparatorDegree

namespace PmrLogGap.Affine.Core

open BipartiteReach

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

private theorem fiber_union {A : Type*} {p q : A → Prop} {a b : ℕ}
    (hp : BoundedFiber p a) (hq : BoundedFiber q b) :
    BoundedFiber (fun x => p x ∨ q x) (a+b) := by
  obtain ⟨xs,hxs,hx⟩ := hp
  obtain ⟨ys,hys,hy⟩ := hq
  refine ⟨xs++ys,by simpa using Nat.add_le_add hxs hys,?_⟩
  rintro x (h|h)
  · exact List.mem_append_left _ (hx x h)
  · exact List.mem_append_right _ (hy x h)

private theorem fiber_unique {A : Type*} (p : A → Prop)
    (h : ∀ x y, p x → p y → x=y) : BoundedFiber p 1 := by
  classical
  by_cases he : ∃ x, p x
  · obtain ⟨x,hx⟩ := he
    exact ⟨[x],le_rfl,fun y hy => List.mem_singleton.mpr (h y x hy hx)⟩
  · exact ⟨[],by decide,fun y hy => (he ⟨y,hy⟩).elim⟩

private theorem left_wire_occurrence (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4) :
    wireLeft (g := g) F a t ∈ occurrenceShore F a := by
  unfold wireLeft
  split_ifs <;> simp [occurrenceShore]

private theorem right_wire_occurrence (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4) :
    wireRight (g := g) F a t ∈ occurrenceShore F a := by
  unfold wireRight
  split_ifs <;> simp [occurrenceShore]

private theorem left_wire_slot (F : Incidence occ lit) (a b : Occurrence lit) (s t : Fin 4)
    (h : wireLeft (g := g) F a s=wireLeft F b t) (hp : s.val%2=t.val%2) : a=b ∧ s=t := by
  have he : a=b := by
    by_contra hne
    exact (Set.disjoint_left.mp (occurrence_shores_disjoint (g := g) F hne))
      (left_wire_occurrence F a s) (h.symm ▸ left_wire_occurrence (g := g) F b t)
  subst b
  refine ⟨rfl,?_⟩
  fin_cases s <;> fin_cases t <;>
    simp_all [wireLeft,markedVariable,markedClause,variablePair,clause,privatePair]

private theorem right_wire_slot (F : Incidence occ lit) (a b : Occurrence lit) (s t : Fin 4)
    (h : wireRight (g := g) F a s=wireRight F b t) (hp : s.val%2=t.val%2) : a=b ∧ s=t := by
  have he : a=b := by
    by_contra hne
    exact (Set.disjoint_left.mp (occurrence_shores_disjoint (g := g) F hne))
      (right_wire_occurrence F a s) (h.symm ▸ right_wire_occurrence (g := g) F b t)
  subst b
  refine ⟨rfl,?_⟩
  fin_cases s <;> fin_cases t <;>
    simp_all [wireRight,markedVariable,markedClause,variablePair,clause,privatePair]

private def WireInterior (x : C (occ := occ) (lit := lit) (g := g)) : Prop :=
  ∃ a t j, x=wirePair a t j

private theorem onSide_wire (left : Bool) (x : C (occ := occ) (lit := lit) (g := g)) :
    onWire (onSide left x) ↔ WireInterior x := by
  cases left <;> simp [onSide,onWire,WireInterior]

private theorem nonwire_left_wire_degree (F : Incidence occ lit) (x : C (g := g))
    (hx : ¬ WireInterior x) :
    BoundedFiber (fun y => Edge F x y ∧ WireInterior y) 2 := by
  let Port (k : ℕ) (y : C (g := g)) :=
    ∃ (a : Occurrence lit) (t : Fin 4) (j : Fin (halfWire occ q g)),
      t.val%2=k ∧ j.val=0 ∧ x=wireLeft F a t ∧ y=wirePair a t j
  have hP (k : ℕ) : BoundedFiber (Port k) 1 := by
    apply fiber_unique
    rintro u w ⟨a,s,i,hs,hi,ha,rfl⟩ ⟨b,t,j,ht,hj,hb,rfl⟩
    obtain ⟨rfl,rfl⟩ := left_wire_slot F a b s t (ha.symm.trans hb) (hs.trans ht.symm)
    have he : i=j := Fin.ext (hi.trans hj.symm)
    rw [he]
  refine fiber_mono ?_ (fiber_union (hP 0) (hP 1)) le_rfl
  rintro _ ⟨he,a,t,j,rfl⟩
  rcases (wire_right_neighbors F a t j x).mp he with h|⟨hX,hJ⟩
  · obtain ⟨i,hi,_⟩ := h
    exact (hx ⟨a,t,i,hi⟩).elim
  · have hp : t.val%2=0 ∨ t.val%2=1 := by omega
    exact hp.elim (fun h => Or.inl ⟨a,t,j,h,hJ,hX,rfl⟩)
      (fun h => Or.inr ⟨a,t,j,h,hJ,hX,rfl⟩)

private theorem nonwire_right_wire_degree (F : Incidence occ lit) (y : C (g := g))
    (hy : ¬ WireInterior y) :
    BoundedFiber (fun x => Edge F x y ∧ WireInterior x) 2 := by
  let Port (k : ℕ) (x : C (g := g)) :=
    ∃ (a : Occurrence lit) (t : Fin 4) (j : Fin (halfWire occ q g)),
      t.val%2=k ∧ j.val+1=halfWire occ q g ∧ y=wireRight F a t ∧ x=wirePair a t j
  have hP (k : ℕ) : BoundedFiber (Port k) 1 := by
    apply fiber_unique
    rintro u w ⟨a,s,i,hs,hi,ha,rfl⟩ ⟨b,t,j,ht,hj,hb,rfl⟩
    obtain ⟨rfl,rfl⟩ := right_wire_slot F a b s t (ha.symm.trans hb) (hs.trans ht.symm)
    have he : i=j := Fin.ext (by omega)
    rw [he]
  refine fiber_mono ?_ (fiber_union (hP 0) (hP 1)) le_rfl
  rintro _ ⟨he,a,t,j,rfl⟩
  rcases (wire_left_neighbors F a t j y).mp he with h|⟨hY,hJ⟩
  · obtain ⟨i,hi,_⟩ := h
    exact (hy ⟨a,t,i,hi⟩).elim
  · have hp : t.val%2=0 ∨ t.val%2=1 := by omega
    exact hp.elim (fun h => Or.inl ⟨a,t,j,h,hJ,hY,rfl⟩)
      (fun h => Or.inr ⟨a,t,j,h,hJ,hY,rfl⟩)

private def sideEdge (F : Incidence occ lit) (left : Bool) (x y : C (g := g)) : Prop :=
  if left then Edge F x y else Edge F y x

private theorem sideEdge_iff (F : Incidence occ lit) (left : Bool) (x y : C (g := g)) :
    sideEdge F left x y ↔ Undirected F (onSide left x) (onSide (!left) y) := by
  cases left <;> rfl

private theorem nonwire_degree_of_short (F : Incidence occ lit) (left : Bool) (x : C (g := g))
    (hx : ¬ WireInterior x)
    (hShort : BoundedFiber (fun y => sideEdge F left x y ∧ ¬ WireInterior y) 2) :
    BoundedFiber (sideEdge F left x) 4 := by
  classical
  have hWire : BoundedFiber (fun y => sideEdge F left x y ∧ WireInterior y) 2 := by
    cases left
    · exact nonwire_right_wire_degree F x hx
    · exact nonwire_left_wire_degree F x hx
  exact fiber_mono (fun y h => (em (WireInterior y)).elim (fun hw => Or.inr ⟨h,hw⟩)
    (fun hw => Or.inl ⟨h,hw⟩)) (fiber_union hShort hWire) le_rfl

private theorem track_side_short_degree (F : Incidence occ lit) (left : Bool) (x : C (g := g))
    (hx : ¬ WireInterior x) {n : ℕ} (P : PrivateWire (ShortAdj (g := g) F) n)
    (i : ℕ) (hi : 0<i) (hn : i<n) (he : P.at i=onSide left x) :
    BoundedFiber (fun y => sideEdge F left x y ∧ ¬ WireInterior y) 2 := by
  let forget : Vertex (g := g) → C := Sum.elim id id
  refine ⟨[forget (P.at (i-1)),forget (P.at (i+1))],le_rfl,?_⟩
  rintro y ⟨hy,hw⟩
  have h : ShortAdj F (P.at i) (onSide (!left) y) := he ▸
    ⟨(sideEdge_iff F left x y).mp hy,(onSide_wire left x).not.mpr hx,(onSide_wire (!left) y).not.mpr hw⟩
  rcases P.neighbors i hi hn _ h with h|h
  · have h' := congrArg forget h
    cases left <;> simp [onSide,forget] at h' ⊢ <;> exact Or.inl h'
  · have h' := congrArg forget h
    cases left <;> simp [onSide,forget] at h' ⊢ <;> exact Or.inr h'

private theorem variable_side_degree (F : Incidence occ lit) (left : Bool) (i : Fin v)
    (a : Bool) (j : Fin (max 1 (occ i))) :
    BoundedFiber (sideEdge (g := g) F left (variablePair i a j)) 4 := by
  have hx : ¬ WireInterior (variablePair (lit := lit) (g := g) i a j) := by
    simp [WireInterior,variablePair,wirePair]
  apply nonwire_degree_of_short F left _ hx
  cases left with
  | false => exact track_side_short_degree F false _ hx (variableOptionTrack F i a) (2*j.val+2)
      (by omega) (by have := j.isLt; omega) (variableAt_right i a j)
  | true => exact track_side_short_degree F true _ hx (variableOptionTrack F i a) (2*j.val+1)
      (by omega) (by have := j.isLt; omega) (variableAt_left i a j)

private theorem clause_side_degree (F : Incidence occ lit) (left : Bool) (i : Fin q)
    (j : Option (Fin (lit i))) : BoundedFiber (sideEdge (g := g) F left (clause i j)) 4 := by
  have hx : ¬ WireInterior (clause (occ := occ) (g := g) i j) := by
    simp [WireInterior,clause,wirePair]
  apply nonwire_degree_of_short F left _ hx
  rcases j with j|j <;> cases left
  · exact track_side_short_degree F false _ hx (skipOptionTrack F i) (2*g+2)
      (by omega) (by omega) (skipAt_last i)
  · exact track_side_short_degree F true _ hx (skipOptionTrack F i) 1
      (by omega) (by omega) (skipAt_first i)
  · exact track_side_short_degree F false _ hx (literalOptionTrack F i j) 2 (by decide) (by decide) rfl
  · exact track_side_short_degree F true _ hx (literalOptionTrack F i j) 1 (by decide) (by decide) rfl

private theorem skip_side_degree (F : Incidence occ lit) (left : Bool) (i : Fin q) (j : Fin g) :
    BoundedFiber (sideEdge F left (skipPair i j)) 4 := by
  have hx : ¬ WireInterior (skipPair (occ := occ) (lit := lit) i j) := by
    simp [WireInterior,skipPair,wirePair]
  apply nonwire_degree_of_short F left _ hx
  cases left
  · exact track_side_short_degree F false _ hx (skipOptionTrack F i) (2*j.val+2)
      (by omega) (by have := j.isLt; omega) (skipAt_right i j)
  · exact track_side_short_degree F true _ hx (skipOptionTrack F i) (2*j.val+3)
      (by omega) (by have := j.isLt; omega) (skipAt_left i j)

private theorem private_side_degree (F : Incidence occ lit) (left : Bool) (a : Occurrence lit) :
    BoundedFiber (sideEdge (g := g) F left (privatePair a)) 4 := by
  have hx : ¬ WireInterior (privatePair (occ := occ) (g := g) a) := by
    simp [WireInterior,privatePair,wirePair]
  apply nonwire_degree_of_short F left _ hx
  refine ⟨[],by decide,?_⟩
  rintro y ⟨he,hy⟩
  exfalso
  cases left
  · change Edge F y (privatePair a) at he
    generalize hr : privatePair (occ := occ) (g := g) a = z at he
    cases he <;> simp [privatePair,variablePair,clause,skipPair,wirePair,separator] at hr
    exact hy ⟨_,_,_,rfl⟩
  · change Edge F (privatePair a) y at he
    generalize hr : privatePair (occ := occ) (g := g) a = z at he
    cases he <;> simp [privatePair,variablePair,clause,skipPair,wirePair,separator] at hr
    exact hy ⟨_,_,_,rfl⟩

private theorem core_wire_left_degree (F : Incidence occ lit) (a : Occurrence lit)
    (t : Fin 4) (i : Fin (halfWire occ q g)) :
    BoundedFiber (Edge F (wirePair a t i)) 2 := by
  let next : C (g := g) := if hi : i.val+1<halfWire occ q g then wirePair a t ⟨i.val+1,hi⟩ else wireRight F a t
  refine ⟨[wirePair a t i,next],le_rfl,?_⟩
  intro y hy
  rcases (wire_left_neighbors F a t i y).mp hy with (⟨j,rfl,rfl|hj⟩|⟨rfl,hi⟩)
  · simp
  · have hj' : i.val+1<halfWire occ q g := hj ▸ j.isLt
    have hEq : (⟨i.val+1,hj'⟩ : Fin (halfWire occ q g))=j := Fin.ext hj.symm
    simp [next,hj',hEq]
  · simp [next,hi]

theorem affine_core_degree (F : Incidence occ lit) (hLit : ∀ j : Fin q, lit j≤3) :
    BoundedDegree (Edge (g := g) F) 5 := by
  have hSide (left : Bool) (x : C (g := g)) : BoundedFiber (sideEdge F left x) 5 := by
    rcases x with (i | ⟨i,a,j⟩ | ⟨i,j⟩ | a | ⟨i,j⟩ | ⟨a,t,j⟩)
    · have hle : (if i.val=0 then 4 else 5)≤5 := by split <;> decide
      cases left
      · exact fiber_mono (fun _ h => h) (separator_right_degree F hLit i) hle
      · exact fiber_mono (fun _ h => h) (separator_left_degree F hLit i) hle
    · exact fiber_mono (fun _ h => h) (variable_side_degree F left i a j) (by decide)
    · exact fiber_mono (fun _ h => h) (clause_side_degree F left i j) (by decide)
    · exact fiber_mono (fun _ h => h) (private_side_degree F left a) (by decide)
    · exact fiber_mono (fun _ h => h) (skip_side_degree F left i j) (by decide)
    · cases left
      · exact fiber_mono (fun _ h => h) (core_wire_right_degree F a t j) (by decide)
      · exact fiber_mono (fun _ h => h) (core_wire_left_degree F a t j) (by decide)
  exact ⟨hSide true,hSide false⟩

/-- The actual padded affine output has maximum degree five when
the formula has at most three literals per clause. -/
theorem affine_output_degree (F : Incidence occ lit) (hLit : ∀ j : Fin q, lit j≤3) (h : 0<v+q)
    (a : Occurrence lit) (t : Fin 4) (i : Fin (halfWire occ q g)) (r pad : ℕ) :
    BoundedDegree (affineOutputAdj F h r pad (wirePair a t i)) 5 := by
  let e := terminalLabels (occ := occ) (lit := lit) (g := g) h
  have hTransport (p : C (g := g) → Prop) (d : ℕ) (hP : BoundedFiber p d) :
      BoundedFiber (fun x => p (e x)) d := by
    obtain ⟨ns,hn,hs⟩ := hP
    exact ⟨ns.map e.symm,by simpa using hn,fun x hx => List.mem_map.mpr ⟨e x,hs _ hx,e.symm_apply_apply x⟩⟩
  have hD := affine_core_degree (g := g) F hLit
  apply affine_output_degree_of_core F h a t i r pad
  · exact ⟨fun b => hTransport _ _ (hD.2 (e b)),fun w => hTransport _ _ (hD.1 (e w))⟩
  · exact hTransport _ _ (separator_right_degree F hLit ⟨0,h⟩)
  · exact hTransport _ _ (separator_left_degree F hLit ⟨0,h⟩)

end PmrLogGap.Affine.Core
