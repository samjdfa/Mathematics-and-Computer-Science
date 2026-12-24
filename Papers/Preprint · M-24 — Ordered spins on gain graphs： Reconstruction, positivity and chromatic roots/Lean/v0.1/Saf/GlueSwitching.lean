import Saf.ScalarReconstruction

namespace Saf.Scalar

variable {G V E V' E' : Type*} [Group G] [Fintype G]
  [Fintype V] [Fintype E] [Fintype V'] [Fintype E']

def vertexComponents (D : GainDigraph V E G) : (Σ c, ComponentVertex D c) ≃ V where
  toFun x := x.2.val
  invFun x := ⟨Quotient.mk _ x,⟨x,rfl⟩⟩
  left_inv := by rintro ⟨c,⟨x,rfl⟩⟩; rfl
  right_inv _ := rfl

private theorem vertexComponent_head (D : GainDigraph V E G) (a : E) :
    (vertexComponents D).symm (D.head a) =
      ⟨(arcComponents D).symm a |>.1,
        (componentDigraph D ((arcComponents D).symm a).1).head ((arcComponents D).symm a).2⟩ := by
  apply Sigma.ext (same_component D a).symm
  exact heq_of_eq (Subtype.ext rfl)

private def sigmaSwitchEquiv {I J : Type*} {F : I → Type*} {H : J → Type*}
    (e : I ≃ J) (f : ∀ i, F i ≃ H (e i)) : (Σ i, F i) ≃ Σ j, H j := by
  let toFun (x : Σ i, F i) : Σ j, H j := ⟨e x.1,f x.1 x.2⟩
  apply Equiv.ofBijective toFun
  constructor
  · rintro ⟨i,a⟩ ⟨j,b⟩ he
    have h := e.injective (congrArg Sigma.fst he)
    subst j
    have hi := heq_iff_eq.mp (Sigma.mk.inj_iff.mp he).2
    exact congrArg (Sigma.mk i) ((f i).injective hi)
  · rintro ⟨j,b⟩
    obtain ⟨i,rfl⟩ := e.surjective j
    exact ⟨⟨i,(f i).symm b⟩,by simp [toFun]⟩

/-- Directed isomorphisms and gauges on the actual weak
components assemble into one on the original vertices and arcs. -/
noncomputable def switching_of_component_isos
    (D : GainDigraph V E G) (D' : GainDigraph V' E' G)
    (e : Components D Set.univ ≃ Components D' Set.univ)
    (h : ∀ c, SwitchingIso (componentDigraph D c) (componentDigraph D' (e c))) :
    SwitchingIso D D' := by
  let X := sigmaSwitchEquiv e (fun c => (h c).vertices)
  let Y := sigmaSwitchEquiv e (fun c => (h c).arcs)
  let φ := (vertexComponents D).symm.trans (X.trans (vertexComponents D'))
  let ψ := (arcComponents D).symm.trans (Y.trans (arcComponents D'))
  let η (x : V) := (h ((vertexComponents D).symm x).1).switch ((vertexComponents D).symm x).2
  refine ⟨φ,ψ,η,?_,?_,?_⟩
  · intro a
    let u := (arcComponents D).symm a
    have he := (h u.1).tail_eq u.2
    exact congrArg Subtype.val he
  · intro a
    let u := (arcComponents D).symm a
    have he := (h u.1).head_eq u.2
    have hV := congrArg Subtype.val he
    change D'.head (ψ a) = _
    simpa [φ,Equiv.trans_apply,vertexComponent_head D a,X,sigmaSwitchEquiv,u] using hV
  · intro a
    let u := (arcComponents D).symm a
    have he := (h u.1).gain_eq u.2
    simpa [η,ψ,Equiv.trans_apply,vertexComponent_head D a,componentDigraph,u,Y,sigmaSwitchEquiv] using he

abbrev IsolatedComponent (D : GainDigraph V E G) :=
  {c : Components D Set.univ // IsEmpty (ComponentArc D c)}

private noncomputable def splitComponents (D : GainDigraph V E G) :
    Components D Set.univ ≃ NontrivialComponent D ⊕ IsolatedComponent D := by
  classical
  let f (c : Components D Set.univ) : NontrivialComponent D ⊕ IsolatedComponent D :=
    if h : Nonempty (ComponentArc D c) then .inl ⟨c,h⟩
    else .inr ⟨c,⟨fun a => h ⟨a⟩⟩⟩
  let g : NontrivialComponent D ⊕ IsolatedComponent D → Components D Set.univ :=
    Sum.elim Subtype.val Subtype.val
  refine ⟨f,g,?_,?_⟩
  · intro c
    by_cases h : Nonempty (ComponentArc D c) <;> simp [f,g,h]
  · rintro (c|c)
    · simp [f,g,c.property]
    · have hn : ¬ Nonempty (ComponentArc D c.val) := fun ⟨a⟩ => c.property.false a
      simp [f,g,hn]

private noncomputable def isolated_component_iso
    (D : GainDigraph V E G) (D' : GainDigraph V' E' G)
    (x : IsolatedComponent D) (y : IsolatedComponent D') :
    SwitchingIso (componentDigraph D x.val) (componentDigraph D' y.val) := by
  classical
  letI : Fintype (ComponentVertex D x.val) := Fintype.ofFinite _
  letI : Fintype (ComponentVertex D' y.val) := Fintype.ofFinite _
  have h : Fintype.card (ComponentVertex D x.val)=Fintype.card (ComponentVertex D' y.val) := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
      isolated_component_vertex_card D x.val x.property,isolated_component_vertex_card D' y.val y.property]
  refine ⟨Fintype.equivOfCardEq h,
    ⟨fun a => (x.property.false a).elim,fun a => (y.property.false a).elim,
      fun a => (x.property.false a).elim,fun a => (y.property.false a).elim⟩,
    fun _ => 1,fun a => (x.property.false a).elim,
    fun a => (x.property.false a).elim,fun a => (x.property.false a).elim⟩

theorem switching_of_components_and_isolates
    (D : GainDigraph V E G) (D' : GainDigraph V' E' G)
    (e : NontrivialComponent D ≃ NontrivialComponent D')
    (h : ∀ c, Nonempty (SwitchingIso (componentDigraph D c.val) (componentDigraph D' (e c).val)))
    (hI : IsolateCount D=IsolateCount D') :
    Nonempty (SwitchingIso D D') := by
  classical
  letI : Fintype (IsolatedComponent D) := Fintype.ofFinite _
  letI : Fintype (IsolatedComponent D') := Fintype.ofFinite _
  have he : Fintype.card (IsolatedComponent D)=Fintype.card (IsolatedComponent D') := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    exact hI
  let ι : IsolatedComponent D ≃ IsolatedComponent D' := Fintype.equivOfCardEq he
  let C := (splitComponents D).trans ((Equiv.sumCongr e ι).trans (splitComponents D').symm)
  have hC (c : Components D Set.univ) :
      SwitchingIso (componentDigraph D c) (componentDigraph D' (C c)) := by
    obtain ⟨z,rfl⟩ := (splitComponents D).symm.surjective c
    rcases z with c | c
    · exact Classical.choice (h c)
    · exact isolated_component_iso D D' c (ι c)
  exact ⟨switching_of_component_isos D D' C hC⟩

end Saf.Scalar
