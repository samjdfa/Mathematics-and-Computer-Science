import Saf.TopologicalPresentations

namespace Saf.Scalar

variable {V E V' E' V'' E'' G : Type*} [Group G]

def SwitchingIso.refl (D : GainDigraph V E G) : SwitchingIso D D :=
  ⟨Equiv.refl _,Equiv.refl _,fun _ => 1,fun _ => rfl,fun _ => rfl,fun _ => by simp⟩

def SwitchingIso.symm {D : GainDigraph V E G} {D' : GainDigraph V' E' G}
    (h : SwitchingIso D D') : SwitchingIso D' D where
  vertices := h.vertices.symm
  arcs := h.arcs.symm
  switch x := (h.switch (h.vertices.symm x))⁻¹
  tail_eq e := by
    have ht := h.tail_eq (h.arcs.symm e)
    simpa using (congrArg h.vertices.symm ht).symm
  head_eq e := by
    have ht := h.head_eq (h.arcs.symm e)
    simpa using (congrArg h.vertices.symm ht).symm
  gain_eq e := by
    have ht := h.tail_eq (h.arcs.symm e)
    have hh := h.head_eq (h.arcs.symm e)
    have hg := h.gain_eq (h.arcs.symm e)
    rw [h.arcs.apply_symm_apply] at ht hh hg
    rw [ht,hh,h.vertices.symm_apply_apply,h.vertices.symm_apply_apply,hg]
    simp [mul_assoc]

def SwitchingIso.trans {D : GainDigraph V E G} {D' : GainDigraph V' E' G}
    {D'' : GainDigraph V'' E'' G} (h : SwitchingIso D D') (h' : SwitchingIso D' D'') :
    SwitchingIso D D'' where
  vertices := h.vertices.trans h'.vertices
  arcs := h.arcs.trans h'.arcs
  switch x := h.switch x*h'.switch (h.vertices x)
  tail_eq e := by simp [h'.tail_eq,h.tail_eq]
  head_eq e := by simp [h'.head_eq,h.head_eq]
  gain_eq e := by
    simp [h'.gain_eq,h.gain_eq,h.tail_eq,h.head_eq,mul_assoc]

theorem SwitchingIso.connected {D : GainDigraph V E G} {D' : GainDigraph V' E' G}
    (h : SwitchingIso D D') (hD : Connected D) : Connected D' := by
  have hLift {x y : V} (hxy : Relation.EqvGen (selectedEdge D Set.univ) x y) :
      Relation.EqvGen (selectedEdge D' Set.univ) (h.vertices x) (h.vertices y) := by
    induction hxy with
    | rel x y hr =>
      obtain ⟨e,_,rfl,rfl⟩ := hr
      exact .rel _ _ ⟨h.arcs e,Set.mem_univ _,h.tail_eq e,h.head_eq e⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  intro x y
  simpa using hLift (hD (h.vertices.symm x) (h.vertices.symm y))

variable [Fintype V] [Fintype E] [Fintype G]

/-- Every nonempty simple ranked input has a numbered presentation
among the finite arc-choice tables. This construction retains
all labels and uses switching function identically one. -/
theorem represented_by_numbered (D : RankedDigraph V E G) (N : ℕ)
    (hPos : 0<Fintype.card V) (hSize : Fintype.card V≤N) (hSimple : SimpleArcs D.digraph) :
    ∃ P : NumberedPresentation N G, Nonempty (SwitchingIso D.digraph P.digraph) := by
  classical
  obtain ⟨ρ,hρ⟩ := topological_numbering D
  let k : Fin N := ⟨Fintype.card V-1,by omega⟩
  have hk : Fintype.card V=k.val+1 := by dsimp [k]; omega
  let φ := ρ.trans (finCongr hk)
  have hCast : k.val+1≤N := k.isLt
  let lift (a : ForwardPair (k.val+1)) : ForwardPair N :=
    ⟨(Fin.castLE hCast a.val.1,Fin.castLE hCast a.val.2),a.property⟩
  have hLift : Function.Injective lift := by
    intro a b he
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext (congrArg (fun r : ForwardPair N => r.val.1.val) he)
    · exact Fin.ext (congrArg (fun r : ForwardPair N => r.val.2.val) he)
  let slot (e : E) : ForwardPair (k.val+1) :=
    ⟨(φ (D.digraph.tail e),φ (D.digraph.head e)),hρ e⟩
  have hSlot : Function.Injective slot := by
    intro e d he
    exact hSimple e d (φ.injective (congrArg (fun r : ForwardPair (k.val+1) => r.val.1) he))
      (φ.injective (congrArg (fun r : ForwardPair (k.val+1) => r.val.2) he))
  let w (a : ForwardPair N) : Option G :=
    if h : ∃ e, lift (slot e)=a then some (D.digraph.gain (Classical.choose h)) else none
  let P : NumberedPresentation N G := ⟨k,w⟩
  have hKnown (e : E) : w (lift (slot e))=some (D.digraph.gain e) := by
    let h : ∃ d, lift (slot d)=lift (slot e) := ⟨e,rfl⟩
    have ht := hSlot (hLift (Classical.choose_spec h))
    simpa [w,h] using congrArg (fun d => some (D.digraph.gain d)) ht
  have hUnknown (a : ForwardPair (k.val+1)) (h : (w (lift a)).isSome) :
      ∃ e, slot e=a := by
    by_contra hn
    have hn' : ¬ ∃ e, lift (slot e)=lift a := fun ⟨e,he⟩ => hn ⟨e,hLift he⟩
    simp [w,hn'] at h
  let ψ₀ (e : E) : P.arcs := ⟨slot e,by
    change (w (lift (slot e))).isSome
    rw [hKnown]
    rfl⟩
  have hΨ : Function.Bijective ψ₀ := by
    refine ⟨fun e d h => hSlot (congrArg Subtype.val h),?_⟩
    intro a
    obtain ⟨e,he⟩ := hUnknown a.val a.property
    exact ⟨e,Subtype.ext he⟩
  let ψ := Equiv.ofBijective ψ₀ hΨ
  refine ⟨P,⟨⟨φ,ψ,fun _ => 1,fun _ => rfl,fun _ => rfl,?_⟩⟩⟩
  intro e
  have h := hKnown e
  change (w (lift (slot e))).get (ψ₀ e).property =
    (1:G)⁻¹*D.digraph.gain e*1
  simp [h]

theorem NumberedPresentation.simple {N : ℕ} (P : NumberedPresentation N G) :
    SimpleArcs P.digraph := by
  intro e d hT hH
  exact Subtype.ext (Subtype.ext (Prod.ext hT hH))

theorem NumberedPresentation.arc_count_le {N : ℕ} (P : NumberedPresentation N G) :
    Nat.card P.arcs≤N.choose 2 := by
  rw [← forwardPair_card N]
  exact Nat.card_le_card_of_injective (P.toForwardPair ∘ Subtype.val) (by
    intro a b he
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · exact congrArg (fun r : ForwardPair N => r.val.1.val) he
    · exact congrArg (fun r : ForwardPair N => r.val.2.val) he)

abbrev ConnectedPresentation (N : ℕ) (G : Type*) [Group G] :=
  {P : NumberedPresentation N G // Connected P.digraph ∧ Nonempty P.arcs}

def presentationSetoid (N : ℕ) (G : Type*) [Group G] :
    Setoid (ConnectedPresentation N G) where
  r P Q := Nonempty (SwitchingIso P.val.digraph Q.val.digraph)
  iseqv := ⟨fun P => ⟨SwitchingIso.refl P.val.digraph⟩,
    fun ⟨h⟩ => ⟨h.symm⟩,fun ⟨h⟩ ⟨h'⟩ => ⟨h.trans h'⟩⟩

abbrev ComponentClass (N : ℕ) (G : Type*) [Group G] :=
  Quotient (presentationSetoid N G)

noncomputable def componentRepresentative {N : ℕ} (c : ComponentClass N G) :
    ConnectedPresentation N G :=
  Quotient.out c

theorem component_representatives_inequivalent {N : ℕ} (c d : ComponentClass N G) (h : c≠d) :
    ¬ Nonempty (SwitchingIso (componentRepresentative c).val.digraph
      (componentRepresentative d).val.digraph) := by
  intro he
  have hq := Quotient.sound he
  unfold componentRepresentative at hq
  rw [Quotient.out_eq,Quotient.out_eq] at hq
  exact h hq

end Saf.Scalar
