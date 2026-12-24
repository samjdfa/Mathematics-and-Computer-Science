import Saf.RootBounds

open scoped BigOperators

namespace Saf

variable {V E G : Type*} [Group G] [LinearOrder E]

def Greater (J : Finset E) (e : E) := J.filter (fun z => e < z)

def activeEdge (D : GainDigraph V E G) (J : Finset E) (e : E) : Prop :=
  (componentSetoid D (↑(Greater J e))).r (D.tail e) (D.head e)

noncomputable def activeEdges (D : GainDigraph V E G) (success J : Finset E) : Finset E := by
  classical
  exact success.filter (activeEdge D J)

def toggleEdge (J : Finset E) (e : E) : Finset E :=
  if e ∈ J then J.erase e else insert e J

theorem toggle_mem_self (J : Finset E) (e : E) : e ∈ toggleEdge J e ↔ e ∉ J := by
  by_cases h : e ∈ J <;> simp [toggleEdge,h]

theorem toggle_mem_other (J : Finset E) {e t : E} (h : t ≠ e) :
    t ∈ toggleEdge J e ↔ t ∈ J := by
  by_cases he : e ∈ J <;> simp [toggleEdge,he,h]

theorem toggle_involution (J : Finset E) (e : E) : toggleEdge (toggleEdge J e) e = J := by
  ext t
  by_cases h : t = e
  · subst t
    simp [toggle_mem_self]
  · simp [toggle_mem_other _ h]

theorem greater_toggle (J : Finset E) {e t : E} (h : e ≤ t) :
    Greater (toggleEdge J e) t = Greater J t := by
  ext z
  simp only [Greater,Finset.mem_filter]
  constructor
  · rintro ⟨hz,htz⟩
    have hne : z ≠ e := fun he => (not_lt_of_ge (he.symm ▸ h)) htz
    exact ⟨(toggle_mem_other J hne).mp hz,htz⟩
  · rintro ⟨hz,htz⟩
    have hne : z ≠ e := fun he => (not_lt_of_ge (he.symm ▸ h)) htz
    exact ⟨(toggle_mem_other J hne).mpr hz,htz⟩

theorem active_at_or_above_unchanged (D : GainDigraph V E G) (success J : Finset E)
    {e t : E} (h : e ≤ t) :
    t ∈ activeEdges D success (toggleEdge J e) ↔ t ∈ activeEdges D success J := by
  simp [activeEdges,activeEdge,greater_toggle J h]

/-- The greatest active successful edge remains the greatest one
after the toggle. Smaller activity can change and is irrelevant. -/
theorem max_active_toggle (D : GainDigraph V E G) (success J : Finset E) (e : E)
    (he : e ∈ activeEdges D success J)
    (hmax : ∀ t ∈ activeEdges D success J, t ≤ e) :
    e ∈ activeEdges D success (toggleEdge J e) ∧
      ∀ t ∈ activeEdges D success (toggleEdge J e), t ≤ e := by
  refine ⟨(active_at_or_above_unchanged D success J le_rfl).mpr he,?_⟩
  intro t ht
  by_cases h : t ≤ e
  · exact h
  · exact hmax t ((active_at_or_above_unchanged D success J (le_of_not_ge h)).mp ht)

private theorem transport_component (D : GainDigraph V E G) {S T : Set E}
    (h : ∀ e ∈ S, (componentSetoid D T).r (D.tail e) (D.head e))
    {x y : V} (p : (componentSetoid D S).r x y) : (componentSetoid D T).r x y := by
  change Relation.EqvGen (selectedEdge D S) x y at p
  induction p with
  | rel x y p =>
    obtain ⟨e,he,rfl,rfl⟩ := p
    exact h e he
  | refl x => exact (componentSetoid D T).iseqv.refl x
  | symm _ _ _ ih => exact (componentSetoid D T).iseqv.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact (componentSetoid D T).iseqv.trans ih₁ ih₂

/-- The active edge already has both endpoints in one component
without it, so toggling it preserves the full component partition. -/
theorem toggle_components (D : GainDigraph V E G) (J : Finset E) (e : E)
    (he : activeEdge D J e) :
    componentSetoid D (↑(toggleEdge J e)) = componentSetoid D (↑J) := by
  apply Setoid.ext
  intro x y
  have hforward : (↑(Greater J e) : Set E) ⊆ (↑J : Set E) :=
    fun t ht => (Finset.mem_filter.mp ht).1
  have hbackward : (↑(Greater J e) : Set E) ⊆ (↑(toggleEdge J e) : Set E) := by
    intro t ht
    have hn : t ≠ e := ne_of_gt (Finset.mem_filter.mp ht).2
    exact (toggle_mem_other J hn).mpr ((Finset.mem_filter.mp ht).1)
  have same (S : Set E) (hS : (↑(Greater J e) : Set E) ⊆ S) :
      (componentSetoid D S).r (D.tail e) (D.head e) :=
    transport_component D (fun t ht => Relation.EqvGen.rel _ _ ⟨t,hS ht,rfl,rfl⟩) he
  constructor
  · apply transport_component
    intro t ht
    by_cases h : t = e
    · subst t
      exact same (↑J) hforward
    · exact Relation.EqvGen.rel _ _ ⟨t,(toggle_mem_other J h).mp ht,rfl,rfl⟩
  · apply transport_component
    intro t ht
    by_cases h : t = e
    · subst t
      exact same (↑(toggleEdge J e)) hbackward
    · exact Relation.EqvGen.rel _ _ ⟨t,(toggle_mem_other J h).mpr ht,rfl,rfl⟩

/-- Missing a directed cut is exactly constancy of that cut's
membership indicator on the selected components. -/
theorem cut_missed_iff_components (D : GainDigraph V E G) (J : Set E) (U : Set V)
    (hc : DirectedCut D U) :
    (¬ ∃ e ∈ J, D.tail e ∈ U ∧ D.head e ∉ U) ↔
      ∀ x y, (componentSetoid D J).r x y → (x ∈ U ↔ y ∈ U) := by
  classical
  constructor
  · intro h x y hxy
    have ht : Ties D J (fun v => decide (v ∈ U)) := by
      intro e he
      by_cases htail : D.tail e ∈ U
      · have hh : D.head e ∈ U := by by_contra H; exact h ⟨e,he,htail,H⟩
        simp [htail,hh]
      · have hh : D.head e ∉ U := fun H => htail (hc.2 e H)
        simp [htail,hh]
    have he := ht.component_constant hxy
    exact decide_eq_decide.mp he
  · rintro h ⟨e,he,ht,hh⟩
    exact hh ((h _ _ (Relation.EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩)).mp ht)

theorem toggle_dijoin (D : GainDigraph V E G) (J : Finset E) (e : E)
    (he : activeEdge D J e) : Dijoin D (↑(toggleEdge J e)) ↔ Dijoin D (↑J) := by
  classical
  have hpart := toggle_components D J e he
  have cut_iff (U : Set V) (hu : DirectedCut D U) :
      (∃ e ∈ (↑(toggleEdge J e) : Set E), D.tail e ∈ U ∧ D.head e ∉ U) ↔
      (∃ e ∈ (↑J : Set E), D.tail e ∈ U ∧ D.head e ∉ U) := by
    apply not_iff_not.mp
    rw [cut_missed_iff_components D _ U hu, cut_missed_iff_components D _ U hu,hpart]
  exact ⟨fun h U hu => (cut_iff U hu).mp (h U hu),fun h U hu => (cut_iff U hu).mpr (h U hu)⟩

/-- The toggle changes the parity of the size and hence the sign. -/
theorem toggle_sign (J : Finset E) (e : E) :
    (-1 : ℚ)^(toggleEdge J e).card = -((-1 : ℚ)^J.card) := by
  by_cases he : e ∈ J
  · have hc : (J.erase e).card+1 = J.card := by
      rw [Finset.card_erase_of_mem he]
      have := Finset.card_pos.mpr (show J.Nonempty from ⟨e,he⟩)
      omega
    rw [toggleEdge, if_pos he, ← hc, pow_succ]
    ring
  · rw [toggleEdge,if_neg he,Finset.card_insert_of_notMem he,pow_succ]
    ring

end Saf
