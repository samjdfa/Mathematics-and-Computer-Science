import OrientationPapers.NBCBasisSize

namespace Papers.BrokenCircuit

variable {n : ℕ} (cl : SpanRules n)

def emptyMask (n : ℕ) : Mask n := fun _ => false
def singletonMask (a : Fin n) : Mask n := adjoin (emptyMask n) a

@[simp] theorem selected_singleton (a i : Fin n) : Selected (singletonMask a) i ↔ i=a := by
  simp [singletonMask,emptyMask,Selected,adjoin]

def ParallelLabels (a b : Fin n) : Prop :=
  cl.spans (singletonMask a) b ∧ cl.spans (singletonMask b) a

private theorem span_parallel_target {A : Mask n} {a b : Fin n}
    (h : ParallelLabels cl a b) : cl.spans A a ↔ cl.spans A b := by
  have sub (i : Fin n) : Included (singletonMask i) (adjoin A i) :=
    fun j hj => selected_adjoin.mpr (.inr ((selected_singleton i j).mp hj))
  exact ⟨fun ha => cl.cut ha (cl.mono (sub a) h.1),fun hb => cl.cut hb (cl.mono (sub b) h.2)⟩

private theorem span_parallel_adjoin {A : Mask n} {a b j : Fin n}
    (h : ParallelLabels cl a b) : cl.spans (adjoin A a) j ↔ cl.spans (adjoin A b) j := by
  have sub (x y : Fin n) : Included (adjoin A x) (adjoin (adjoin A y) x) := by
    intro e he
    rcases selected_adjoin.mp he with ha | rfl
    · exact selected_adjoin.mpr (.inl (selected_adjoin.mpr (.inl ha)))
    · exact selected_adjoin.mpr (.inr rfl)
  have single (i : Fin n) : Included (singletonMask i) (adjoin A i) :=
    fun j hj => selected_adjoin.mpr (.inr ((selected_singleton i j).mp hj))
  exact ⟨fun ha => cl.cut (cl.mono (single b) h.2) (cl.mono (sub a b) ha),
    fun hb => cl.cut (cl.mono (single a) h.1) (cl.mono (sub b a) hb)⟩

theorem parallel_labels_equivalence (self : ∀ s j, Selected s j → cl.spans s j) :
    Equivalence (ParallelLabels cl) where
  refl := fun a => ⟨self _ _ ((selected_singleton a a).mpr rfl),self _ _ ((selected_singleton a a).mpr rfl)⟩
  symm := fun h => ⟨h.2,h.1⟩
  trans := fun ab bc => ⟨(span_parallel_target cl bc).mp ab.1,
    (span_parallel_target cl ab).mpr bc.2⟩

theorem parallel_pair_circuit (loopless : ∀ j, ¬cl.spans (emptyMask n) j) {a b : Fin n}
    (ne : a≠b) (par : ParallelLabels cl a b) : Circuit cl (adjoin (singletonMask a) b) := by
  let C := adjoin (singletonMask a) b
  have single (i : Fin n) : Independent cl (singletonMask i) := by
    intro e he h
    have eq := (selected_singleton i e).mp he
    subst e
    rw [singletonMask,omit_adjoin _ _ (by simp [emptyMask,Selected])] at h
    exact loopless _ h
  have bOut : ¬Selected (singletonMask a) b := fun h => ne ((selected_singleton a b).mp h).symm
  have delB : «omit» C b=singletonMask a := omit_adjoin _ _ bOut
  have delA : «omit» C a=singletonMask b := by
    apply selectedSet_injective
    ext j
    simp [C,singletonMask,ne,Ne.symm ne]
    tauto
  constructor
  · intro ind
    exact ind b (selected_adjoin.mpr (.inr rfl)) (delB.symm ▸ par.1)
  · intro i hi
    rcases selected_adjoin.mp hi with sa | rfl
    · have eq := (selected_singleton a i).mp sa
      rw [eq,delA]
      exact single _
    · rw [delB]
      exact single _

private theorem replace_parallel_independent (A : Mask n) (a b : Fin n)
    (absentA : ¬Selected A a) (absentB : ¬Selected A b) (par : ParallelLabels cl a b)
    (ind : Independent cl (adjoin A a)) : Independent cl (adjoin A b) := by
  intro j hj dep
  rcases selected_adjoin.mp hj with member | rfl
  · have ja : j≠a := fun eq => absentA (eq ▸ member)
    have jb : j≠b := fun eq => absentB (eq ▸ member)
    have compare (x : Fin n) (ne : j≠x) : «omit» (adjoin A x) j=adjoin («omit» A j) x := by
      apply selectedSet_injective
      ext i
      simp only [mem_selectedSet,selected_omit,selected_adjoin]
      exact ⟨fun h => h.1.elim (fun hi => .inl ⟨hi,h.2⟩) Or.inr,
        fun h => h.elim (fun hi => ⟨.inl hi.1,hi.2⟩) (fun eq => ⟨.inr eq,eq.symm ▸ Ne.symm ne⟩)⟩
    apply ind j (selected_adjoin.mpr (.inl member))
    rw [compare a ja]
    rw [compare b jb] at dep
    exact (span_parallel_adjoin cl par).mpr dep
  · rw [omit_adjoin A b absentB] at dep
    apply ind a (selected_adjoin.mpr (.inr rfl))
    rw [omit_adjoin A a absentA]
    exact (span_parallel_target cl par).mpr dep

/-- A circuit keeps its other members when any one label is
replaced by a parallel label outside the circuit. -/
theorem replace_parallel_circuit (C : Mask n) (a b : Fin n) (hc : Circuit cl C)
    (aC : Selected C a) (bOut : ¬Selected C b) (par : ParallelLabels cl a b) :
    Circuit cl (adjoin («omit» C a) b) := by
  let R := «omit» C a
  have aR : ¬Selected R a := by simp [R]
  have bR : ¬Selected R b := fun h => bOut (included_omit C a b h)
  have aSpan := circuit_spans_omitted cl hc aC
  have bSpan := (span_parallel_target cl par).mp aSpan
  constructor
  · intro ind
    apply ind b (selected_adjoin.mpr (.inr rfl))
    rw [omit_adjoin R b bR]
    exact bSpan
  · intro j hj
    rcases selected_adjoin.mp hj with jR | rfl
    · have ja : j≠a := (selected_omit.mp jR).2
      have jb : j≠b := fun e => bR (e ▸ jR)
      have eq (x : Fin n) (ne : j≠x) : «omit» (adjoin R x) j=adjoin («omit» R j) x := by
        apply selectedSet_injective
        ext i
        simp only [mem_selectedSet,selected_omit,selected_adjoin]
        by_cases e : i=x <;> simp [e,Ne.symm ne]
      rw [eq b jb]
      apply replace_parallel_independent cl («omit» R j) a b (fun h => aR (included_omit R j a h))
        (fun h => bR (included_omit R j b h)) par
      rw [← eq a ja,show adjoin R a=C from adjoin_omit C a aC]
      exact hc.2 j (included_omit C a j jR)
    · rw [omit_adjoin R b bR]
      exact hc.2 a aC

def RepresentativeLabel (a : Fin n) : Prop := ∀ b<a, ¬ParallelLabels cl a b

theorem exists_least_parallel_label (self : ∀ s j, Selected s j → cl.spans s j) (a : Fin n) :
    ∃ b, b≤a ∧ ParallelLabels cl a b ∧ RepresentativeLabel cl b := by
  have rel := parallel_labels_equivalence cl self
  obtain ⟨b,_,par,min⟩ := list_minimum (List.finRange n) (ParallelLabels cl a) Fin.val
    ⟨a,Papers.Graph.fin_mem n a,rel.refl a⟩
  refine ⟨b,min a (Papers.Graph.fin_mem n a) (rel.refl a),par,?_⟩
  intro i ib bi
  exact (not_le_of_gt ib) (min i (Papers.Graph.fin_mem n i) (rel.trans par bi))

/-- A nonrepresentative label is itself a broken circuit. -/
theorem nbc_uses_representatives (loopless : ∀ j, ¬cl.spans (emptyMask n) j)
    (S : Mask n) (nbc : ¬ContainsBrokenCircuit cl S) :
    ∀ a, Selected S a → RepresentativeLabel cl a := by
  intro a sa b ba ab
  let C := adjoin (singletonMask a) b
  apply nbc
  refine ⟨C,b,parallel_pair_circuit cl loopless (ne_of_gt ba) ab,
    selected_adjoin.mpr (.inr rfl),?_⟩
  intro i hi
  have saI : Selected (singletonMask a) i := (selected_adjoin.mp (selected_omit.mp hi).1).resolve_right
    (selected_omit.mp hi).2
  have eq := (selected_singleton a i).mp saI
  subst i
  simpa [Selected,above,sa,ba]

/-- Deleting all but the first label on each ray leaves exactly
the same NBC complex on the remaining labels. A deleted omitted
element of a circuit can be replaced by its earlier parallel
representative, preserving the entire broken face. -/
theorem nbc_parallel_restriction (self : ∀ s j, Selected s j → cl.spans s j)
    (loopless : ∀ j, ¬cl.spans (emptyMask n) j) (S : Mask n) :
    ¬ContainsBrokenCircuit cl S ↔
      (∀ a, Selected S a → RepresentativeLabel cl a) ∧
      ¬(∃ C a, Circuit cl C ∧ (∀ j, Selected C j → RepresentativeLabel cl j) ∧
        Selected C a ∧ Included («omit» C a) (above S a)) := by
  constructor
  · intro nbc
    refine ⟨nbc_uses_representatives cl loopless S nbc,?_⟩
    rintro ⟨C,a,hc,_,ha,sub⟩
    exact nbc ⟨C,a,hc,ha,sub⟩
  · rintro ⟨rep,no⟩ ⟨C,a,hc,ha,sub⟩
    obtain ⟨b,ba,par,first⟩ := exists_least_parallel_label cl self a
    have rest (j : Fin n) (hj : Selected («omit» C a) j) : Selected S j ∧ a<j := by
      simpa [Selected,above] using sub j hj
    by_cases eq : b=a
    · subst b
      refine no ⟨C,a,hc,?_ ,ha,sub⟩
      intro j hj
      by_cases e : j=a
      · simpa [e] using first
      · exact rep j (rest j (selected_omit.mpr ⟨hj,e⟩)).1
    · have lt : b<a := lt_of_le_of_ne ba eq
      have bOut : ¬Selected C b := fun h => (not_lt_of_ge lt.le) (rest b (selected_omit.mpr ⟨h,eq⟩)).2
      let D := adjoin («omit» C a) b
      refine no ⟨D,b,replace_parallel_circuit cl C a b hc ha bOut par,?_ ,
        selected_adjoin.mpr (.inr rfl),?_⟩
      · intro j hj
        rcases selected_adjoin.mp hj with tail | rfl
        · exact rep j (rest j tail).1
        · exact first
      · intro j hj
        have previous := (selected_adjoin.mp (selected_omit.mp hj).1).resolve_right
          (selected_omit.mp hj).2
        have q := rest j previous
        simp [Selected,above,q.1,lt.trans q.2]

end Papers.BrokenCircuit
