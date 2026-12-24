import OrientationPapers.TopCountRadon

namespace Papers.BrokenCircuit

variable {n : Nat} (cl : SpanRules n)

def FullBasis (s : Mask n) : Prop := Independent cl s ∧ ∀ j, cl.spans s j

def BasisBefore (s t : Mask n) : Prop :=
  ∃ a, Selected s a ∧ ¬ Selected t a ∧ ∀ j, j<a → s j=t j

theorem before_irrefl (s : Mask n) : ¬BasisBefore s s := by
  rintro ⟨a,yes,no,_⟩
  exact no yes

theorem before_trans {s t u : Mask n} (st : BasisBefore s t) (tu : BasisBefore t u) :
    BasisBefore s u := by
  obtain ⟨a,sa,ta,h⟩ := st
  obtain ⟨b,tb,ub,k⟩ := tu
  rcases lt_trichotomy a b with lt | rfl | gt
  · exact ⟨a,sa,fun ua => ta (k a lt ▸ ua),fun j hj => (h j hj).trans (k j (hj.trans lt))⟩
  · exact False.elim (ta tb)
  · exact ⟨b,(h b gt).symm ▸ tb,ub,fun j hj => (h j (hj.trans gt)).trans (k j hj)⟩

theorem before_total {s t : Mask n} (different : s≠t) : BasisBefore s t ∨ BasisBefore t s := by
  classical
  have missing : ∃ a, s a≠t a := by by_contra! no; exact different (funext no)
  obtain ⟨a,nz⟩ := missing
  obtain ⟨e,_,difference,min⟩ := list_minimum (List.finRange n) (fun j => s j≠t j) Fin.val
    ⟨a,Papers.Graph.fin_mem n a,nz⟩
  have eq (i : Fin n) (hi : i<e) : s i=t i := by
    by_contra ni
    exact (not_le_of_gt hi) (min i (Papers.Graph.fin_mem n i) ni)
  cases sE : s e <;> cases tE : t e <;> simp_all [Selected]
  · exact Or.inr ⟨e,tE,by simp [Selected,sE],fun j hj => (eq j hj).symm⟩
  · exact Or.inl ⟨e,sE,by simp [Selected,tE],eq⟩

private theorem before_for_exchange (B : Mask n) (a b : Fin n)
    (outside : ¬ Selected B a) (ab : a<b) : BasisBefore (adjoin («omit» B b) a) B := by
  refine ⟨a,selected_adjoin.mpr (.inr rfl),outside,?_⟩
  intro j hj
  have ja : j≠a := ne_of_lt hj
  have jb : j≠b := ne_of_lt (hj.trans ab)
  simp [adjoin,«omit»,ja,jb]

theorem independent_subset {A B : Mask n} (sub : Included A B) (ind : Independent cl B) :
    Independent cl A := by
  intro j hj dep
  apply ind j (sub j hj)
  exact cl.mono (fun i hi => selected_omit.mpr
    ⟨sub i (selected_omit.mp hi).1,(selected_omit.mp hi).2⟩) dep

theorem noBroken_subset {A B : Mask n} (sub : Included A B)
    (no : ¬ ContainsBrokenCircuit cl B) : ¬ ContainsBrokenCircuit cl A := by
  rintro ⟨c,a,hc,ca,contained⟩
  apply no
  refine ⟨c,a,hc,ca,?_⟩
  intro j hj
  have p := contained j hj
  simp only [Selected,above,Bool.and_eq_true,decide_eq_true_eq] at p ⊢
  exact ⟨sub j p.1,p.2⟩

theorem independent_add_outside (s : Mask n) (a : Fin n)
    (ind : Independent cl s) (out : ¬ cl.spans s a)
    (self : ∀ s j, Selected s j → cl.spans s j) : Independent cl (adjoin s a) := by
  have aMissing : ¬Selected s a := fun h => out (self s a h)
  intro j hj dep
  by_cases e : j=a
  · subst j
    rw [omit_adjoin s a aMissing] at dep
    exact out dep
  · have js := (selected_adjoin.mp hj).resolve_right e
    let base := «omit» s j
    have included : Included («omit» (adjoin s a) j) (adjoin base a) := by
      intro i hi
      rcases selected_adjoin.mp (selected_omit.mp hi).1 with inS | atA
      · exact selected_adjoin.mpr (.inl (selected_omit.mpr ⟨inS,(selected_omit.mp hi).2⟩))
      · exact selected_adjoin.mpr (.inr atA)
    have sp := cl.exchange (ind j js) (cl.mono included dep)
    exact out (by simpa [base,adjoin_omit s j js] using sp)

/-- Exchanging a member of the fundamental circuit preserves a
full basis. The appended element is independent of the retained
ridge by closure exchange. -/
theorem full_basis_circuit_exchange (B c : Mask n) (base : FullBasis cl B)
    (a e : Fin n) (noA : ¬ Selected B a) (eB : Selected B e)
    (circ : Circuit cl c) (eC : Selected c e) (inUnion : Included c (adjoin B a))
    (self : ∀ s j, Selected s j → cl.spans s j) : FullBasis cl (adjoin («omit» B e) a) := by
  let ridge := «omit» B e
  let R := adjoin ridge a
  have eNeA : e≠a := fun h => noA (h ▸ eB)
  have sub : Included («omit» c e) R := by
    intro j hj
    rcases selected_adjoin.mp (inUnion j (selected_omit.mp hj).1) with jB | eq
    · exact selected_adjoin.mpr (.inl (selected_omit.mpr ⟨jB,(selected_omit.mp hj).2⟩))
    · exact selected_adjoin.mpr (.inr eq)
  have spane : cl.spans R e := cl.mono sub (circuit_spans_omitted cl circ eC)
  have outside : ¬ cl.spans ridge a := fun ha => base.1 e eB (cl.cut ha spane)
  have indepR := independent_add_outside cl ridge a
    (independent_subset cl (included_omit B e) base.1) outside self
  have expanded : Included B (adjoin R e) := by
    intro j hj
    by_cases eq : j=e
    · exact selected_adjoin.mpr (.inr eq)
    · exact selected_adjoin.mpr (.inl (selected_adjoin.mpr (.inl (selected_omit.mpr ⟨hj,eq⟩))))
  exact ⟨indepR,fun j => cl.cut spane (cl.mono expanded (base.2 j))⟩

theorem least_available (L : List (Mask n)) (good : Mask n → Prop)
    (one : ∃ S∈L, good S) : ∃ S∈L, good S ∧ ∀ T∈L, good T → ¬ BasisBefore T S := by
  classical
  induction L with
  | nil => simp at one
  | cons A L ih =>
    by_cases tail : ∃ S∈L, good S
    · obtain ⟨S,hs,gs,minimum⟩ := ih tail
      by_cases head : good A ∧ BasisBefore A S
      · refine ⟨A,List.mem_cons_self,head.1,?_⟩
        intro T ht gt earlier
        rcases List.mem_cons.mp ht with rfl | hr
        · exact before_irrefl _ earlier
        · exact minimum T hr gt (before_trans earlier head.2)
      · refine ⟨S,List.mem_cons_of_mem _ hs,gs,?_⟩
        intro T ht gt earlier
        rcases List.mem_cons.mp ht with rfl | hr
        · exact head ⟨gt,earlier⟩
        · exact minimum T hr gt earlier
    · obtain ⟨S,hs,goodS⟩ := one
      have eq : S=A := (List.mem_cons.mp hs).resolve_right (fun h => tail ⟨S,h,goodS⟩)
      subst S
      exact ⟨A,List.mem_cons_self,goodS,fun T ht gt h => (List.mem_cons.mp ht).elim
        (fun e => before_irrefl A (e ▸ h)) (fun h => tail ⟨T,h,gt⟩)⟩

/-- The first full basis containing an NBC face is NBC. An
internal broken circuit would allow replacing a vertex outside
the prescribed face by its smaller omitted member. -/
theorem least_containing_basis_nbc (S B : Mask n)
    (face : ¬ ContainsBrokenCircuit cl S) (basis : FullBasis cl B) (inside : Included S B)
    (least : ∀ V, FullBasis cl V → Included S V → ¬ BasisBefore V B)
    (self : ∀ s j, Selected s j → cl.spans s j) : ¬ ContainsBrokenCircuit cl B := by
  classical
  rintro ⟨c,a,hc,ac,contained⟩
  have old (j : Fin n) (h : Selected («omit» c a) j) : Selected B j ∧ a<j := by
    have z := contained j h
    simpa only [Selected,above,Bool.and_eq_true,decide_eq_true_eq] using z
  have out : ¬Selected B a := by
    intro h
    apply hc.1
    apply independent_subset cl _ basis.1
    intro j hj
    by_cases ja : j=a
    · simpa [ja] using h
    · exact (old j (selected_omit.mpr ⟨hj,ja⟩)).1
  obtain ⟨e,ec,missing⟩ : ∃ e, Selected («omit» c a) e ∧ ¬ Selected S e := by
    by_contra! no
    apply face
    refine ⟨c,a,hc,ac,?_⟩
    intro j hj
    simp only [Selected,above,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨no j hj,(old j hj).2⟩
  have eB := (old e ec).1
  have cIn : Included c (adjoin B a) := by
    intro j hj
    by_cases eq : j=a
    · exact selected_adjoin.mpr (.inr eq)
    · exact selected_adjoin.mpr (.inl (old j (selected_omit.mpr ⟨hj,eq⟩)).1)
  let V := adjoin («omit» B e) a
  have vBasis := full_basis_circuit_exchange cl B c basis a e out eB hc (selected_omit.mp ec).1 cIn self
  have contain : Included S V := fun j hj => selected_adjoin.mpr (.inl
    (selected_omit.mpr ⟨inside j hj,fun eq => missing (eq ▸ hj)⟩))
  exact least V vBasis contain (before_for_exchange B a e out (old e ec).2)

/-- Lexicographic shelling criterion for NBC full bases. The
preceding basis meets the current basis in a ridge and that ridge
contains the intersection with the originally preceding facet. -/
theorem nbc_shelling_ridge (A B : Mask n) (aBasis : FullBasis cl A) (bBasis : FullBasis cl B)
    (bNBC : ¬ ContainsBrokenCircuit cl B) (earlier : BasisBefore A B)
    (self : ∀ s j, Selected s j → cl.spans s j) :
    ∃ V e, FullBasis cl V ∧ ¬ ContainsBrokenCircuit cl V ∧ BasisBefore V B ∧ Selected B e ∧
      (∀ j, Selected B j → (Selected V j ↔ j≠e)) ∧
      ∀ j, Selected A j → Selected B j → Selected V j := by
  classical
  obtain ⟨a,aA,aOut,first⟩ := earlier
  have dep : ¬ Independent cl (adjoin B a) := fun ind =>
    ind a (selected_adjoin.mpr (.inr rfl)) (by simpa [omit_adjoin B a aOut] using bBasis.2 a)
  obtain ⟨c,circ,contained⟩ := exists_circuit_of_dependent cl dep
  obtain ⟨e,eC,eOut⟩ : ∃ e, Selected c e ∧ ¬ Selected A e := by
    by_contra! every
    exact circ.1 (independent_subset cl every aBasis.1)
  have eNeA : e≠a := fun h => eOut (h.symm ▸ aA)
  have eB : Selected B e := (selected_adjoin.mp (contained e eC)).resolve_right eNeA
  have ae : a<e := by
    by_contra! no
    have lt : e<a := by omega
    have eA : Selected A e := by simpa [Selected,first e lt] using eB
    exact eOut eA
  let ridge := «omit» B e
  let firstCandidate := adjoin ridge a
  have candidate := full_basis_circuit_exchange cl B c bBasis a e aOut eB circ eC contained self
  have rSub : Included ridge firstCandidate := fun j hj => selected_adjoin.mpr (.inl hj)
  have candidateEarlier := before_for_exchange B a e aOut ae
  let good (J : Mask n) : Prop := FullBasis cl J ∧ Included ridge J
  obtain ⟨V,_,⟨vBasis,keep⟩,least⟩ := least_available (masks n).items good
    ⟨firstCandidate,(masks n).full _,candidate,rSub⟩
  have vNBC := least_containing_basis_nbc cl ridge V (noBroken_subset cl (included_omit B e) bNBC)
    vBasis keep (fun J jBasis rKeep => least J ((masks n).full _) ⟨jBasis,rKeep⟩) self
  have vEarlier : BasisBefore V B := by
    by_cases e : V=firstCandidate
    · simpa [e] using candidateEarlier
    · rcases before_total e with h | h
      · exact before_trans h candidateEarlier
      · exact False.elim (least firstCandidate ((masks n).full _) ⟨candidate,rSub⟩ h)
  have noE : ¬Selected V e := by
    intro eV
    have all : Included B V := by
      intro j hj
      by_cases e : j=e
      · simpa [e] using eV
      · exact keep j (selected_omit.mpr ⟨hj,e⟩)
    obtain ⟨j,jV,jB,_⟩ := vEarlier
    exact vBasis.1 j jV (cl.mono (fun i hi => selected_omit.mpr
      ⟨all i hi,fun eq => jB (eq ▸ hi)⟩) (bBasis.2 j))
  refine ⟨V,e,vBasis,vNBC,vEarlier,eB,?_ ,?_⟩
  · intro j hj
    exact ⟨fun h eq => noE (eq ▸ h),fun ne => keep j (selected_omit.mpr ⟨hj,ne⟩)⟩
  · intro j hjA hjB
    exact keep j (selected_omit.mpr ⟨hjB,fun eq => eOut (eq ▸ hjA)⟩)

end Papers.BrokenCircuit
