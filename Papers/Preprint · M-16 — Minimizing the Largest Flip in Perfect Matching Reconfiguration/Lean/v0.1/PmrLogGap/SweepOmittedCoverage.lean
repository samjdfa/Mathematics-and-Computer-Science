import PmrLogGap.SweepOmitted

namespace PmrLogGap.Boundary

variable {E V : Type*} [DecidableEq E] [Fintype E] [DecidableEq V]

/-- The unchanged suffix edges cover precisely the vertices
that were omitted and lie on none of the restored paths.
The other coverage is supplied by kept edges or the masks. -/
theorem canonical_omitted_coverage (l r : E → V) (Z : Finset V) (M N : Finset E)
    (dM dN : V → Prop) [DecidablePred dM] [DecidablePred dN]
    (hM : CoversExactly l r dM M) (hN : CoversExactly l r dN N)
    (side : V → Bool) (hL : ∀ e, side (l e)=true) (hR : ∀ e, side (r e)=false)
    (I : MarkedPathInventory (SuffixArc l r Z M N) (SuffixMarked l r Z M N dM dN))
    (P : ∀ s, SuffixPath l r (I.component s).extra)
    (hV : ∀ s i, (P s).vertex i=((I.component s).vertex i).val)
    (hEdges : ∀ s i, (P s).edge i∈M∪N)
    (hm : ∀ s, ∃ m n', PathCover m ∧ PathCover n' ∧ (P s).chosen m=M∩(P s).edges ∧
      (P s).chosen n'=N∩(P s).edges)
    (kept : Finset V)
    (hOutside : ∀ x∉kept, x∈Z)
    (hMark : ∀ x : Z, SuffixMarked l r Z M N dM dN x → x.val∈kept)
    (hKept : ∀ x : Z, x.val∈kept → SuffixMarked l r Z M N dM dN x ∨ ∃ s, (P s).Interior x.val)
    (A : Finset E) (d : V → Prop) [DecidablePred d] (hA : A⊆M∪N)
    (hD : ∀ x, d x → dM x ∨ dN x) (hCover : CoversExactly l r d A) :
    let pathEdges := Finset.univ.biUnion (fun s => (P s).edges)
    let omitted := omittedEdges l r Z A pathEdges
    (∀ x∈kept, incident l r omitted x=∅) ∧
    (∀ x∉kept, (∃ s, (P s).Interior x) → ¬d x ∧ incident l r omitted x=∅) ∧
    (∀ x∉kept, (¬∃ s, (P s).Interior x) → (incident l r omitted x).card=if d x then 0 else 1) := by
  classical
  let S := MarkedPathInventory.Source (SuffixArc l r Z M N) (SuffixMarked l r Z M N dM dN)
  let allPathEdges := (Finset.univ : Finset S).biUnion (fun s => (P s).edges)
  let omitted := omittedEdges l r Z A allPathEdges
  have hEmpty (x : V) (h : ∀ e∈A, l e∈Z → r e∈Z → Touches l r x e → e∈allPathEdges) :
      incident l r omitted x=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he,ht⟩ := Finset.mem_filter.mp he
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp he
    obtain ⟨hm,hl,hr⟩ := Finset.mem_filter.mp ha
    exact hn (h e hm hl hr ht)
  have hInside (x : V) (h : ∃ s, (P s).Interior x) : incident l r omitted x=∅ := by
    obtain ⟨s,hs⟩ := h
    obtain ⟨m,n',hM',hN',hm',hn'⟩ := hm s
    apply hEmpty x
    intro e he _ _ heT
    exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,
      old_internal_at_component_interior l r M N dM dN hM hN _ (P s) m n' hM' hN' hm' hn' hs (hA he) heT⟩
  have hNoMark (x : V) (hx : x∉kept) :
      ¬SuffixMarked l r Z M N dM dN ⟨x,hOutside x hx⟩ :=
    fun h => hx (hMark _ h)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    apply hEmpty x
    intro e he hl hr heT
    have hxZ : x∈Z := heT.elim (fun h => h ▸ hl) (fun h => h ▸ hr)
    obtain ⟨s,hs⟩ := internal_edge_at_kept_suffix l r Z M N dM dN hM hN I P hm
      (fun s x hx₀ hx₁ e h₀ ht h₁ h₂ =>
        old_edge_at_marked_component l r Z M N side hL hR dM dN hM hN I s (P s) (hV s)
          (hEdges s) x hx₀ hx₁ e h₀ ht h₁ h₂)
      ⟨x,hxZ⟩ (hKept ⟨x,hxZ⟩ hx) e (hA he) heT hl hr
    exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,hs⟩
  · intro x hx hi
    exact ⟨fun h => (hD x h).elim (fun hm => hNoMark x hx (Or.inl hm))
      (fun hn => hNoMark x hx (Or.inr (Or.inl hn))),hInside x hi⟩
  · intro x hx hi
    have hNo : ∀ e∈allPathEdges, ¬ Touches l r x e := by
      intro e he ht
      obtain ⟨s,_,he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
      have hVertex : x∈Set.range (P s).vertex := (((P s).touches_edge i x).mp ht).elim
        (fun h => ⟨i.castSucc,h⟩) (fun h => ⟨i.succ,h⟩)
      rcases ((P s).range_iff x).mp hVertex with h|h|h
      · have he : ⟨x,hOutside x hx⟩=(I.component s).vertex 0 := Subtype.ext (h.trans (hV s 0))
        exact hNoMark x hx (he.symm ▸ (I.component s).first.symm ▸ s.property.1)
      · have he : ⟨x,hOutside x hx⟩=(I.component s).finish := Subtype.ext (h.trans (hV s _))
        exact hNoMark x hx (he.symm ▸ (I.component s).last_marked)
      · exact hi ⟨s,h⟩
    rw [omitted_incidence_unchanged l r Z M N allPathEdges dM dN ⟨x,hOutside x hx⟩
      (hNoMark x hx) hNo A hA,hCover]

/-- Any lifted edge at a suffix vertex is either one of the
guessed original crossing edges or one of the old union
edges. This supplies the agreement restriction used in the
cost transition, without constraining either restored mask. -/
theorem extended_suffix_partner_restriction (l r : E → V) (Z : Finset V) (M N O A : Finset E)
    (n : S → ℕ) [DecidableEq S] (P : ∀ i, SuffixPath l r (n i))
    (s : Finset S) (m : ∀ i, Fin (n i+1) → Bool)
    (hOut : ∀ e∈O, l e∈Z → e∈M∪N) (hOld : A⊆M∪N)
    (hPath : ∀ i∈s, (P i).edges⊆M∪N) :
    ∀ e∈O∪omittedEdges l r Z A (s.biUnion (fun i => (P i).edges))∪pathSelections l r s n P m,
      l e∈Z → e∈M∪N := by
  intro e he hz
  rcases Finset.mem_union.mp he with he|he
  · rcases Finset.mem_union.mp he with he|he
    · exact hOut e he hz
    · exact hOld (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1
  · obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
    exact hPath i hi ((P i).chosen_subset_edges _ he)

end PmrLogGap.Boundary
