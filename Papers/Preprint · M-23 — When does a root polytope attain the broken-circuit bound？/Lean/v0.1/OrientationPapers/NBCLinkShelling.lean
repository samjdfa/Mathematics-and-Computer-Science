import OrientationPapers.NBCBasisSize
import OrientationPapers.ShellingCohomology

namespace Papers.BrokenCircuit

open Papers.ShellingCohomology

variable {n : Nat} (cl : SpanRules n)

def NBCLink (S F : Finset (Fin n)) : Prop :=
  Disjoint F S ∧ ¬ContainsBrokenCircuit cl (setMask (F∪S))

def NBCFacetOver (S : Finset (Fin n)) (B : Mask n) : Prop :=
  FullBasis cl B ∧ ¬ContainsBrokenCircuit cl B ∧ S⊆selectedSet B

def linkFacets (U : Finset (Mask n)) (S F : Finset (Fin n)) : Prop :=
  ∃ B∈U, F⊆(selectedSet B)\S

private theorem finite_last (U : Finset (Mask n)) (nonempty : U.Nonempty) :
    ∃ B∈U, ∀ A∈U, A≠B → BasisBefore A B := by
  classical
  have last (L : List (Mask n)) (ne : L≠[]) :
      ∃ B∈L, ∀ A∈L, A≠B → BasisBefore A B := by
    induction L with
    | nil => exact (ne rfl).elim
    | cons a L ih =>
      by_cases empty : L=[]
      · refine ⟨a,List.mem_cons_self,?_⟩
        intro A ha no
        have e : A=a := by simpa [empty] using ha
        exact (no e).elim
      · obtain ⟨B,hB,maximal⟩ := ih empty
        by_cases eq : a=B
        · refine ⟨B,List.mem_cons_of_mem _ hB,?_⟩
          intro A ha no
          exact maximal A ((List.mem_cons.mp ha).resolve_left (fun h => no (h.trans eq))) no
        · rcases before_total eq with h | h
          · refine ⟨B,List.mem_cons_of_mem _ hB,?_⟩
            intro A ha no
            rcases List.mem_cons.mp ha with rfl | ht
            · exact h
            · exact maximal A ht no
          · refine ⟨a,List.mem_cons_self,?_⟩
            intro A ha no
            have atTail := (List.mem_cons.mp ha).resolve_left no
            by_cases eqB : A=B
            · simpa [eqB] using h
            · exact before_trans (maximal A atTail eqB) h
  have ne : U.toList≠[] := by
    obtain ⟨B,h⟩ := nonempty
    have mem : B∈U.toList := by simpa using h
    intro eq
    simp [eq] at mem
  obtain ⟨B,hB,last⟩ := last U.toList ne
  exact ⟨B,by simpa using hB,fun A ha => last A (by simpa using ha)⟩

private theorem nbcLink_is_facet_union (self : ∀ s j, Selected s j → cl.spans s j)
    (S F : Finset (Fin n)) :
    NBCLink cl S F ↔ ∃ B, NBCFacetOver cl S B ∧ F⊆(selectedSet B)\S := by
  constructor
  · rintro ⟨disjoint,nbc⟩
    obtain ⟨B,basis,bNBC,sub⟩ := mask_nbc_basis_extension cl self (setMask (F∪S)) nbc
    have union := (included_iff_selectedSet (setMask (F∪S)) B).mp sub
    rw [selectedSet_setMask] at union
    refine ⟨B,⟨basis,bNBC,fun j hj => union (Finset.mem_union_right _ hj)⟩,?_⟩
    intro j hj
    exact Finset.mem_sdiff.mpr ⟨union (Finset.mem_union_left _ hj),
      fun hs => (Finset.disjoint_left.mp disjoint) hj hs⟩
  · rintro ⟨B,⟨basis,bNBC,over⟩,sub⟩
    refine ⟨Finset.disjoint_left.mpr (fun j hf hs => (Finset.mem_sdiff.mp (sub hf)).2 hs),?_⟩
    apply noBroken_subset cl _ bNBC
    intro j hj
    rcases Finset.mem_union.mp ((selected_setMask _ _).mp hj) with hf | hs
    · exact (mem_selectedSet _ _).mp (Finset.mem_sdiff.mp (sub hf)).1
    · exact (mem_selectedSet _ _).mp (over hs)

private theorem link_attachment (self : ∀ s j, Selected s j → cl.spans s j)
    (S : Finset (Fin n)) (B : Mask n) (bB : NBCFacetOver cl S B)
    (U : Finset (Mask n)) (facets : ∀ A∈U, NBCFacetOver cl S A)
    (before : ∀ A∈U, BasisBefore A B)
    (closed : ∀ V, NBCFacetOver cl S V → BasisBefore V B → V∈U) :
    ∃ R⊆(selectedSet B)\S, ∀ F⊆(selectedSet B)\S, ¬linkFacets U S F ↔ R⊆F := by
  classical
  let D := (selectedSet B)\S
  let ridge (e : Fin n) := ∃ V∈U, ∀ j, Selected B j → j≠e → Selected V j
  let R := D.filter ridge
  refine ⟨R,Finset.filter_subset _ _,?_⟩
  intro F sub
  constructor
  · intro no e he
    have spec := Finset.mem_filter.mp he
    obtain ⟨V,hm,v⟩ := spec.2
    by_contra absent
    apply no
    refine ⟨V,hm,?_⟩
    intro j hj
    obtain ⟨jB,noS⟩ := Finset.mem_sdiff.mp (sub hj)
    exact Finset.mem_sdiff.mpr
      ⟨(mem_selectedSet _ _).mpr (v j ((mem_selectedSet _ _).mp jB) (fun h => absent (h ▸ hj))),noS⟩
  · rintro all ⟨A,aU,shared⟩
    have aB := facets A aU
    obtain ⟨V,e,vb,vNBC,earlier,eB,cut,includes⟩ :=
      nbc_shelling_ridge cl A B aB.1 bB.1 bB.2.1 (before A aU) self
    have over : S⊆selectedSet V := fun j hj =>
      (mem_selectedSet _ _).mpr (includes j ((mem_selectedSet _ _).mp (aB.2.2 hj))
        ((mem_selectedSet _ _).mp (bB.2.2 hj)))
    have vU := closed V ⟨vb,vNBC,over⟩ earlier
    have eNotV : ¬Selected V e := fun ev => (cut e eB).mp ev rfl
    have eD : e∈D := Finset.mem_sdiff.mpr
      ⟨(mem_selectedSet _ _).mpr eB,fun hs => eNotV ((mem_selectedSet _ _).mp (over hs))⟩
    have eR : e∈R := Finset.mem_filter.mpr ⟨eD,V,vU,fun j bj ne => (cut j bj).mpr ne⟩
    have eF := all eR
    have eA : Selected A e := (mem_selectedSet _ _).mp (Finset.mem_sdiff.mp (shared eF)).1
    exact eNotV (includes e eA eB)

/-- Removing the last facet leaves an initial segment of the
facets over the link face. The NBC ridge property then supplies
the exact attaching cochain complex. -/
theorem nbcLink_initial_exact {K : Type} [Field K] [CharZero K]
    (self : ∀ s j, Selected s j → cl.spans s j)
    (S : Finset (Fin n)) (base : Mask n) (full : FullBasis cl base) (U : Finset (Mask n))
    (facets : ∀ A∈U, NBCFacetOver cl S A)
    (initial : ∀ B∈U, ∀ A, NBCFacetOver cl S A → BasisBefore A B → A∈U) :
    ExactBelow (K := K) (linkFacets U S) ((selectedSet base).card-S.card) := by
  classical
  let d := (selectedSet base).card-S.card
  have h (k : ℕ) : ∀ U : Finset (Mask n), U.card=k →
      (∀ A∈U, NBCFacetOver cl S A) →
      (∀ B∈U, ∀ A, NBCFacetOver cl S A → BasisBefore A B → A∈U) →
      ExactBelow (K := K) (linkFacets U S) d := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro U sz facets down
      by_cases empty : U=∅
      · subst U
        intro j hj f hf closed
        refine ⟨fun _ => 0,by intro; simp,fun _ _ => rfl,?_⟩
        rintro w wn wl ⟨B,hB,_⟩
        exact (Finset.not_mem_empty B hB).elim
      · obtain ⟨B,bU,last⟩ := finite_last U (Finset.nonempty_iff_ne_empty.mpr empty)
        let V := U.erase B
        let D := (selectedSet B)\S
        have bB := facets B bU
        have earlier (A : Mask n) (h : A∈V) : BasisBefore A B :=
          last A (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1
        have vFacets (A : Mask n) (h : A∈V) : NBCFacetOver cl S A := facets A (Finset.mem_of_mem_erase h)
        have initialV (J : Mask n) (hj : J∈V) (A : Mask n) (ha : NBCFacetOver cl S A)
            (lt : BasisBefore A J) : A∈V := by
          refine Finset.mem_erase.mpr ⟨?_ ,down J (Finset.mem_of_mem_erase hj) A ha lt⟩
          intro eq
          exact before_irrefl J (before_trans (eq ▸ lt) (earlier J hj))
        have small : V.card<k := by
          rw [← sz,show V=U.erase B from rfl,Finset.card_erase_of_mem bU]
          have nz := Finset.card_pos.mpr ⟨B,bU⟩
          omega
        have old := ih V.card small V rfl vFacets initialV
        obtain ⟨R,rD,criterion⟩ := link_attachment cl self S B bB V vFacets earlier
          (fun A ha lt => Finset.mem_erase.mpr ⟨fun eq => before_irrefl B (eq ▸ lt),down B bU A ha lt⟩)
        have cardD : D.card=d := by
          simpa [D,d,mask_basis_card_eq cl self bB.1 full] using Finset.card_sdiff_of_subset bB.2.2
        have faceEq : linkFacets U S = fun F => linkFacets V S F ∨ F⊆D := by
          funext F
          apply propext
          constructor
          · rintro ⟨A,ha,sub⟩
            by_cases eq : A=B
            · exact .inr (eq ▸ sub)
            · exact .inl ⟨A,Finset.mem_erase.mpr ⟨eq,ha⟩,sub⟩
          · rintro (⟨A,ha,sub⟩ | h)
            · exact ⟨A,Finset.mem_of_mem_erase ha,sub⟩
            · exact ⟨B,bU,h⟩
        rw [faceEq]
        exact attach_exact D R d cardD rD
          (fun sub ⟨A,ha,inc⟩ => ⟨A,ha,sub.trans inc⟩) criterion old
  exact h U.card U rfl facets initial

/-- Every NBC link has exact augmented cochains below its rank.
The coefficient field may in particular be the real numbers. -/
theorem nbc_link_exact {K : Type} [Field K] [CharZero K]
    (self : ∀ s j, Selected s j → cl.spans s j)
    (S : Finset (Fin n)) (base : Mask n) (full : FullBasis cl base) :
    ExactBelow (K := K) (NBCLink cl S) ((selectedSet base).card-S.card) := by
  classical
  let U : Finset (Mask n) := Finset.univ.filter (NBCFacetOver cl S)
  have equiv : NBCLink cl S=linkFacets U S := by
    funext F
    apply propext
    rw [nbcLink_is_facet_union cl self S F]
    simp [linkFacets,U]
  rw [equiv]
  exact nbcLink_initial_exact cl self S base full U
    (fun A h => (Finset.mem_filter.mp h).2)
    (fun B h A ha _ => Finset.mem_filter.mpr ⟨Finset.mem_univ A,ha⟩)

end Papers.BrokenCircuit
