import OrientationPapers.NBCShelling

namespace Papers.BrokenCircuit

variable {n : Nat} (cl : SpanRules n)

def selectedSet (s : Mask n) : Finset (Fin n) :=
  Finset.univ.filter (Selected s)

@[simp] theorem mem_selectedSet (s : Mask n) (i : Fin n) :
    i∈selectedSet s ↔ Selected s i := by simp [selectedSet]

def setMask (S : Finset (Fin n)) : Mask n := fun i => decide (i∈S)

@[simp] theorem selected_setMask (S : Finset (Fin n)) (i : Fin n) :
    Selected (setMask S) i ↔ i∈S := by simp [setMask,Selected]

theorem selectedSet_setMask (S : Finset (Fin n)) : selectedSet (setMask S)=S := by
  ext i
  simp

theorem included_iff_selectedSet (S T : Mask n) :
    Included S T ↔ selectedSet S⊆selectedSet T := by
  constructor <;> intro h i hi
  · exact (mem_selectedSet _ _).mpr (h i ((mem_selectedSet _ _).mp hi))
  · exact (mem_selectedSet _ _).mp (h ((mem_selectedSet _ _).mpr hi))

theorem selectedSet_adjoin (S : Mask n) (i : Fin n) :
    selectedSet (adjoin S i)=insert i (selectedSet S) := by
  ext j
  simp [or_comm]

theorem selectedSet_omit (S : Mask n) (i : Fin n) :
    selectedSet («omit» S i)=(selectedSet S).erase i := by
  ext j
  simp [and_comm]

theorem selectedSet_injective : Function.Injective (selectedSet (n := n)) := by
  intro S T eq
  funext i
  have h : Selected S i ↔ Selected T i := by
    rw [← mem_selectedSet,eq,mem_selectedSet]
  cases hs : S i <;> cases ht : T i <;> simp_all [Selected]

/-- Greedy extension with no rank or preexisting basis assumption. -/
theorem mask_basis_extension (self : ∀ s j, Selected s j → cl.spans s j)
    (S : Mask n) (ind : Independent cl S) :
    ∃ B, FullBasis cl B ∧ Included S B := by
  classical
  have grow (L : List (Fin n)) (S : Mask n) (ind : Independent cl S) :
      ∃ B, Independent cl B ∧ Included S B ∧ ∀ j∈L, cl.spans B j := by
    induction L generalizing S with
    | nil => exact ⟨S,ind,fun _ h => h,by simp⟩
    | cons a L ih =>
      by_cases already : cl.spans S a
      · obtain ⟨B,bi,sub,hs⟩ := ih S ind
        refine ⟨B,bi,sub,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact cl.mono sub already
        · exact hs j hj
      · obtain ⟨B,bi,sub,hs⟩ := ih (adjoin S a) (independent_add_outside cl S a ind already self)
        refine ⟨B,bi,fun j hj => sub j (selected_adjoin.mpr (.inl hj)),?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact self B j (sub j (selected_adjoin.mpr (.inr rfl)))
        · exact hs j hj
  obtain ⟨B,bi,sub,h⟩ := grow (List.finRange n) S ind
  exact ⟨B,⟨bi,fun j => h j (Papers.Graph.fin_mem n j)⟩,sub⟩

theorem mask_nbc_basis_extension (self : ∀ s j, Selected s j → cl.spans s j)
    (S : Mask n) (nbc : ¬ContainsBrokenCircuit cl S) :
    ∃ B, FullBasis cl B ∧ ¬ContainsBrokenCircuit cl B ∧ Included S B := by
  classical
  obtain ⟨B,bb,sub⟩ := mask_basis_extension cl self S (nbc_independent cl nbc)
  let good (V : Mask n) := FullBasis cl V ∧ Included S V
  obtain ⟨J,_,⟨bJ,jS⟩,least⟩ := least_available (masks n).items good
    ⟨B,(masks n).full _,bb,sub⟩
  refine ⟨J,bJ,least_containing_basis_nbc cl S J nbc bJ jS ?_ self,jS⟩
  intro V vv hv
  exact least V ((masks n).full _) ⟨vv,hv⟩

/-- Insert every member of an independent set into a full basis by
cardinality-preserving exchanges. Missing members strictly decrease. -/
theorem mask_independent_card_le_basis (self : ∀ s j, Selected s j → cl.spans s j)
    (X B : Mask n) (ind : Independent cl X) (base : FullBasis cl B) :
    (selectedSet X).card≤(selectedSet B).card := by
  classical
  let missing (V : Mask n) := ((selectedSet X)\(selectedSet V)).card
  have carry (k : ℕ) : ∀ V : Mask n, FullBasis cl V → missing V=k →
      (selectedSet X).card≤(selectedSet V).card := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro V vb measure
      by_cases subset : Included X V
      · exact Finset.card_le_card ((included_iff_selectedSet X V).mp subset)
      · obtain ⟨a,aX,aOut⟩ : ∃ a, Selected X a ∧ ¬Selected V a := by
          by_contra! no
          exact subset no
        have dep : ¬Independent cl (adjoin V a) := fun h =>
          h a (selected_adjoin.mpr (.inr rfl))
            (by simpa only [omit_adjoin V a aOut] using vb.2 a)
        obtain ⟨c,circ,sub⟩ := exists_circuit_of_dependent cl dep
        obtain ⟨e,eC,eOut⟩ : ∃ e, Selected c e ∧ ¬Selected X e := by
          by_contra! all
          exact circ.1 (independent_subset cl all ind)
        have ea : e≠a := fun h => eOut (h.symm ▸ aX)
        have eV := (selected_adjoin.mp (sub e eC)).resolve_right ea
        let J := adjoin («omit» V e) a
        have jBase := full_basis_circuit_exchange cl V c vb a e aOut eV circ eC sub self
        have jSet : selectedSet J=insert a ((selectedSet V).erase e) := by
          rw [J,selectedSet_adjoin,selectedSet_omit]
        have eq : (selectedSet J).card=(selectedSet V).card := by
          rw [jSet,Finset.card_insert_of_notMem,Finset.card_erase_of_mem ((mem_selectedSet _ _).mpr eV)]
          · have nz : 0<(selectedSet V).card :=
              Finset.card_pos.mpr ⟨e,(mem_selectedSet _ _).mpr eV⟩
            omega
          · exact fun h => aOut ((mem_selectedSet _ _).mp (Finset.mem_erase.mp h).2)
        have strict : (selectedSet X)\(selectedSet J) ⊂ (selectedSet X)\(selectedSet V) := by
          apply Finset.ssubset_iff_subset_ne.mpr
          constructor
          · intro i hi
            obtain ⟨iX,iJ⟩ := Finset.mem_sdiff.mp hi
            apply Finset.mem_sdiff.mpr
            refine ⟨iX,fun iV => iJ ?_⟩
            have ne : i≠e := fun he => eOut ((mem_selectedSet _ _).mp (he ▸ iX))
            rw [jSet]
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,iV⟩)
          · intro h
            have old : a∈(selectedSet X)\(selectedSet V) :=
              Finset.mem_sdiff.mpr ⟨(mem_selectedSet _ _).mpr aX,fun h => aOut ((mem_selectedSet _ _).mp h)⟩
            have new := Finset.mem_sdiff.mp (h.symm ▸ old)
            exact new.2 (by rw [jSet]; simp)
        have measureJ := Finset.card_lt_card strict
        change missing J<missing V at measureJ
        rw [measure] at measureJ
        rw [← eq]
        exact ih _ measureJ J jBase rfl
  exact carry (missing B) B base rfl

theorem mask_basis_card_eq (self : ∀ s j, Selected s j → cl.spans s j)
    {A B : Mask n} (a : FullBasis cl A) (b : FullBasis cl B) :
    (selectedSet A).card=(selectedSet B).card :=
  le_antisymm (mask_independent_card_le_basis cl self A B a.1 b)
    (mask_independent_card_le_basis cl self B A b.1 a)

end Papers.BrokenCircuit
