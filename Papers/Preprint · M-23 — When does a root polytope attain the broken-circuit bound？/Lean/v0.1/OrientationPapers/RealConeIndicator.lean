import OrientationPapers.RealOrientedMinors
import OrientationPapers.RealTopSpanning

namespace Papers.RealRadon

open Papers.BrokenCircuit Papers.FaceQuotientBoundary Papers.ExteriorBoundary
open scoped BigOperators

variable {d n : ℕ}

noncomputable def realConeTest (C : Fin n → Fin d → ℝ) (q : Fin d → ℝ) (L : List (Fin n)) : Int :=
  if L.Nodup ∧ L.length=d ∧ FaceIndependent C L.toFinset ∧ InCone C L.toFinset q then
    realOrientation (realListDet (coordinateRows C) L) else 0

theorem intBoundary_ext {E : Type} (L : List E) (f g : List E → Int)
    (h : ∀ U, U.Sublist L → U.length+1=L.length → f U=g U) :
    boundary L f=boundary L g := by
  induction L generalizing f g with
  | nil => rfl
  | cons a L ih =>
    rw [boundary,boundary,h L (L.sublist_cons_self a) (by simp)]
    apply congrArg (f L - ·)
    exact ih _ _ (fun T ht len => h (a::T) (ht.cons_cons a) (by simp only [List.length_cons]; omega))

private theorem realConeTest_alt (C : Fin n → Fin d → ℝ) (q : Fin d → ℝ)
    (p : List (Fin n)) (a b : Fin n) (s : List (Fin n)) :
    realConeTest C q (p++a::b::s)+realConeTest C q (p++b::a::s)=0 := by
  classical
  let L := p++a::b::s
  let M := p++b::a::s
  have perm : L.Perm M := (List.Perm.swap b a s).append_left p
  have eq : L.toFinset=M.toFinset := by ext i; simpa using perm.mem_iff
  have same : (L.Nodup ∧ L.length=d ∧ FaceIndependent C L.toFinset ∧ InCone C L.toFinset q) ↔
    (M.Nodup ∧ M.length=d ∧ FaceIndependent C M.toFinset ∧ InCone C M.toFinset q) := by
    rw [perm.nodup_iff,perm.length_eq,eq]
  change realConeTest C q L+realConeTest C q M=0
  by_cases hl : L.Nodup ∧ L.length=d ∧ FaceIndependent C L.toFinset ∧ InCone C L.toFinset q
  · have hm := same.mp hl
    have swap := realListDet_alternates (coordinateRows C) p a b s
    have h : realListDet (coordinateRows C) L= -realListDet (coordinateRows C) M := by
      dsimp [L,M]
      linarith
    simp [realConeTest,hl,hm,h,realOrientation_neg]
  · have hm : ¬(M.Nodup ∧ M.length=d ∧ FaceIndependent C M.toFinset ∧ InCone C M.toFinset q) :=
      fun h => hl (same.mpr h)
    simp [realConeTest,hl,hm]

private theorem realConeTest_repeat (C : Fin n → Fin d → ℝ) (q : Fin d → ℝ)
    (p : List (Fin n)) (a : Fin n) (s : List (Fin n)) :
    realConeTest C q (p++a::a::s)=0 := by
  have h : ¬(p++a::a::s).Nodup := by
    intro nd
    exact (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 List.mem_cons_self
  simp [realConeTest,h]

private theorem erased_word_set (p r : List (Fin n)) (j : Fin n) (nd : (p++j::r).Nodup) :
    (p++r).toFinset=(p++j::r).toFinset.erase j := by
  have hn := Papers.Graph.nodup_parts nd
  have noL : j∉p := fun h => hn.2.2 j h List.mem_cons_self
  have noR : j∉r := (List.nodup_cons.mp hn.2.1).1
  ext i
  by_cases e : i=j
  · subst i; simp [noL,noR]
  · simp [e,List.mem_append,List.mem_cons]

private def qualifiedDeletion (C : Fin n → Fin d → ℝ) (q : Fin d → ℝ) (S : Finset (Fin n)) (e : Fin n) : Prop :=
  FaceIndependent C (S.erase e) ∧ InCone C (S.erase e) q

private theorem signed_deletion_sum (C : Fin n → Fin d → ℝ) (q : Fin d → ℝ)
    (L : List (Fin n)) (nd : L.Nodup) (len : L.length=d+1) :
    boundary L (realConeTest C q)=
      ∑ j∈L.toFinset, if qualifiedDeletion C q L.toFinset j then realOrientation (realSignedMinors C L j) else 0 := by
  classical
  have identity (W : List (Fin n)) (g : List (Fin n) → Int) :
      Papers.OrientedMinors.contract (fun _ => 1) W g=boundary W g := by
    induction W generalizing g with
    | nil => rfl
    | cons a W ih => simp [Papers.OrientedMinors.contract,boundary,ih]
  rw [← identity,Papers.OrientedMinors.laplace_cofactor _ _ nd]
  simp only [Int.mul_one]
  have term (j : Fin n) (hj : j∈L) :
      Papers.OrientedMinors.cofactor L (realConeTest C q) j=
        if qualifiedDeletion C q L.toFinset j then realOrientation (realSignedMinors C L j) else 0 := by
    obtain ⟨p,r,eq⟩ := member_split L j hj
    have distinct := eq ▸ nd
    have shorter : (p++r).length=d := by simp [eq] at len; simp; omega
    have erased := erased_word_set p r j distinct
    have nd' : (p++r).Nodup := by
      obtain ⟨a,b,c⟩ := Papers.Graph.nodup_parts distinct
      exact Papers.Graph.append_nd p r a (List.nodup_cons.mp b).2
        (fun u hu hr => c u hu (List.mem_cons_of_mem _ hr))
    have dx : realSignedMinors C L j=(-1 : ℝ)^p.length*realListDet (coordinateRows C) (p++r) := by
      rw [realSignedMinors,eq,realCofactor_split _ _ _ distinct]
    rw [eq,Papers.OrientedMinors.cofactor_at p r j distinct,realConeTest,erased,dx]
    simp [qualifiedDeletion,realOrientation_pow_neg_one,nd',shorter]
  rw [List.map_congr_left term]
  let f (j : Fin n) := if qualifiedDeletion C q L.toFinset j then realOrientation (realSignedMinors C L j) else 0
  change (L.map f).sum=∑ j∈L.toFinset, f j
  have sum_eq (W : List (Fin n)) (h : W.Nodup) : (W.map f).sum=∑ j∈W.toFinset,f j := by
    induction W with
    | nil => simp
    | cons a W ih =>
      obtain ⟨outside,tail⟩ := List.nodup_cons.mp h
      have no : a∉W.toFinset := by simpa using outside
      rw [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert no,ih tail]
  exact sum_eq L nd

theorem realConeTest_boundary_zero (C : Fin n → Fin d → ℝ) (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (norm : ∀ j, ℓ (C j)=1) (q : Fin d → ℝ)
    (generic : ∀ F : Finset (Fin n), F.card<d → ¬InCone C F q) (L : List (Fin n)) :
    boundary L (realConeTest C q)=0 := by
  classical
  by_cases len : L.length=d+1
  · by_cases nd : L.Nodup
    · rw [signed_deletion_sum C q L nd len]
      let S := L.toFinset
      let r := realSignedMinors C L
      let value (i : Fin n) : Int := if qualifiedDeletion C q S i then realOrientation (r i) else 0
      change ∑ i∈S,value i=0
      by_cases vanish : ∀ i∈S, value i=0
      · exact Finset.sum_eq_zero vanish
      · obtain ⟨i,iS,iNz⟩ : ∃ i∈S, value i≠0 := by
          by_contra! no
          exact vanish no
        have hi : qualifiedDeletion C q S i := by
          by_contra no
          exact iNz (by simp [value,no])
        have ri : r i≠0 := by
          intro zero
          exact iNz (by simp [value,hi,zero,realOrientation])
        obtain ⟨rs,zero⟩ := realSignedMinors_kernel C L nd
        have g : ∀ F : Finset (Fin n), F.card+1<S.card → ¬InCone C F q := by
          intro F h
          have card : S.card=d+1 := (List.toFinset_card_of_nodup nd).trans len
          exact generic F (by omega)
        obtain ⟨j,jS,ji,ind,sign,cuts⟩ := real_circuit_two_endpoints C ℓ norm S i iS hi.1 q hi.2
          g r rs zero (fun h => ri (congrFun h i))
        have hj : qualifiedDeletion C q S j := ⟨ind,(cuts j jS).mpr (.inr rfl)⟩
        have others (a : Fin n) (aS : a∈(S.erase i).erase j) : value a=0 := by
          have ai := Finset.mem_erase.mp aS
          have aJ := Finset.mem_erase.mp ai.2
          have no : ¬qualifiedDeletion C q S a := fun h =>
            ((cuts a aJ.2).mp h.2).elim aJ.1 ai.1
          simp [value,no]
        have memJ : j∈S.erase i := Finset.mem_erase.mpr ⟨ji,jS⟩
        have sum := Finset.sum_erase_add S value iS
        have sum' := Finset.sum_erase_add (S.erase i) value memJ
        have z := Finset.sum_eq_zero others
        rw [z,zero_add] at sum'
        rw [← sum,sum']
        simpa [value,hi,hj,add_comm] using realOrientation_opposite sign
    · have base : Descends (fun _ : List (Fin n) => False) (realConeTest C q) :=
        ⟨realConeTest_alt C q,realConeTest_repeat C q,fun _ _ _ h => h.elim⟩
      have δ := descends_boundary _ _ base
      exact alternating_zero_duplicate _ δ.swap δ.repeated L nd
  · have no (W : List (Fin n)) (_ : W.Sublist L) (h : W.length+1=L.length) : realConeTest C q W=0 := by
      have e : W.length≠d := by omega
      simp [realConeTest,e]
    rw [intBoundary_ext L _ (fun _ => 0) no,boundary_zero]

private theorem circuit_superset_test_zero (C : Fin n → Fin d → ℝ) (q : Fin d → ℝ)
    (B L : List (Fin n)) (circ : circuitWord (realSpanRules C) B) (sub : ∀ j∈B, j∈L) :
    realConeTest C q L=0 := by
  classical
  have notInd : ¬FaceIndependent C B.toFinset := by
    apply ((realSpanRules_circuit C B.toFinset).mp ?_).1
    have eq : supportOf B=setMask B.toFinset := by
      apply selectedSet_injective
      ext j
      simp [supportOf_selected]
    exact eq ▸ circ
  have fail : ¬FaceIndependent C L.toFinset := by
    intro ind
    exact notInd (fun w ws z => ind w
      (ws.trans (fun j hj => List.mem_toFinset.mpr (sub j (List.mem_toFinset.mp hj)))) z)
  simp [realConeTest,fail]

/-- The actual real cone-indicator evaluation descends through
every circuit boundary, including arbitrary surrounding words. -/
theorem realConeTest_descends (C : Fin n → Fin d → ℝ) (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (norm : ∀ j, ℓ (C j)=1) (q : Fin d → ℝ)
    (generic : ∀ F : Finset (Fin n), F.card<d → ¬InCone C F q) :
    Descends (circuitWord (realSpanRules C)) (realConeTest C q) := by
  refine ⟨realConeTest_alt C q,realConeTest_repeat C q,?_⟩
  intro p B s circ
  let f := realConeTest C q
  have killBefore :
      boundary p (fun t => f (t++B++s))=0 := by
    rw [intBoundary_ext p _ (fun _ => 0) ?_,boundary_zero]
    intro t sub len
    exact circuit_superset_test_zero C q B _ circ (fun j hj =>
      List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hj))))
  have killAfter :
      boundary s (fun t => f (p++B++t))=0 := by
    rw [intBoundary_ext s _ (fun _ => 0) ?_,boundary_zero]
    intro t sub len
    exact circuit_superset_test_zero C q B _ circ (fun j hj =>
      List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hj))))
  have whole := realConeTest_boundary_zero C ℓ norm q generic (p++B++s)
  rw [boundary_append (p++B) s,boundary_append p B] at whole
  change boundary p (fun t => f (t++B++s))+
    (-1 : Int)^p.length*boundary B (fun t => f (p++t++s))+
    (-1 : Int)^(p++B).length*boundary s (fun t => f (p++B++t))=0 at whole
  rw [killBefore,killAfter,mul_zero,zero_add,add_zero] at whole
  exact (Int.mul_eq_zero.mp whole).resolve_left (pow_ne_zero _ (by decide))

end Papers.RealRadon
