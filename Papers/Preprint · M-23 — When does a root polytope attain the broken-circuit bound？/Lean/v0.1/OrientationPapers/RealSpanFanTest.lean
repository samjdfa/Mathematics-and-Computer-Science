import OrientationPapers.RealTopEquality

namespace Papers.RealRadon

open Papers.BrokenCircuit Papers.ExteriorBoundary Papers.FaceQuotientBoundary
open scoped BigOperators

variable {n d j : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]

def ColumnsIn (C : Fin n → V) (W : Submodule ℝ V) (L : List (Fin n)) : Prop :=
  ∀ e∈L, C e∈W

theorem combination_inSubmodule {C : Fin n → V} {W : Submodule ℝ V} (w : Fin n → ℝ)
    (inside : ∀ e, w e≠0 → C e∈W) : combination C w∈W := by
  change (∑ e, w e • C e)∈W
  apply W.sum_mem
  intro e _
  by_cases h : w e=0
  · simp [h]
  · exact W.smul_mem _ (inside e h)

private theorem circuit_missing_column {C : Fin n → V} {W : Submodule ℝ V} {S : Finset (Fin n)}
    (circ : RealCircuit C S) (e : Fin n) (he : e∈S)
    (others : ∀ i∈S, i≠e → C i∈W) : C e∈W := by
  classical
  obtain ⟨v,supp,zero,nonzero⟩ : ∃ v, weightSupport v⊆S ∧ combination C v=0 ∧ v≠0 := by
    by_contra! none
    exact circ.1 (fun v h e => none v h e)
  have ve : v e≠0 := by
    intro z
    have ss : S.erase e⊂S := Finset.erase_ssubset he
    have vS : weightSupport v⊆S.erase e := fun i hi =>
      Finset.mem_erase.mpr ⟨fun eq => (mem_weightSupport v i).mp hi (eq.symm ▸ z),supp hi⟩
    exact nonzero (circ.2 _ ss v vS zero)
  have rest : combination C (removeWeight e v)∈W := by
    apply combination_inSubmodule
    intro i hi
    have ne : i≠e := by
      intro rfl
      exact hi (by simp [removeWeight_apply])
    have vn : v i≠0 := by simpa [removeWeight_apply,ne] using hi
    exact others i (supp ((mem_weightSupport v i).mpr vn)) ne
  have eq := removed_combination (C := C) e v
  rw [zero] at eq
  have result : v e • C e= -combination C (removeWeight e v) :=
    eq_neg_of_add_eq_zero_left eq.symm
  have h := W.smul_mem ((v e)⁻¹) (W.neg_mem rest)
  rwa [← result,smul_smul,inv_mul_cancel₀ ve,one_smul] at h

private theorem one_deletion {E : Type} {U B : List E} (sub : U.Sublist B) (len : U.length+1=B.length) :
    ∃ p e s, B=p++e::s ∧ U=p++s := by
  induction sub with
  | slnil => simp at len
  | @cons l r a sub ih =>
    have e : l.length=r.length := by simpa using len
    obtain rfl := List.Sublist.eq_of_length sub e
    exact ⟨[],a,l,rfl,rfl⟩
  | @cons_cons l r a sub ih =>
    obtain ⟨p,e,s,hit,leave⟩ := ih (by simp at len ⊢; omega)
    exact ⟨a::p,e,s,by simp [hit],by simp [leave]⟩

noncomputable def spanChartColumn (C : Fin n → V) (W : Submodule ℝ V)
    (chart : W ≃ₗ[ℝ] (Fin j → ℝ)) (fallback : W) (e : Fin n) : Fin j → ℝ :=
  if h : C e∈W then chart ⟨C e,h⟩ else chart fallback

theorem spanChart_combination (C : Fin n → V) (W : Submodule ℝ V)
    (chart : W ≃ₗ[ℝ] (Fin j → ℝ)) (fallback : W) (w : Fin n → ℝ)
    (allowed : ∀ e, w e≠0 → C e∈W) :
    (chart.symm (combination (spanChartColumn C W chart fallback) w) : V)=combination C w := by
  classical
  let back := W.subtype.comp chart.symm.toLinearMap
  change back (∑ e, w e • spanChartColumn C W chart fallback e)=∑ e, w e • C e
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : w e=0
  · simp [h]
  · have inside := allowed e h
    simp [back,spanChartColumn,inside]

theorem spanChart_independent (C : Fin n → V) (W : Submodule ℝ V)
    (chart : W ≃ₗ[ℝ] (Fin j → ℝ)) (fallback : W) (S : Finset (Fin n))
    (inside : ∀ e∈S, C e∈W) :
    FaceIndependent (spanChartColumn C W chart fallback) S ↔ FaceIndependent C S := by
  have eval (w : Fin n → ℝ) (sup : weightSupport w⊆S) :=
    spanChart_combination C W chart fallback w (fun i h => inside i (sup ((mem_weightSupport _ _).mpr h)))
  constructor
  · intro ind w ws eq
    apply ind w ws
    apply chart.symm.injective
    apply Subtype.ext
    rw [eval w ws,eq,map_zero,Submodule.coe_zero]
  · intro ind w ws eq
    apply ind w ws
    rw [← eval w ws,eq,map_zero,Submodule.coe_zero]

theorem spanChart_cone (C : Fin n → V) (W : Submodule ℝ V)
    (chart : W ≃ₗ[ℝ] (Fin j → ℝ)) (fallback : W) (S : Finset (Fin n))
    (inside : ∀ e∈S, C e∈W) (q : Fin j → ℝ) :
    InCone (spanChartColumn C W chart fallback) S q ↔ InCone C S (chart.symm q : V) := by
  have eval (w : Fin n → ℝ) (sup : weightSupport w⊆S) :=
    spanChart_combination C W chart fallback w (fun i h => inside i (sup ((mem_weightSupport _ _).mpr h)))
  constructor
  · rintro ⟨w,hw,eq⟩
    exact ⟨w,hw,by rw [← eval w hw.1,eq]⟩
  · rintro ⟨w,hw,eq⟩
    refine ⟨w,hw,chart.symm.injective (Subtype.ext ?_)⟩
    rwa [eval w hw.1]

noncomputable def spanConeTest (C : Fin n → V) (W : Submodule ℝ V)
    (chart : W ≃ₗ[ℝ] (Fin j → ℝ)) (fallback : W) (q : Fin j → ℝ) (L : List (Fin n)) : ℤ :=
  if ColumnsIn C W L then realConeTest (spanChartColumn C W chart fallback) q L else 0

private theorem wordCircuit_iff_real (C : Fin n → V) (L : List (Fin n)) :
    circuitWord (realSpanRules C) L ↔ RealCircuit C L.toFinset := by
  rw [← realSpanRules_circuit]
  have eq : supportOf L=setMask L.toFinset := by
    apply selectedSet_injective
    ext e
    simp [supportOf_selected]
  rw [circuitWord,eq]

/-- The oriented cone indicator in one span annihilates circuit
relations in the entire real configuration. If a deletion leaves
only columns of the span, the missing circuit column also lies in it. -/
theorem spanConeTest_descends (C : Fin n → V) (W : Submodule ℝ V)
    (chart : W ≃ₗ[ℝ] (Fin j → ℝ)) (fallback : W) (ℓ : V →ₗ[ℝ] ℝ)
    (norm : ∀ e, ℓ (C e)=1) (fnorm : ℓ fallback.val=1) (q : Fin j → ℝ)
    (generic : ∀ F : Finset (Fin n), F.card<j → ¬InCone (spanChartColumn C W chart fallback) F q) :
    Descends (circuitWord (realSpanRules C)) (spanConeTest C W chart fallback q) := by
  classical
  let D := spanChartColumn C W chart fallback
  let L := (ℓ.comp W.subtype).comp chart.symm.toLinearMap
  have norms (e : Fin n) : L (D e)=1 := by
    by_cases h : C e∈W
    · simpa [L,D,spanChartColumn,h] using norm e
    · simpa [L,D,spanChartColumn,h] using fnorm
  have hD := realConeTest_descends D L norms q generic
  let f := spanConeTest C W chart fallback q
  have alt : ∀ p a b s, f (p++a::b::s)+f (p++b::a::s)=0 := by
    intro p a b s
    have eq : ColumnsIn C W (p++a::b::s) ↔ ColumnsIn C W (p++b::a::s) := by
      simp [ColumnsIn,or_comm,or_left_comm]
    by_cases yes : ColumnsIn C W (p++a::b::s)
    · simpa [f,spanConeTest,yes,eq.mp yes] using hD.swap p a b s
    · simp [f,spanConeTest,yes,mt eq.mpr yes]
  have repeat : ∀ p a s, f (p++a::a::s)=0 := by
    intro p a s
    by_cases h : ColumnsIn C W (p++a::a::s)
    · simpa [f,spanConeTest,h] using hD.repeated p a s
    · simp [f,spanConeTest,h]
  refine ⟨alt,repeat,?_⟩
  intro p B s cb
  have circ := (wordCircuit_iff_real C B).mp cb
  by_cases all : ColumnsIn C W (p++B++s)
  · have related (S : Finset (Fin n)) (sub : S⊆B.toFinset) :
        FaceIndependent D S↔FaceIndependent C S :=
      spanChart_independent C W chart fallback S (fun e he => all e
        (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_toFinset.mp (sub he)))))))
    have dc : circuitWord (realSpanRules D) B := (wordCircuit_iff_real D B).mpr
      ⟨fun independent => circ.1 ((related _ le_rfl).mp independent),
        fun S sub => (related S sub.le).mpr (circ.2 S sub)⟩
    rw [intBoundary_ext B _ (fun t => realConeTest D q (p++t++s)) ?_]
    · exact hD.circuit p B s dc
    · intro t sub _
      have g : ColumnsIn C W (p++t++s) := by
        intro e he
        simp only [List.mem_append] at he ⊢
        rcases he with (hp | ht) | hs
        · exact all e (by simp [hp])
        · exact all e (by simp [sub.subset ht])
        · exact all e (by simp [hs])
      simp [f,spanConeTest,g,D]
  · rw [intBoundary_ext B _ (fun _ => 0) ?_,boundary_zero]
    intro t sub len
    have no : ¬ColumnsIn C W (p++t++s) := by
      intro yes
      apply all
      obtain ⟨P,e,S,split,effect⟩ := one_deletion sub len
      have rest : ∀ i∈B.toFinset, i≠e → C i∈W := by
        intro i hi ne
        rw [List.mem_toFinset,split] at hi
        have part : i∈t := by
          rw [effect]
          simpa [List.mem_append,List.mem_cons,ne] using hi
        exact yes i (by simp [part])
      have inB : e∈B.toFinset := by rw [split]; simp
      have ce := circuit_missing_column circ e inB rest
      intro i hi
      simp only [List.mem_append] at hi
      rcases hi with (hp | hb) | hs
      · exact yes i (by simp [hp])
      · by_cases same : i=e
        · exact same.symm ▸ ce
        · exact rest i (List.mem_toFinset.mpr hb) same
      · exact yes i (by simp [hs])
    simp [f,spanConeTest,no]

private theorem zeroWord_descends (C : Fin n → V) (ℓ : V →ₗ[ℝ] ℝ) (norm : ∀ e, ℓ (C e)=1) :
    Descends (circuitWord (realSpanRules C)) (fun F => if F=[] then 1 else 0) := by
  refine ⟨by simp,by simp,?_⟩
  intro p B q hb
  have bc := (wordCircuit_iff_real C B).mp hb
  have n2 : 2≤B.length := by
    cases B with
    | nil =>
      exfalso
      apply bc.1
      intro v support _
      funext e
      by_contra nz
      simpa using support ((mem_weightSupport v e).mpr nz)
    | cons a s =>
      cases s with
      | nil =>
        exfalso
        apply bc.1
        intro v sp zero
        have e := section_evaluation C ℓ norm v
        rw [zero,map_zero,Finset.sum_eq_single a] at e
        · funext i
          by_cases h : i=a
          · simpa [h] using e.symm
          · by_contra nz
            simpa [h] using sp ((mem_weightSupport v i).mpr nz)
        · intro i _ ne
          by_contra nz
          simpa [ne] using sp ((mem_weightSupport v i).mpr nz)
        · simp
      | cons y tail => simp
  rw [intBoundary_ext B _ (fun _ => 0) ?_,boundary_zero]
  intro t _ len
  have ne : p++t++q≠[] := by
    intro eq
    have lengths := congrArg List.length eq
    simp only [List.length_append,List.length_nil] at lengths
    omega
  simp [ne]

/-- Every real fan face has a private quotient functional in its
own degree. Only cones in the face's own span contribute, and the
positive coordinates of its generic point force equality of faces. -/
theorem real_fan_private_all_degrees (C : Fin n → V) [FiniteDimensional ℝ V]
    (ℓ : V →ₗ[ℝ] ℝ) (norm : ∀ e, ℓ (C e)=1) (T : RealTriangulation C)
    (F : List (Fin n)) (fn : F.Nodup) (face : T.face F.toFinset)
    (others : List (List (Fin n)))
    (traits : ∀ J∈others, J.Nodup ∧ J.Pairwise (·<·) ∧ J.length=F.length ∧ T.face J.toFinset)
    (sorted : F.Pairwise (·<·)) :
    ∃ f : List (Fin n) → ℤ,
      Descends (circuitWord (realSpanRules C)) f ∧ f F≠0 ∧
      ∀ J∈others, J≠F → f J=0 := by
  classical
  by_cases empty : F=[]
  · refine ⟨fun L => if L=[] then 1 else 0,zeroWord_descends C ℓ norm,by simp [empty],?_⟩
    intro J _ ne
    simp [empty] at ne
    simp [ne]
  let W := realSpanSpace C F.toFinset
  have hit : ∀ e∈F.toFinset, C e∈W := fun e he => Submodule.subset_span ⟨e,he,rfl⟩
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil F empty
  let fb : W := ⟨C a,hit a (List.mem_toFinset.mpr ha)⟩
  let j := Module.finrank ℝ W
  let chart : W ≃ₗ[ℝ] (Fin j → ℝ) := (FiniteDimensional.finBasis ℝ W).equivFun
  let D := spanChartColumn C W chart fb
  have rank : F.length=j := (List.toFinset_card_of_nodup fn).symm.trans
    (real_span_rank_eq C F.toFinset (T.independent _ face)).symm
  have inside : ColumnsIn C W F := fun e he => hit e (List.mem_toFinset.mpr he)
  have indD := (spanChart_independent C W chart fb F.toFinset hit).mpr (T.independent _ face)
  obtain ⟨w,fw,positive,gen⟩ := real_generic_face_point D F.toFinset indD
  let q := combination D w
  have qF : InCone D F.toFinset q := ⟨w,fw,rfl⟩
  have avoid (S : Finset (Fin n)) (low : S.card<j) : ¬InCone D S q := by
    rintro ⟨v,vS,hv⟩
    exact gen S (by rwa [List.toFinset_card_of_nodup fn,rank]) ((inRealSpan_iff D S q).mp ⟨v,vS.1,hv⟩)
  let f := spanConeTest C W chart fb q
  refine ⟨f,spanConeTest_descends C W chart fb ℓ norm (norm a) q avoid,?_ ,?_⟩
  · rw [f,spanConeTest,if_pos inside]
    rw [realConeTest,if_pos ⟨fn,rank,indD,qF⟩]
    have det := real_face_nonzero_det D F rank fn indD
    rcases lt_or_gt_of_ne det with neg | pos
    · simp [realOrientation,neg,not_lt_of_ge neg.le]
    · simp [realOrientation,pos]
  · intro J hj ne
    by_cases contained : ColumnsIn C W J
    · have allJ (e : Fin n) (he : e∈J.toFinset) : C e∈W := contained e (List.mem_toFinset.mp he)
      have notCone : ¬InCone D J.toFinset q := by
        intro qJ
        have eq := spanChart_combination C W chart fb w (fun e h => hit e (fw.1 ((mem_weightSupport _ _).mpr h)))
        obtain ⟨v,hv,ev⟩ := (spanChart_cone C W chart fb J.toFinset allJ q).mp qJ
        have same := T.intersection F.toFinset J.toFinset face (traits J hj).2.2.2 w v fw hv (eq.symm.trans ev.symm)
        have incl : F.toFinset⊆J.toFinset := fun e he => hv.1 ((mem_weightSupport _ _).mpr
          (same ▸ ne_of_gt (positive e he)))
        have sz : J.toFinset.card≤F.toFinset.card := by
          rw [List.toFinset_card_of_nodup fn,List.toFinset_card_of_nodup (traits J hj).1,(traits J hj).2.2.1]
        apply ne
        apply sorted_words_eq J F (traits J hj).2.1 sorted
        intro e
        have hit := congrArg (fun S : Finset (Fin n) => e∈S) (Finset.eq_of_subset_of_card_le incl sz)
        simpa using hit.to_iff.symm
      simp [f,spanConeTest,contained,realConeTest,notCone,D]
    · simp [f,spanConeTest,contained]

end Papers.RealRadon
