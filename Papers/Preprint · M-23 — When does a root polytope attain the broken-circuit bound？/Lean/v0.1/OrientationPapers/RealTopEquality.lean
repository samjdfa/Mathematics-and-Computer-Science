import OrientationPapers.RealChartRefinement

namespace Papers.RealRadon

open Papers.BrokenCircuit Papers.FaceQuotientBoundary Papers.ConeIndicators
  Papers.ShellingCohomology
open scoped BigOperators

variable {n d : ℕ}
local notation "Coord" => Fin d → ℝ

private theorem weight_off {S : Finset (Fin n)} {v : Fin n → ℝ}
    (support : weightSupport v⊆S) {i : Fin n} (hi : i∉S) : v i=0 := by
  by_contra nz
  exact hi (support ((mem_weightSupport v i).mpr nz))

/-- Insert the nonnegative basis coordinates of the columns of a subcone
into the coefficients of a point of that subcone. -/
private theorem substitute_weights (C : Fin n → Coord) (B F : Finset (Fin n))
    (β : Fin n → Fin n → ℝ) (bpos : ∀ j∈F, NonnegativeOn B (β j))
    (beq : ∀ j∈F, combination C (β j)=C j)
    (x : Fin n → ℝ) (hx : NonnegativeOn F x) :
    NonnegativeOn B (∑ j∈F, x j • β j) ∧
      combination C (∑ j∈F, x j • β j)=combination C x := by
  classical
  constructor
  · constructor
    · intro i hi
      by_contra off
      apply (mem_weightSupport _ _).mp hi
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact Finset.sum_eq_zero fun j hj => by rw [weight_off (bpos j hj).1 off,mul_zero]
    · intro i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact Finset.sum_nonneg fun j hj => mul_nonneg (hx.2 j) ((bpos j hj).2 i)
  · rw [map_sum]
    calc
      (∑ j∈F, combination C (x j • β j)) = ∑ j∈F, x j • C j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [map_smul,beq j hj]
      _ = combination C x := by
        change (∑ j∈F, x j • C j) = ∑ j, x j • C j
        exact Finset.sum_subset (Finset.subset_univ _) fun j _ h => by
          rw [weight_off hx.1 h,zero_smul]

/-- Refinement of an independent cone restricts to the cones on all its
subsets. Nonnegativity forces each active column in the refining face
to lie on the required coordinate face. -/
theorem real_refinement_restrict {C : Fin n → Coord} {T : RealTriangulation C}
    {B S : Finset (Fin n)} (ind : FaceIndependent C B) (sub : S⊆B)
    (cover : CoversCone T B) : CoversCone T S := by
  classical
  intro q qS
  obtain ⟨F,hF,⟨x,hx,xq⟩,insideB⟩ := cover q (inCone_mono sub qS)
  obtain ⟨y,hy,yq⟩ := qS
  have columns (j : Fin n) (h : j∈F) : ∃ v, NonnegativeOn B v ∧ combination C v=C j :=
    insideB (C j) (inCone_mono (Finset.singleton_subset_iff.mpr h)
      ⟨vertexWeight j,vertexWeight_nonneg j,vertexWeight_value C j⟩)
  let β (j : Fin n) : Fin n → ℝ := if h : j∈F then (columns j h).choose else 0
  have spec (j : Fin n) (h : j∈F) : NonnegativeOn B (β j) ∧ combination C (β j)=C j := by
    simpa only [β,dif_pos h] using (columns j h).choose_spec
  let bpos := fun j h => (spec j h).1
  let beq := fun j h => (spec j h).2
  let b := ∑ j∈F, x j • β j
  have hb : NonnegativeOn B b ∧ combination C b=combination C x :=
    substitute_weights C B F β bpos beq x hx
  have same : b=y := by
    apply sub_eq_zero.mp
    apply ind
    · intro i hi
      by_contra outside
      have e := weight_off hb.1.1 outside
      have f := weight_off (hy.1.trans sub) outside
      exact (mem_weightSupport _ _).mp hi (by simp [Pi.sub_apply,e,f])
    · rw [map_sub,hb.2,xq,yq,sub_self]
  let G := F.filter (fun j => InCone C S (C j))
  have subGF : G⊆F := Finset.filter_subset _ _
  have supported : weightSupport x⊆G := by
    intro j hj
    have jF := hx.1 hj
    apply Finset.mem_filter.mpr
    refine ⟨jF,β j,⟨?_ ,(bpos j jF).2⟩,beq j jF⟩
    intro i hi
    by_contra outside
    have eq : b i=0 := by rw [same,weight_off hy.1 outside]
    have le : x j * β j i≤b i := by
      change x j * β j i ≤ (∑ k∈F, x k • β k) i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact Finset.single_le_sum (fun k hk => mul_nonneg (hx.2 k) ((bpos k hk).2 i)) jF
    have xp : 0<x j := lt_of_le_of_ne (hx.2 j) (Ne.symm ((mem_weightSupport _ _).mp hj))
    have bp : 0<β j i := lt_of_le_of_ne ((bpos j jF).2 i)
      (Ne.symm ((mem_weightSupport _ _).mp hi))
    exact (not_lt_of_ge (eq ▸ le)) (mul_pos xp bp)
  refine ⟨G,T.downward G F hF subGF,⟨x,⟨supported,hx.2⟩,xq⟩,?_⟩
  rintro z ⟨u,hu,uz⟩
  have col (j : Fin n) (hj : j∈G) : ∃ v, NonnegativeOn S v ∧ combination C v=C j :=
    (Finset.mem_filter.mp hj).2
  let γ (j : Fin n) : Fin n → ℝ := if h : j∈G then (col j h).choose else 0
  have certificate (j : Fin n) (h : j∈G) : NonnegativeOn S (γ j) ∧ combination C (γ j)=C j := by
    simpa only [γ,dif_pos h] using (col j h).choose_spec
  obtain ⟨pos,eq⟩ := substitute_weights C S G γ (fun j hj => (certificate j hj).1)
    (fun j hj => (certificate j hj).2) u hu
  exact ⟨_,pos,eq.trans uz⟩

theorem real_full_basis_extension (C : Fin n → Coord) (full : realSpanSpace C Finset.univ=⊤)
    (S : Finset (Fin n)) (ind : FaceIndependent C S) :
    ∃ B, S⊆B ∧ FaceIndependent C B ∧ B.card=d := by
  let cl := realSpanRules C
  have sin : Independent cl (setMask S) := (realSpanRules_independent C _).mpr
    (by simpa only [selectedSet_setMask] using ind)
  obtain ⟨B,⟨iB,spB⟩,incl⟩ := mask_basis_extension cl (realSpanRules_self C) _ sin
  have sub : S⊆selectedSet B := by
    simpa only [selectedSet_setMask] using (included_iff_selectedSet _ _).mp incl
  have bInd := (realSpanRules_independent C B).mp iB
  have spans : realSpanSpace C (selectedSet B)=⊤ := by
    apply le_antisymm le_top
    rw [← full]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,_,rfl⟩
    exact (inRealSpan_iff C _ _).mp (spB j)
  refine ⟨selectedSet B,sub,bInd,?_⟩
  rw [← real_span_rank_eq C _ bInd,spans,Submodule.finrank_top,
    Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

noncomputable def realFanTopWords (C : Fin n → Coord) (T : RealTriangulation C) :
    List (List (Fin n)) := by
  classical
  exact ((shortWords n (d+1)).toFinset.filter fun F =>
    F.Pairwise (·<·) ∧ F.length=d ∧ T.face F.toFinset).toList

noncomputable def realNBCTopWords (C : Fin n → Coord) : List (List (Fin n)) := by
  classical
  exact ((shortWords n (d+1)).toFinset.filter fun F =>
    F.Pairwise (·<·) ∧ F.length=d ∧ nbcWord (realSpanRules C) F).toList

private theorem mem_realFanTopWords {C : Fin n → Coord} {T : RealTriangulation C} {F : List (Fin n)} :
    F∈realFanTopWords C T ↔ F.Pairwise (·<·) ∧ F.length=d ∧ T.face F.toFinset := by
  classical
  rw [realFanTopWords,Finset.mem_toList,Finset.mem_filter,List.mem_toFinset,shortWords_spec]
  exact ⟨And.right,fun h => ⟨by rw [h.2.1]; omega,h⟩⟩

private theorem mem_realNBCTopWords {C : Fin n → Coord} {F : List (Fin n)} :
    F∈realNBCTopWords C ↔ F.Pairwise (·<·) ∧ F.length=d ∧ nbcWord (realSpanRules C) F := by
  classical
  rw [realNBCTopWords,Finset.mem_toList,Finset.mem_filter,List.mem_toFinset,shortWords_spec]
  exact ⟨And.right,fun h => ⟨by rw [h.2.1]; omega,h⟩⟩

private theorem strict_word_nodup {F : List (Fin n)} (h : F.Pairwise (·<·)) : F.Nodup :=
  h.imp fun e => ne_of_lt e

private theorem selectedSupport_set (F : List (Fin n)) : selectedSet (supportOf F)=F.toFinset := by
  ext j
  simp [supportOf_selected]

theorem sameRealSpan (C : Fin n → Coord) (U V : List (Fin n))
    (same : SameSpan (realSpanRules C) (supportOf U) (supportOf V)) :
    realSpanSpace C U.toFinset=realSpanSpace C V.toFinset := by
  have mul (X Y : List (Fin n)) (imp : ∀ j, (realSpanRules C).spans (supportOf X) j →
      (realSpanRules C).spans (supportOf Y) j) :
      realSpanSpace C X.toFinset≤realSpanSpace C Y.toFinset := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    apply (inRealSpan_iff C _ _).mp
    have e : InRealSpan C (selectedSet (supportOf Y)) (C j) :=
      imp j (realSpanRules_self C _ _ ((supportOf_selected X j).mpr (List.mem_toFinset.mp hj)))
    rwa [selectedSupport_set] at e
  exact le_antisymm (mul U V fun j => (same j).mp) (mul V U fun j => (same j).mpr)

private theorem real_top_nbc_expansion (C : Fin n → Coord) (U : List (Fin n)) (nd : U.Nodup)
    (rank : U.length=d) (ind : FaceIndependent C U.toFinset) :
    ∃ W : WordSum (Fin n), SameClass (circuitWord (realSpanRules C)) [(1,U)] W ∧
      ∀ t∈W, t.2∈realNBCTopWords C := by
  have iU : Independent (realSpanRules C) (supportOf U) :=
    (realSpanRules_independent C _).mpr (by rwa [selectedSupport_set])
  obtain ⟨W,e,spec⟩ := sorted_nbc_expansion (realSpanRules C) U nd iU
  refine ⟨W,e,?_⟩
  rintro ⟨c,V⟩ hv
  obtain ⟨vn,vs,vNBC,same⟩ := spec c V hv
  have iV : FaceIndependent C V.toFinset := by
    rw [← selectedSupport_set]
    exact (realSpanRules_independent C _).mp (nbc_independent _ vNBC)
  have dims := congrArg (fun S : Submodule ℝ Coord => Module.finrank ℝ S) (sameRealSpan C U V same)
  rw [real_span_rank_eq C _ ind,real_span_rank_eq C _ iV,
    List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup vn] at dims
  exact mem_realNBCTopWords.mpr ⟨vs,dims.symm.trans rank,vNBC⟩

/-- Conditions 3 and 4 in the real coordinate section. The counted words
are the increasing representatives of the actual top faces and NBC bases. -/
theorem real_top_count_iff_radon (C : Fin n → Coord) (ℓ : Coord →ₗ[ℝ] ℝ)
    (norm : ∀ j, ℓ (C j)=1) (distinct : Function.Injective C)
    (full : realSpanSpace C Finset.univ=⊤)
    (T : RealTriangulation C) (used : FullUse T) :
    (realFanTopWords C T).length=(realNBCTopWords C).length ↔ CircuitPointsPresent C := by
  classical
  let fan := realFanTopWords C T
  let nbc := realNBCTopWords C
  have fn : fan.Nodup := by unfold fan realFanTopWords; exact Finset.nodup_toList _
  have nn : nbc.Nodup := by unfold nbc realNBCTopWords; exact Finset.nodup_toList _
  have traits (F : List (Fin n)) (h : F∈fan) :
      F.Nodup ∧ F.Pairwise (·<·) ∧ F.length=d ∧ T.face F.toFinset := by
    have f := mem_realFanTopWords.mp h
    exact ⟨strict_word_nodup f.1,f⟩
  have complete (F : List (Fin n)) (face : T.face F.toFinset) (sorted : F.Pairwise (·<·))
      (rank : F.length=d) : F∈fan := mem_realFanTopWords.mpr ⟨sorted,rank,face⟩
  have nbTraits (F : List (Fin n)) (h : F∈nbc) :
      F.Nodup ∧ F.Pairwise (·<·) ∧ nbcWord (realSpanRules C) F := by
    have f := mem_realNBCTopWords.mp h
    exact ⟨strict_word_nodup f.1,f.1,f.2.2⟩
  have nbRank (F : List (Fin n)) (h : F∈nbc) : F.length=d :=
    (mem_realNBCTopWords.mp h).2.1
  have expansions (F : List (Fin n)) (h : F∈fan) :
      ∃ W : WordSum (Fin n), SameClass (circuitWord (realSpanRules C)) [(1,F)] W ∧
        ∀ t∈W, t.2∈nbc :=
    real_top_nbc_expansion C F (traits F h).1 (traits F h).2.2.1
      (T.independent _ (traits F h).2.2.2)
  let A (F : List (Fin n)) : WordSum (Fin n) :=
    if h : F∈fan then (expansions F h).choose else []
  have spec (F : List (Fin n)) (h : F∈fan) :
      SameClass (circuitWord (realSpanRules C)) [(1,F)] (A F) ∧ ∀ t∈A F, t.2∈nbc := by
    simpa only [A,dif_pos h] using (expansions F h).choose_spec
  have valid := fun F h => (spec F h).1
  have covers := fun F h => (spec F h).2
  constructor
  · intro count
    apply real_refinement_radon ℓ norm T
    intro S si
    obtain ⟨B,sub,bi,rank⟩ := real_full_basis_extension C full S si
    let U := faceWord B
    have ue : U.toFinset=B := faceWord_set B
    have un : U.Nodup := faceWord_nodup B
    have ul : U.length=d := (faceWord_length B).trans rank
    have ui : FaceIndependent C U.toFinset := by rwa [ue]
    obtain ⟨W,related,allowed⟩ := real_top_nbc_expansion C U un ul ui
    obtain ⟨a,an,c,identity⟩ := real_equal_top_spans C ℓ norm T fan nbc fn nn count traits A
      valid covers U W related allowed
    have cover := real_top_span_refines_basis C ℓ norm T fan fn traits complete U un ul ui a an c identity
    rw [ue] at cover
    exact real_refinement_restrict bi sub cover
  · intro closure
    exact real_radon_top_count C ℓ norm distinct closure T used fan nbc fn nn traits complete
      nbTraits nbRank A valid covers

end Papers.RealRadon
