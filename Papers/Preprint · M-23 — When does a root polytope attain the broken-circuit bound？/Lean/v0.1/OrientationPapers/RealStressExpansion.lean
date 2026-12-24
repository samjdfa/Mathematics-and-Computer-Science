import OrientationPapers.RealSpanFanTest
import OrientationPapers.StressCoefficient

namespace Papers.RealStress

open Papers.RealRadon Papers.BrokenCircuit Papers.ConeIndicators
  Papers.FaceQuotientBoundary Papers.ShellingCohomology Papers.StressChase
open scoped BigOperators

variable {n d : ℕ}
local notation "Coord" => Fin d → ℝ

def realNBCFaces (C : Fin n → Coord) (F : Finset (Fin n)) : Prop :=
  nbcWord (realSpanRules C) (faceWord F)

def spanBoundary (C : Fin n → Coord) (boundary : Submodule ℝ Coord → Prop) :
    Finset (Fin n) → Prop := fun F => boundary (realSpanSpace C F)

theorem realNBCFaces_down (C : Fin n → Coord) : DownClosed (realNBCFaces C) := by
  intro S T sub nbc
  have inc : Included (supportOf (faceWord S)) (supportOf (faceWord T)) := by
    intro j hj
    have mem (B : Finset (Fin n)) : Selected (supportOf (faceWord B)) j ↔ j∈B := by
      rw [supportOf_selected,← List.mem_toFinset,faceWord_set]
    exact (mem T).mpr (sub ((mem S).mp hj))
  exact ⟨independent_subset (realSpanRules C) inc nbc.1,
    noBroken_subset (realSpanRules C) inc nbc.2⟩

private theorem selectedFaceWord (F : Finset (Fin n)) :
    selectedSet (supportOf (faceWord F))=F := by
  ext j
  simp [supportOf_selected,← List.mem_toFinset,faceWord_set]

theorem realNBCFaces_independent (C : Fin n → Coord) (F : Finset (Fin n)) (h : realNBCFaces C F) :
    FaceIndependent C F := by
  have h' := (realSpanRules_independent C _).mp (nbc_independent (realSpanRules C) h)
  rwa [selectedFaceWord] at h'

structure RealStraightening (C : Fin n → Coord) where
  expansion : List (Fin n) → WordSum (Fin n)
  exact : ∀ U, U.Nodup → FaceIndependent C U.toFinset →
    SameClass (circuitWord (realSpanRules C)) [(1,U)] (expansion U)
  terms : ∀ U, U.Nodup → FaceIndependent C U.toFinset → ∀ t∈expansion U,
    t.2.Nodup ∧ t.2.Pairwise (·<·) ∧ nbcWord (realSpanRules C) t.2 ∧
      t.2.length=U.length ∧ realSpanSpace C t.2.toFinset=realSpanSpace C U.toFinset

theorem realStraightening_exists (C : Fin n → Coord) : Nonempty (RealStraightening C) := by
  classical
  have spec (U : List (Fin n)) (nd : U.Nodup) (ind : FaceIndependent C U.toFinset) :
      ∃ A : WordSum (Fin n),
        SameClass (circuitWord (realSpanRules C)) [(1,U)] A ∧
        ∀ t∈A, t.2.Nodup ∧ t.2.Pairwise (·<·) ∧ nbcWord (realSpanRules C) t.2 ∧
          t.2.length=U.length ∧ realSpanSpace C t.2.toFinset=realSpanSpace C U.toFinset := by
    have sup (L : List (Fin n)) : selectedSet (supportOf L)=L.toFinset := by
      ext j
      simp [supportOf_selected]
    have iU : Independent (realSpanRules C) (supportOf U) :=
      (realSpanRules_independent C _).mpr (by rwa [sup])
    obtain ⟨A,eq,properties⟩ := sorted_nbc_expansion (realSpanRules C) U nd iU
    refine ⟨A,eq,?_⟩
    rintro ⟨k,V⟩ h
    obtain ⟨vn,vs,nbc,same⟩ := properties k V h
    have iV : FaceIndependent C V.toFinset := by
      rw [← sup]
      exact (realSpanRules_independent C _).mp (nbc_independent (realSpanRules C) nbc)
    have space := (sameRealSpan C U V same).symm
    have size := congrArg (Module.finrank ℝ) space
    rw [real_span_rank_eq C _ iV,real_span_rank_eq C _ ind,
      List.toFinset_card_of_nodup vn,List.toFinset_card_of_nodup nd] at size
    exact ⟨vn,vs,nbc,size,space⟩
  let expansion (U : List (Fin n)) : WordSum (Fin n) :=
    if h : U.Nodup ∧ FaceIndependent C U.toFinset then (spec U h.1 h.2).choose else []
  refine ⟨⟨expansion,?_ ,?_⟩⟩
  · intro U nd ind
    simpa only [expansion,dif_pos (And.intro nd ind)] using (spec U nd ind).choose_spec.1
  · intro U nd ind
    simpa only [expansion,dif_pos (And.intro nd ind)] using (spec U nd ind).choose_spec.2

theorem realColumnAnn_transport {C : Fin n → Coord} {J S : Finset (Fin n)} {i : ℕ}
    (inc : realSpanSpace C S≤realSpanSpace C J) (f : columnAnnForms C J i) :
    f.val∈columnAnnForms C S i := by
  refine ⟨f.property.1,?_⟩
  intro e he p q
  have es : C e∈realSpanSpace C S := Submodule.subset_span ⟨e,he,rfl⟩
  obtain ⟨w,ws,eq⟩ := (inRealSpan_iff C J (C e)).mpr (inc es)
  rw [← eq]
  change f.val (p++(∑ e, w e • C e)::q)=0
  rw [form_slot_sum f.property.1]
  apply Finset.sum_eq_zero
  intro j _
  by_cases inside : j∈J
  · rw [f.property.2 j inside p q,mul_zero]
  · have w0 : w j=0 := by by_contra nz; exact inside (ws ((mem_weightSupport _ _).mpr nz))
    rw [w0,zero_mul]

variable (C : Fin n → Coord) (T : RealTriangulation C)
  (Y : Submodule ℝ Coord → Prop) (i j : ℕ)

local notation "FanFace" => ExteriorFace (relativeFaces T.face (spanBoundary C Y)) j
local notation "NBCFace" => ExteriorFace (relativeFaces (realNBCFaces C) (spanBoundary C Y)) j

theorem presentNBC (A : RealStraightening C) (F : FanFace) (t : ℤ × List (Fin n))
    (ht : t∈A.expansion (faceWord F.val)) :
    ∃ G : NBCFace, faceWord G.val=t.2 := by
  have fInd : FaceIndependent C (faceWord F.val).toFinset := by
    rw [faceWord_set]
    exact T.independent _ F.property.2.1
  obtain ⟨nd,sort,h,rank,same⟩ := A.terms _ (faceWord_nodup _) fInd t ht
  let V := t.2.toFinset
  have eq : faceWord V=t.2 := by
    apply sorted_words_eq
    · exact orderWord_sorted _ (Finset.nodup_toList V)
    · exact sort
    · intro e
      rw [← List.mem_toFinset,faceWord_set,List.mem_toFinset]
  have card : V.card=j := (List.toFinset_card_of_nodup nd).trans
    (rank.trans ((faceWord_length _).trans F.property.1))
  have keep : ¬Y (realSpanSpace C V) := by
    rw [same,faceWord_set]
    exact F.property.2.2
  exact ⟨⟨V,card,by simpa [realNBCFaces,eq] using h,keep⟩,eq⟩

theorem realExpansion_preserves_span (A : RealStraightening C) (F : FanFace) (G : NBCFace)
    (nonzero : expansionMatrix A.expansion (faceWord G.val) (faceWord F.val)≠0) :
    realSpanSpace C G.val=realSpanSpace C F.val := by
  classical
  obtain ⟨t,ht,e⟩ : ∃ t∈A.expansion (faceWord F.val), t.2=faceWord G.val := by
    by_contra! no
    exact nonzero (coefficient_zero_outside _ _ no)
  have ind : FaceIndependent C (faceWord F.val).toFinset := by
    rw [faceWord_set]
    exact T.independent _ F.property.2.1
  have space := (A.terms _ (faceWord_nodup _) ind t ht).2.2.2.2
  rwa [e,faceWord_set,faceWord_set] at space

noncomputable def realAnnExpansion (A : RealStraightening C) :
    (∀ F : FanFace, columnAnnForms C F.val i) →ₗ[ℝ]
      (∀ G : NBCFace, columnAnnForms C G.val i) := by
  classical
  letI := finiteFaces (relativeFaces T.face (spanBoundary C Y)) j
  let m (G : NBCFace) (F : FanFace) := expansionMatrix A.expansion (faceWord G.val) (faceWord F.val)
  refine { toFun := fun f G => ⟨∑ F, (m G F : ℝ) • (f F).val,?_⟩
           map_add' := ?_
           map_smul' := ?_ }
  · apply (columnAnnForms C G.val i).sum_mem
    intro F _
    by_cases z : m G F=0
    · simp [z]
    · apply (columnAnnForms C G.val i).smul_mem
      exact realColumnAnn_transport
        (le_of_eq (realExpansion_preserves_span C T Y j A F G z)) (f F)
  · intro f g
    funext G
    apply Subtype.ext
    simp [smul_add,Finset.sum_add_distrib]
  · intro c f
    funext G
    apply Subtype.ext
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun F _ => smul_comm _ _ _

private theorem evaluate_real_columns (A : RealStraightening C) (F : FanFace)
    (g : List (Fin n) → ℤ) (desc : Descends (circuitWord (realSpanRules C)) g) :
    letI := finiteFaces (relativeFaces (realNBCFaces C) (spanBoundary C Y)) j
    (∑ G : NBCFace, (expansionMatrix A.expansion (faceWord G.val) (faceWord F.val) : ℝ)*(g (faceWord G.val) : ℝ)) =
      (g (faceWord F.val) : ℝ) := by
  classical
  intro I
  let U := A.expansion (faceWord F.val)
  let L := (Finset.univ : Finset NBCFace).toList.map (fun G => faceWord G.val)
  have inject (a b : NBCFace) (eq : faceWord a.val=faceWord b.val) : a=b :=
    Subtype.ext (by simpa only [faceWord_set] using congrArg List.toFinset eq)
  have nd : L.Nodup := (Finset.nodup_toList _).map (fun _ _ => inject _ _)
  have covers (t : ℤ × List (Fin n)) (ht : t∈U) : t.2∈L := by
    obtain ⟨G,e⟩ := presentNBC C T Y j A F t ht
    exact List.mem_map.mpr ⟨G,by simp,e⟩
  have equation := evaluate_coordinates U L nd covers g
  have fInd : FaceIndependent C (faceWord F.val).toFinset := by
    rw [faceWord_set]
    exact T.independent _ F.property.2.1
  have e := A.exact _ (faceWord_nodup _) fInd g desc
  have start : evaluate [(1,faceWord F.val)] g=g (faceWord F.val) := by simp [evaluate]
  rw [start,equation] at e
  have h : ((∑ G : NBCFace, expansionMatrix A.expansion (faceWord G.val) (faceWord F.val) *
        g (faceWord G.val)) : ℤ)=g (faceWord F.val) := by
    simpa [L,expansionMatrix,U,List.map_map,Function.comp_def] using e.symm
  exact_mod_cast h

/-- Real fan stress coefficients inject into the real NBC coefficient
spaces. Evaluating the coordinate matrix against a private geometric
test recovers each original form at every tuple of vectors. -/
theorem realAnnExpansion_injective (A : RealStraightening C) (ℓ : Coord →ₗ[ℝ] ℝ)
    (norm : ∀ e, ℓ (C e)=1) :
    Function.Injective (realAnnExpansion C T Y i j A) := by
  classical
  letI := finiteFaces (relativeFaces T.face (spanBoundary C Y)) j
  letI := finiteFaces (relativeFaces (realNBCFaces C) (spanBoundary C Y)) j
  intro v w equal
  funext F
  apply Subtype.ext
  funext q
  let fan := (Finset.univ : Finset FanFace).toList.map (fun G => faceWord G.val)
  have good (J : List (Fin n)) (h : J∈fan) :
      J.Nodup ∧ J.Pairwise (·<·) ∧ J.length=(faceWord F.val).length ∧ T.face J.toFinset := by
    obtain ⟨G,_,rfl⟩ := List.mem_map.mp h
    exact ⟨faceWord_nodup G.val,orderWord_sorted _ (Finset.nodup_toList G.val),by simp [faceWord_length,G.property.1,F.property.1],
      by simpa [faceWord_set] using G.property.2.1⟩
  obtain ⟨test,desc,own,off⟩ := real_fan_private_all_degrees C ℓ norm T (faceWord F.val)
    (faceWord_nodup _) (by simpa [faceWord_set] using F.property.2.1) fan good
    (orderWord_sorted _ (Finset.nodup_toList F.val))
  let a (U : FanFace) := (v U).val q-(w U).val q
  let m (G : NBCFace) (U : FanFace) := (expansionMatrix A.expansion (faceWord G.val) (faceWord U.val) : ℝ)
  have row (G : NBCFace) : (∑ U : FanFace, m G U*a U)=0 := by
    have h := congrFun (congrArg Subtype.val (congrFun equal G)) q
    change (∑ F : FanFace, (m G F • (v F).val) q)=(∑ F : FanFace, (m G F • (w F).val) q) at h
    simp only [Pi.smul_apply,smul_eq_mul] at h
    simp only [a,mul_sub,Finset.sum_sub_distrib,h,sub_self]
  have isolate : (∑ U : FanFace, a U*(test (faceWord U.val) : ℝ))=0 := by
    calc
      _ = ∑ U : FanFace, ∑ G : NBCFace, (m G U*a U)*(test (faceWord G.val) : ℝ) := by
        apply Finset.sum_congr rfl
        intro U _
        rw [← evaluate_real_columns C T Y j A U test desc,Finset.mul_sum]
        exact Finset.sum_congr rfl (fun G _ => by ring)
      _ = ∑ G : NBCFace, (∑ U : FanFace, m G U*a U)*(test (faceWord G.val) : ℝ) := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = 0 := by simp [row]
  rw [Finset.sum_eq_single F] at isolate
  · have ownR : (test (faceWord F.val) : ℝ)≠0 := by exact_mod_cast own
    exact sub_eq_zero.mp ((mul_eq_zero.mp isolate).resolve_right ownR)
  · intro U _ ne
    have words : faceWord U.val≠faceWord F.val := fun e => ne (Subtype.ext
      (by simpa only [faceWord_set] using congrArg List.toFinset e))
    have member : faceWord U.val∈fan := List.mem_map.mpr ⟨U,by simp,rfl⟩
    rw [off _ member words,Int.cast_zero,mul_zero]
  · simp

end Papers.RealStress
