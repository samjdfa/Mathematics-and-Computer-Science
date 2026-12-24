import OrientationPapers.RealStressDeletion

namespace Papers.RealStress

open Papers.RealRadon Papers.BrokenCircuit Papers.ConeIndicators
  Papers.FaceQuotientBoundary Papers.ShellingCohomology Papers.StressChase
open scoped BigOperators

variable {n d : ℕ}
local notation "Coord" => Fin d → ℝ

private theorem deletedWord_sublist (U : List (Fin n)) (a : ℤ) {t : ℤ × List (Fin n)}
    (h : t∈deleteWord a U) : t.2.Sublist U ∧ t.2.length+1=U.length := by
  induction U generalizing a t with
  | nil => simp [deleteWord] at h
  | cons e U ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · exact ⟨List.sublist_cons_self _,by simp⟩
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp tail
      obtain ⟨sub,len⟩ := ih (-a) hv
      exact ⟨sub.cons_cons e,by simp only [List.length_cons]; omega⟩

private theorem words_over_faces (Z : Finset (Fin n) → Prop) (j : ℕ) (W : WordSum (Fin n))
    (cover : ∀ w∈W, ∃ F : ExteriorFace Z j, faceWord F.val=w.2) (f : List (Fin n) → ℤ) :
    evaluate W f=(letI := finiteFaces Z j; ∑ F : ExteriorFace Z j,
      coefficient W (faceWord F.val)*f (faceWord F.val)) := by
  classical
  letI := finiteFaces Z j
  let words := (Finset.univ : Finset (ExteriorFace Z j)).toList.map (fun F => faceWord F.val)
  have inject : Function.Injective (fun F : ExteriorFace Z j => faceWord F.val) := by
    intro F G eq
    apply Subtype.ext
    simpa only [faceWord_set] using congrArg List.toFinset eq
  have nd : words.Nodup := (Finset.nodup_toList _).map inject
  have inWords (w : ℤ × List (Fin n)) (h : w∈W) : w.2∈words := by
    obtain ⟨F,e⟩ := cover w h
    exact List.mem_map.mpr ⟨F,by simp,e⟩
  simpa [words,List.map_map,Function.comp_def] using evaluate_coordinates W words nd inWords f

private theorem signed_delete_eval (W : WordSum (Fin n)) (G : List (Fin n)) :
    coefficient (delete W) G=evaluate W (fun V => coefficient (deleteWord 1 V) G) := by
  rw [coefficient_delete_effect]
  unfold evaluate
  apply congrArg List.sum
  exact List.map_congr_left fun _ _ => Int.mul_comm _ _

private theorem signed_expand_eval (A : List (Fin n) → WordSum (Fin n))
    (W : WordSum (Fin n)) (G : List (Fin n)) :
    coefficient (expandSum A W) G=evaluate W (fun V => expansionMatrix A G V) := by
  rw [coeff_expandSum]
  unfold evaluate
  apply congrArg List.sum
  exact List.map_congr_left fun _ _ => Int.mul_comm _ _

private theorem evaluate_filter_zero {W : WordSum (Fin n)} {keep : ℤ × List (Fin n) → Bool}
    (f : List (Fin n) → ℤ) (zero : ∀ t∈W, keep t=false → f t.2=0) :
    evaluate (W.filter keep) f=evaluate W f := by
  induction W with
  | nil => rfl
  | cons t W ih =>
    have tail := ih (fun v h => zero v (List.mem_cons_of_mem _ h))
    cases e : keep t
    · have off := zero t List.mem_cons_self e
      simp [evaluate,e,off] at tail ⊢
      exact tail
    · simpa [evaluate,e] using congrArg (t.1*f t.2 + ·) tail

private theorem canonical_word (U : List (Fin n)) (sorted : U.Pairwise (·<·)) :
    faceWord U.toFinset=U := by
  apply sorted_words_eq
  · exact orderWord_sorted _ (Finset.nodup_toList _)
  · exact sorted
  · intro e
    rw [← List.mem_toFinset,faceWord_set,List.mem_toFinset]

variable (C : Fin n → Coord) (T : RealTriangulation C)
  (Y : Submodule ℝ Coord → Prop) (A : RealStraightening C)

local notation "Fan" j => ExteriorFace (relativeFaces T.face (spanBoundary C Y)) j
local notation "NBC" j => ExteriorFace (relativeFaces (realNBCFaces C) (spanBoundary C Y)) j

private theorem no_loops_real (ℓ : Coord →ₗ[ℝ] ℝ) (norm : ∀ e, ℓ (C e)=1) :
    ∀ e, ¬(realSpanRules C).spans (supportOf []) e := by
  intro e h
  change InRealSpan C (selectedSet (supportOf [])) (C e) at h
  obtain ⟨w,sup,eq⟩ := h
  have vanish : w=0 := by
    funext j
    by_contra nonzero
    have q := sup ((mem_weightSupport w j).mpr nonzero)
    simpa [supportOf_selected] using q
  rw [vanish,map_zero] at eq
  have h := norm e
  rw [← eq,map_zero] at h
  norm_num at h

/-- The real relative matrix identity is certified in integer
Orlik–Solomon coordinates on each column. A discarded source
deletion cannot straighten onto a retained target span. -/
theorem real_relative_matrix_commutes (ℓ : Coord →ₗ[ℝ] ℝ) (norm : ∀ e, ℓ (C e)=1)
    (j : ℕ) (F : Fan (j+1)) (G : NBC j) :
    letI := finiteFaces (relativeFaces T.face (spanBoundary C Y)) j
    letI := finiteFaces (relativeFaces (realNBCFaces C) (spanBoundary C Y)) (j+1)
    (∑ H : NBC (j+1), deletionCoefficient H.val G.val*
      expansionMatrix A.expansion (faceWord H.val) (faceWord F.val))=
    ∑ U : Fan j, expansionMatrix A.expansion (faceWord G.val) (faceWord U.val)*
      deletionCoefficient F.val U.val := by
  classical
  intro fanFinite nbcFinite
  let L := faceWord F.val
  let D := deleteWord 1 L
  let J := faceWord G.val
  have lone : delete [(1,L)] = D := by simp [delete,D]
  have top : FaceIndependent C L.toFinset := by
    rw [faceWord_set]
    exact T.independent _ F.property.2.1
  have each (t : ℤ × List (Fin n)) (ht : t∈D) :
      t.2.Nodup ∧ t.2.Pairwise (·<·) ∧ t.2.length=j ∧ T.face t.2.toFinset := by
    obtain ⟨sub,len⟩ := deletedWord_sublist L 1 ht
    have size : L.length=j+1 := (faceWord_length _).trans F.property.1
    refine ⟨(faceWord_nodup F.val).sublist sub,
      (orderWord_sorted _ (Finset.nodup_toList F.val)).sublist sub,by omega,?_⟩
    apply T.downward _ F.val F.property.2.1
    rw [← faceWord_set F.val]
    exact fun e h => List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp h))
  let abs : Finset (Fin n) → Prop := realNBCFaces C
  letI := finiteFaces abs j
  let all := (Finset.univ : Finset (ExteriorFace abs j)).toList.map (fun f => faceWord f.val)
  have gIn : J∈all := List.mem_map.mpr ⟨⟨G.val,G.property.1,G.property.2.1⟩,by simp,rfl⟩
  have nd : all.Nodup := (Finset.nodup_toList _).map (fun a b eq => Subtype.ext
    (by simpa only [faceWord_set] using congrArg List.toFinset eq))
  have bases (w : List (Fin n)) (h : w∈all) :
      w.Nodup ∧ w.Pairwise (·<·) ∧ nbcWord (realSpanRules C) w := by
    obtain ⟨B,_,rfl⟩ := List.mem_map.mp h
    exact ⟨faceWord_nodup B.val,orderWord_sorted _ (Finset.nodup_toList _),B.property.2⟩
  have admit (t : ℤ × List (Fin n)) (tn : t.2.Nodup) (sorted : t.2.Pairwise (·<·))
      (size : t.2.length=j) (nb : realNBCFaces C t.2.toFinset) : t.2∈all := by
    let B : ExteriorFace abs j := ⟨t.2.toFinset,(List.toFinset_card_of_nodup tn).trans size,nb⟩
    exact List.mem_map.mpr ⟨B,by simp,canonical_word t.2 sorted⟩
  have topExp : expandSum A.expansion [(1,L)]=A.expansion L := by
    simp [expandSum]
  have leftCover : ∀ t∈delete (expandSum A.expansion [(1,L)]), t.2∈all := by
    intro t h
    rw [topExp] at h
    obtain ⟨w,hw,ht⟩ := List.mem_flatMap.mp h
    obtain ⟨wn,ws,wb,size,_⟩ := A.terms L (faceWord_nodup _) top w hw
    obtain ⟨sub,len⟩ := deletedWord_sublist w.2 w.1 ht
    have root : realNBCFaces C w.2.toFinset := by simpa [realNBCFaces,canonical_word w.2 ws] using wb
    have tsub : t.2.toFinset⊆w.2.toFinset := fun e h =>
      List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp h))
    have full : L.length=j+1 := (faceWord_length _).trans F.property.1
    exact admit t (wn.sublist sub) (ws.sublist sub) (by omega) (realNBCFaces_down C tsub root)
  have rightCover : ∀ t∈expandSum A.expansion (delete [(1,L)]), t.2∈all := by
    intro t h
    rw [lone] at h
    obtain ⟨w,hw,terms⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,ve⟩ := List.mem_map.mp terms
    have wo := each w hw
    obtain ⟨vn,vs,vb,len,_⟩ := A.terms w.2 wo.1 (T.independent _ wo.2.2.2) v hv
    have eb : v.2=t.2 := congrArg Prod.snd ve
    exact admit t (eb ▸ vn) (eb ▸ vs) (eb ▸ len.trans wo.2.2.1)
      (by rw [← eb,realNBCFaces,canonical_word v.2 vs]; exact vb)
  have validTop (w : ℤ × List (Fin n)) (hw : w∈[(1,L)]) :
      SameClass (circuitWord (realSpanRules C)) [(1,w.2)] (A.expansion w.2) := by
    have e : w=(1,L) := by simpa using hw
    rw [e]
    exact A.exact L (faceWord_nodup _) top
  have validLow (w : ℤ × List (Fin n)) (hw : w∈delete [(1,L)]) :
      SameClass (circuitWord (realSpanRules C)) [(1,w.2)] (A.expansion w.2) := by
    rw [lone] at hw
    obtain ⟨wn,_,_,wf⟩ := each w hw
    exact A.exact w.2 wn (T.independent _ wf)
  have compare := nbc_expansion_commutes (realSpanRules C) (realSpanRules_self C)
    (no_loops_real C ℓ norm) [(1,L)] A.expansion validTop validLow all nd bases leftCover rightCover J gIn
  rw [topExp,lone,signed_delete_eval,signed_expand_eval] at compare
  have left := words_over_faces (relativeFaces (realNBCFaces C) (spanBoundary C Y)) (j+1)
    (A.expansion L) (presentNBC C T Y (j+1) A F)
    (fun V => coefficient (deleteWord 1 V) J)
  rw [left] at compare
  let keep (t : ℤ × List (Fin n)) := decide (¬spanBoundary C Y t.2.toFinset)
  let l (V : List (Fin n)) := expansionMatrix A.expansion J V
  have removed (t : ℤ × List (Fin n)) (h : t∈D) (off : keep t=false) : l t.2=0 := by
    apply coefficient_zero_outside
    intro w hw eq
    have tu := each t h
    have same := (A.terms t.2 tu.1 (T.independent _ tu.2.2.2) w hw).2.2.2.2
    rw [eq,faceWord_set] at same
    have bySpan : spanBoundary C Y t.2.toFinset := by
      by_contra no
      simp [keep,no] at off
    exact G.property.2.2 (same.symm ▸ bySpan)
  have re := evaluate_filter_zero l removed
  rw [← re] at compare
  have cover (t : ℤ × List (Fin n)) (h : t∈D.filter keep) :
      ∃ U : Fan j, faceWord U.val=t.2 := by
    obtain ⟨td,hk⟩ := List.mem_filter.mp h
    obtain ⟨tn,ts,len,face⟩ := each t td
    exact ⟨⟨t.2.toFinset,(List.toFinset_card_of_nodup tn).trans len,face,of_decide_eq_true hk⟩,
      canonical_word t.2 ts⟩
  rw [words_over_faces (relativeFaces T.face (spanBoundary C Y)) j (D.filter keep) cover l] at compare
  have retained (U : Fan j) : coefficient (D.filter keep) (faceWord U.val)=coefficient D (faceWord U.val) := by
    change evaluate (D.filter keep) (fun V => if V=faceWord U.val then 1 else 0)=
      evaluate D (fun V => if V=faceWord U.val then 1 else 0)
    apply evaluate_filter_zero
    intro t _ h
    by_cases eq : t.2=faceWord U.val
    · rw [keep,eq,faceWord_set,decide_eq_true U.property.2.2] at h
      contradiction
    · simp [eq]
  simp only [retained,l,deletionCoefficient,L,J,D,expansionMatrix,mul_comm] at compare ⊢
  exact compare

/-- The real annihilator-valued fan expansion is a chain map after
discarding the common boundary spans. -/
theorem realAnnExpansion_commutes (ℓ : Coord →ₗ[ℝ] ℝ) (norm : ∀ e, ℓ (C e)=1)
    (i j : ℕ) (f : ∀ F : Fan (j+1), columnAnnForms C F.val i) :
    deleteAnnForms C (realNBCFaces C) (spanBoundary C Y) i j
      (realAnnExpansion C T Y i (j+1) A f)=
    realAnnExpansion C T Y i j A (deleteAnnForms C T.face (spanBoundary C Y) i j f) := by
  classical
  letI := finiteFaces (relativeFaces T.face (spanBoundary C Y)) (j+1)
  letI := finiteFaces (relativeFaces T.face (spanBoundary C Y)) j
  letI := finiteFaces (relativeFaces (realNBCFaces C) (spanBoundary C Y)) (j+1)
  funext G
  apply Subtype.ext
  funext w
  rw [deleteAnnForms_formula]
  simp only [realAnnExpansion,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    deleteAnnForms_formula,Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (NBC (j+1)))) (t := (Finset.univ : Finset (Fan (j+1)))),
    Finset.sum_comm (s := (Finset.univ : Finset (Fan j))) (t := (Finset.univ : Finset (Fan (j+1))))]
  apply Finset.sum_congr rfl
  intro F _
  have e := real_relative_matrix_commutes C T Y A ℓ norm j F G
  have cast : (∑ H : NBC (j+1), (deletionCoefficient H.val G.val : ℝ)*
      (expansionMatrix A.expansion (faceWord H.val) (faceWord F.val) : ℝ))=
      ∑ U : Fan j, (expansionMatrix A.expansion (faceWord G.val) (faceWord U.val) : ℝ)*
        (deletionCoefficient F.val U.val : ℝ) := by exact_mod_cast e
  simpa only [← mul_assoc,← Finset.sum_mul] using congrArg (fun t : ℝ => t*(f F).val w) cast

end Papers.RealStress
