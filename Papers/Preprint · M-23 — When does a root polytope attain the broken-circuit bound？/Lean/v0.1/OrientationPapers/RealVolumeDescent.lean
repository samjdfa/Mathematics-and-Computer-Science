import OrientationPapers.RealBarycentricVolume
import OrientationPapers.EmptyBasisExpansion

namespace Papers.RealRadon

open Papers.BrokenCircuit Papers.FaceQuotientBoundary Papers.ConeIndicators
open scoped BigOperators

variable {n d : ℕ}

def basisMatrix (C : Fin n → Fin d → ℝ) (B : List (Fin n)) (len : B.length=d) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => C (B.get ⟨j.val,by rw [len]; exact j.isLt⟩) i

noncomputable def realBasisVolume (C : Fin n → Fin d → ℝ) (B : List (Fin n)) : ℝ :=
  if h : B.length=d then |(basisMatrix C B h).det| else 0

private theorem matrix_represented (C : Fin n → Fin d → ℝ) (B : List (Fin n))
    (len : B.length=d) (ind : B.Nodup) (p : Fin n) (x : Fin n → ℝ)
    (xs : NonnegativeOn B.toFinset x) (eq : combination C x=C p) :
    (basisMatrix C B len).mulVec (fun j => x (B.get ⟨j.val,by rw [len]; exact j.isLt⟩))=C p := by
  classical
  let b (j : Fin d) : Fin n := B.get ⟨j.val,by rw [len]; exact j.isLt⟩
  funext k
  have atK := congrFun eq k
  change (∑ j, x j • C j) k=C p k at atK
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at atK
  change (∑ j, C (b j) k*x (b j))=C p k
  rw [← atK,← Finset.sum_subset (Finset.subset_univ B.toFinset) ?_]
  · apply Finset.sum_bij (fun j _ => b j)
    · intro j _
      exact List.mem_toFinset.mpr (List.get_mem _ _)
    · intro j _ l _ h
      exact Fin.ext (congrArg Fin.val ((List.get_inj_iff ind).mp h))
    · intro j hj
      obtain ⟨l,hl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hj)
      exact ⟨⟨l.val,by rw [← len]; exact l.isLt⟩,Finset.mem_univ _,hl⟩
    · intro j _
      exact mul_comm _ _
  · intro j _ outside
    have x0 : x j=0 := by by_contra no; exact outside (xs.1 ((mem_weightSupport _ _).mpr no))
    simp [x0]

private theorem basisMatrix_replaces (C : Fin n → Fin d → ℝ) (B : List (Fin n))
    (len : B.length=d) (nd : B.Nodup) (a p : Fin n) (ha : a∈B) (v : Fin n → ℝ)
    (vs : NonnegativeOn B.toFinset v) (eq : combination C v=C p) :
    (basisMatrix C (replacementWord B a p) (by simpa [replacementWord] using len)).det =
      (basisMatrix C B len).det*v a := by
  obtain ⟨t,ht⟩ := List.mem_iff_get.mp ha
  let j : Fin d := ⟨t.val,by rw [← len]; exact t.isLt⟩
  let w (i : Fin d) := v (B.get ⟨i.val,by rw [len]; exact i.isLt⟩)
  have all := matrix_represented C B len nd p v vs eq
  have entry : basisMatrix C (replacementWord B a p) (by simpa [replacementWord] using len)=
      replaceMatrixColumn (basisMatrix C B len) j w := by
    ext k i
    by_cases e : i=j
    · subst i
      simp [basisMatrix,replacementWord,replaceMatrixColumn,ht,w,j,all]
    · have ne : B.get ⟨i.val,by rw [len]; exact i.isLt⟩≠a := by
        intro h
        have index := (List.get_inj_iff nd).mp (h.trans ht.symm)
        exact e (Fin.ext (congrArg Fin.val index))
      simp [basisMatrix,replacementWord,replaceMatrixColumn,e,ne]
  rw [entry,real_det_replaceColumn]
  simp [w,j,ht]

private theorem insert_independent {C : Fin n → Fin d → ℝ} (S : Finset (Fin n))
    (ind : FaceIndependent C S) (p a : Fin n) (missing : p∉S) (aS : a∈S)
    (w : Fin n → ℝ) (ws : NonnegativeOn S w) (eq : combination C w=C p) (wa : w a≠0) :
    FaceIndependent C (insert p (S.erase a)) := by
  intro v vs zero
  have ap : a≠p := fun h => missing (h ▸ aS)
  have va : v a=0 := by
    by_contra h
    have at := vs ((mem_weightSupport _ _).mpr h)
    exact (Finset.mem_insert.mp at).elim ap (Finset.not_mem_erase _ _)
  let u := removeWeight p v+v p • w
  have sup : weightSupport u⊆S := by
    apply (support_added _ _).trans
    exact Finset.union_subset
      ((cut_support (S.erase a) p v vs).trans (Finset.erase_subset _ _))
      ((support_scaled _ _).trans ws.1)
  have van : combination C u=0 := by
    rw [u,map_add,map_smul,eq,add_comm,← removed_combination p v,zero]
  have gone := ind u sup van
  have atA := congrFun gone a
  change removeWeight p v a+v p*w a=0 at atA
  rw [removeWeight_apply,if_neg ap,va,zero_add] at atA
  have vp := (mul_eq_zero.mp atA).resolve_right wa
  funext j
  have h := congrFun gone j
  by_cases e : j=p
  · simpa [e] using vp
  · simpa [u,Pi.add_apply,Pi.smul_apply,removeWeight_apply,e,vp] using h

private theorem real_word_replacement_support (B : List (Fin n)) (a p : Fin n)
    (missing : p∉B) (ha : a∈B) :
    (replacementWord B a p).toFinset=insert p (B.toFinset.erase a) := by
  ext i
  simp only [replacementWord,List.mem_toFinset,List.mem_map,Finset.mem_insert,Finset.mem_erase]
  constructor
  · rintro ⟨j,hj,rfl⟩
    by_cases e : j=a
    · simp [e]
    · exact .inr ⟨by simp [e],by simpa [e] using hj⟩
  · rintro (rfl | ⟨notA,iB⟩)
    · exact ⟨a,ha,by simp⟩
    · exact ⟨i,iB,by simp [notA]⟩

/-- One real basis containing an additional section point is a
signed sum of smaller real bases in the actual circuit quotient. -/
theorem real_insert_expansion (C : Fin n → Fin d → ℝ) (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (norm : ∀ j, ℓ (C j)=1) (distinct : Function.Injective C)
    (B : List (Fin n)) (len : B.length=d) (nd : B.Nodup)
    (basis : FaceIndependent C B.toFinset) (det : (basisMatrix C B len).det≠0)
    (p : Fin n) (pOut : p∉B) (v : Fin n → ℝ) (vs : NonnegativeOn B.toFinset v)
    (rep : combination C v=C p) :
    ∃ terms : WordSum (Fin n),
      SameClass (circuitWord (realSpanRules C)) [(1,B)] terms ∧
      ∀ t∈terms, t.2.Nodup ∧ FaceIndependent C t.2.toFinset ∧
        ∃ l : t.2.length=d, (basisMatrix C t.2 l).det≠0 ∧ realBasisVolume C t.2<realBasisVolume C B := by
  classical
  let cl := realSpanRules C
  let P := deleteWord (1 : Int) B
  have outside : p∉B.toFinset := fun h => pOut (List.mem_toFinset.mp h)
  obtain ⟨r,circ,hr⟩ := real_barycentric_circuit C B.toFinset basis p outside v vs rep
  have extends : ¬FaceIndependent C (p::B).toFinset := by
    intro h
    apply circ.1
    intro w ws zero
    apply h w _ zero
    intro j hj
    simp only [List.toFinset_cons]
    exact (Finset.mem_insert.mp (ws hj)).elim (fun e => Finset.mem_insert.mpr (.inl e))
      (fun hv => Finset.mem_insert_of_mem (vs.1 hv))
  have convert (t : Int × List (Fin n)) (ht : t∈P) :
      ∃ L a R, B=L++a::R ∧ t.2=L++R := deletions_split _ _ _ ht
  have stepChoice (t : {t : Int × List (Fin n) // t∈P}) :
      ∃ result : WordSum (Fin n),
        SameClass (circuitWord cl) [(t.val.1,p::t.val.2)] result ∧
        ∀ z∈result, z.2.Nodup ∧ FaceIndependent C z.2.toFinset ∧
          ∃ l : z.2.length=d, (basisMatrix C z.2 l).det≠0 ∧ realBasisVolume C z.2<realBasisVolume C B := by
    obtain ⟨L,a,R,Bform,e⟩ := convert t.val t.property
    have aB : a∈B := by simp [Bform]
    have ap : a≠p := fun eq => pOut (eq ▸ aB)
    by_cases inactive : v a=0
    · refine ⟨[],?_ ,by simp⟩
      intro f desc
      have contained : (p::t.val.2).toFinset=insert p (B.toFinset.erase a) := by
        rw [e,Bform]
        ext j
        simp only [List.toFinset_cons,List.toFinset_append,Finset.mem_insert,Finset.mem_union,Finset.mem_erase]
        have noL : a∉L := fun h => (Papers.Graph.nodup_parts (Bform ▸ nd)).2.2 a h List.mem_cons_self
        have noR : a∉R := (List.nodup_cons.mp (Papers.Graph.nodup_parts (Bform ▸ nd)).2.1).1
        by_cases e : j=a <;> simp_all
      have sup : weightSupport r⊆(p::t.val.2).toFinset := by
        rw [hr.1,contained]
        intro j hj
        exact (Finset.mem_insert.mp hj).elim (fun e => Finset.mem_insert.mpr (.inl e))
          (fun h => Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun e => (mem_weightSupport _ _).mp h (e.symm ▸ inactive),vs.1 h⟩))
      have dep : ¬FaceIndependent C (p::t.val.2).toFinset := fun ind => hr.2.1 (ind r sup hr.2.2)
      have zero := real_dependent_word C _ dep f desc
      simp [evaluate,zero]
    · let W := replacementWord B a p
      have wPerm : W.Perm (p::t.val.2) := by
        rw [e,Bform]
        exact reorder_insertion L R a p (Bform ▸ nd)
      have wND : W.Nodup := wPerm.nodup_iff.mpr (by rw [e]; exact insert_front_distinct L R a p (Bform ▸ nd) (Bform ▸ pOut))
      have indW : FaceIndependent C W.toFinset := by
        rw [real_word_replacement_support B a p pOut aB]
        exact insert_independent B.toFinset basis p a outside (List.mem_toFinset.mpr aB) v vs rep inactive
      have wl : W.length=d := by simpa [W,replacementWord] using len
      have vol := basisMatrix_replaces C B len nd a p aB v vs rep
      have wp : 0<v a := lt_of_le_of_ne (vs.2 a) (Ne.symm inactive)
      have lt := real_barycentric_coordinate_lt_one C ℓ norm distinct B.toFinset p outside v vs rep a
      have nonzeroW : (basisMatrix C W wl).det≠0 := by rw [vol]; exact mul_ne_zero det inactive
      have smaller : realBasisVolume C W<realBasisVolume C B := by
        rw [realBasisVolume,dif_pos wl,realBasisVolume,dif_pos len,vol,abs_mul,abs_of_pos wp]
        simpa using mul_lt_mul_of_pos_left lt (abs_pos.mpr det)
      obtain ⟨eps,unit,sign⟩ := permutations_oriented (circuit := circuitWord cl) wPerm.symm
      refine ⟨[(t.val.1*eps,W)],?_ ,?_⟩
      · intro f df
        have e := sign f df [] []
        simp [evaluate,e,mul_assoc]
      · rintro z hz
        obtain rfl := List.mem_singleton.mp hz
        exact ⟨wND,indW,wl,nonzeroW,smaller⟩
  let f (i : {t : Int × List (Fin n) // t∈P}) := (stepChoice i).choose
  let result := P.attach.flatMap f
  refine ⟨result,?_ ,?_⟩
  · intro F desc
    have classEq := real_dependent_boundary C (p::B) extends F desc
    have initial : F B=Papers.ExteriorBoundary.boundary B (fun w => F (p::w)) :=
      sub_eq_zero.mp classEq
    have stage := evaluate_deleteWord (1 : Int) B (fun w => F (p::w))
    have merge (U : List {t : Int × List (Fin n) // t∈P}) :
        evaluate (U.flatMap f) F=(U.map fun j => j.val.1*F (p::j.val.2)).sum := by
      induction U with
      | nil => rfl
      | cons j U ih =>
        have eq := (stepChoice j).choose_spec.1 F desc
        simp only [List.flatMap_cons,evaluate,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at ih ⊢ eq
        rw [ih,← eq]
    rw [show evaluate [(1,B)] F=F B by simp [evaluate],initial,← stage]
    simpa [result,P,evaluate,List.map_attach] using (merge P.attach).symm
  · intro z hz
    obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hz
    exact (stepChoice t).choose_spec.2 z ht

end Papers.RealRadon
