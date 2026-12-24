import OrientationPapers.IndependentConeRefinement

namespace Papers.ConeIndicators

open Papers.RadonSupport Papers.BrokenCircuit Papers.FaceQuotientBoundary Papers.OrientedMinors

variable {n : Nat} (C : Fin n → Nat → Int)

private abbrev ground (n : Nat) := List.finRange n

theorem span_extension (U V : List (Fin n)) (un : U.Nodup) (vn : V.Nodup)
    (subset : ∀ j∈U, j∈V) (q : Nat → Int) (belongs : InRationalSpan C U q) : InRationalSpan C V q := by
  obtain ⟨d,d0,v,vs,eq⟩ := belongs
  refine ⟨d,d0,v,fun j hj => vs j (fun h => hj (subset j h)),?_⟩
  exact fun k => (evaluation_extend_supported U V C v un vn vs subset k).symm.trans (eq k)

private theorem independent_adjoin_column (U : List (Fin n)) (nd : U.Nodup)
    (ind : Papers.RadonSupport.Independent U C U) (a : Fin n) (out : ¬ InRationalSpan C U (C a)) :
    (a::U).Nodup ∧ Papers.RadonSupport.Independent (a::U) C (a::U) := by
  have fresh : a∉U := fun ha => out (span_column C U nd a ha)
  refine ⟨List.nodup_cons.mpr ⟨fresh,nd⟩,?_⟩
  intro v vs eq
  have va : v a=0 := by
    by_contra z
    exact out (circuit_span_omitted C U [] U a v z eq (fun j hj => span_column C U nd j hj))
  have tail : Supported U v := by
    intro j hj
    by_cases ja : j=a
    · simpa [ja] using va
    · exact vs j (fun h => (List.mem_cons.mp h).elim ja hj)
  have null (k : Nat) : evaluation U C v k=0 := by
    have h := eq k
    change v a*C a k+evaluation U C v k=0 at h
    simpa [va] using h
  exact ind v tail null

/-- Greedily adjoining columns outside the current span extends
any independent word to a full basis. -/
theorem full_basis_extension (S : List (Fin n)) (sn : S.Nodup)
    (ind : Papers.RadonSupport.Independent S C S) :
    ∃ B, B.Nodup ∧ Papers.RadonSupport.Independent B C B ∧
      (∀ j∈S, j∈B) ∧ ∀ j, InRationalSpan C B (C j) := by
  classical
  have grow (L S : List (Fin n)) (sn : S.Nodup) (ind : Papers.RadonSupport.Independent S C S) :
      ∃ B, B.Nodup ∧ Papers.RadonSupport.Independent B C B ∧
        (∀ j∈S, j∈B) ∧ ∀ j∈L, InRationalSpan C B (C j) := by
    induction L generalizing S with
    | nil => exact ⟨S,sn,ind,fun _ h => h,by simp⟩
    | cons a L ih =>
      by_cases span : InRationalSpan C S (C a)
      · obtain ⟨B,nd,bInd,sub,full⟩ := ih S sn ind
        refine ⟨B,nd,bInd,sub,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | tail
        · exact span_extension C S B sn nd sub _ span
        · exact full j tail
      · obtain ⟨nd,ind'⟩ := independent_adjoin_column C S sn ind a span
        obtain ⟨B,bND,bInd,sub,full⟩ := ih (a::S) nd ind'
        refine ⟨B,bND,bInd,fun j hj => sub j (List.mem_cons_of_mem _ hj),?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | tail
        · exact span_column C B bND a (sub a List.mem_cons_self)
        · exact full j tail
  obtain ⟨B,nd,bi,sub,full⟩ := grow (ground n) S sn ind
  exact ⟨B,nd,bi,sub,fun j => full j (Papers.Graph.fin_mem n j)⟩

private theorem extent_rank (B U : List (Fin n)) (bn : B.Nodup) (un : U.Nodup)
    (bInd : Papers.RadonSupport.Independent B C B) (uInd : Papers.RadonSupport.Independent U C U)
    (bSpan : ∀ j∈B, InRationalSpan C U (C j)) (uSpan : ∀ j∈U, InRationalSpan C B (C j)) :
    U.length=B.length := by
  obtain ⟨br,_,bLen,_,bd⟩ := independent_coordinate_rows B C bn bInd
  obtain ⟨ur,_,uLen,_,ud⟩ := independent_coordinate_rows U C un uInd
  have line := full_chart_rank_le C B U br un uInd uSpan bd
  have line' := full_chart_rank_le C U B ur bn bInd bSpan ud
  exact Nat.le_antisymm (bLen ▸ line) (uLen ▸ line')

/-- Closed basis-cone refinement implies refinement of every
independent subcone. Extending to a basis and then cutting by
its simplicial face are separate operations. -/
theorem refines_all_independent (T : SectionTriangulation (ground n) C)
    (basisRefinement : ∀ B : List (Fin n), B.Nodup → Papers.RadonSupport.Independent B C B →
      (∀ j, InRationalSpan C B (C j)) → ∀ q, InGeneratedCone C q B →
        ∃ F, T.face F ∧ InGeneratedCone C q F ∧ ∀ v, InGeneratedCone C v F → InGeneratedCone C v B) :
    RefinesIndependent T := by
  classical
  intro S inside ind q hp
  let U := (ground n).filter fun j => decide (j∈S)
  have uND : U.Nodup := (Papers.Graph.fin_nd n).filter _
  have same (j : Fin n) : j∈S ↔ j∈U := by simp [U,Papers.Graph.fin_mem]
  have indU : Papers.RadonSupport.Independent (ground n) C U := by
    intro v vs vn
    exact ind v (fun j hi => vs j (fun h => hi ((same j).mpr h))) vn
  have indLocal := independent_local C U uND indU
  obtain ⟨B,bND,bInd,sub,full⟩ := full_basis_extension C U uND indLocal
  obtain ⟨t,w,tp,ws,wn,we⟩ := hp
  have wu : Supported U w := fun j hj => ws j (fun h => hj ((same j).mp h))
  have qU : InGeneratedCone C q U := (local_cone_iff C U uND q).mpr ⟨t,w,tp,wu,wn,we⟩
  have qB : InGeneratedCone C q B := by
    apply (local_cone_iff C B bND q).mpr
    exact ⟨t,w,tp,fun j hj => wu j (fun h => hj (sub j h)),wn,we⟩
  obtain ⟨F,face,qF,insideB⟩ := basisRefinement B bND bInd full q qB
  obtain ⟨J,jFace,jInside,insideU⟩ := refine_supported_subcone C T F B U face bND uND bInd sub insideB q qF qU
  refine ⟨J,jFace,(local_cone_iff C J (T.distinct J jFace) q).mp jInside,?_⟩
  intro v hv
  have vU := insideU v ((local_cone_iff C J (T.distinct J jFace) v).mpr hv)
  obtain ⟨d,a,h⟩ := (local_cone_iff C U uND v).mp vU
  exact ⟨d,a,h.1,fun j hj => h.2.1 j (fun hU => hj ((same j).mpr hU)),h.2.2.1,h.2.2.2⟩

private theorem singleton_independence (section : ∀ i, C i 0=1) (j : Fin n) :
    Papers.RadonSupport.Independent (ground n) C [j] := by
  intro w ws wn i
  by_cases e : i=j
  · subst i
    have same (k : Fin n) : w k=delta j (w j) k := by
      by_cases h : k=j
      · simp [h,delta]
      · simp [delta,h,ws k (by simpa using h)]
    have zero := wn 0
    have wEq : w=delta j (w j) := funext same
    rw [wEq,evaluation_single (ground n) (Papers.Graph.fin_nd n) C j (Papers.Graph.fin_mem n j),
      section,Int.mul_one] at zero
    exact zero
  · exact ws i (by simpa using e)

/-- Refinement of the independent cones includes every generator
ray. Distinct normalized columns turn this ray into its unique
section vertex. -/
theorem refinement_uses_all (T : SectionTriangulation (ground n) C)
    (section : ∀ i, C i 0=1) (unique : Function.Injective C) (refines : RefinesIndependent T) : UsesAll T := by
  intro i hi
  have one : ([i] : List (Fin n)).Nodup := by simp
  obtain ⟨F,face,qF,within⟩ := refines [i] (fun j _ => Papers.Graph.fin_mem n j)
    (singleton_independence C section i) (C i)
    ((local_cone_iff C [i] one (C i)).mp (cone_column C [i] one i List.mem_cons_self))
  have every (j : Fin n) (hj : j∈F) : j=i := by
    have column := (local_cone_iff C F (T.distinct F face) (C j)).mp
      (cone_column C F (T.distinct F face) j hj)
    obtain ⟨a,w,ap,ws,wn,eq⟩ := (local_cone_iff C [i] one (C j)).mpr (within (C j) column)
    have scalar : w i=a := by simpa [evaluation,section] using eq 0
    apply unique
    funext k
    have prod : a*(C i k-C j k)=0 := by
      rw [Int.mul_sub]
      have h := eq k
      simp only [evaluation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at h
      rw [scalar] at h
      rw [h,Int.sub_self]
    exact (Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp prod).resolve_left (Int.ne_of_gt ap))).symm
  obtain ⟨a,w,ap,ws,wn,eq⟩ := qF
  have nonempty : F≠[] := by
    intro z
    have gone (j : Fin n) : w j=0 := ws j (by simp [z])
    have e := eq 0
    simp [evaluation,gone,section] at e
    omega
  obtain ⟨j,hj⟩ : ∃ j, j∈F := by cases F with
    | nil => exact False.elim (nonempty rfl)
    | cons j R => exact ⟨j,List.mem_cons_self⟩
  have member : i∈F := every j hj ▸ hj
  exact T.downward [i] F face one (fun j hj => (List.mem_singleton.mp hj).symm ▸ member)

/-- Top-count equality yields the full-use and Radon conditions
for the actual normalized rational section. The NBC list is the
complete degree-`d` NBC family. -/
theorem equal_top_count_radon (T : SectionTriangulation (ground n) C)
    (section : ∀ j, C j 0=1) (unique : Function.Injective C)
    (B : List (Fin n)) (bn : B.Nodup) (bInd : Papers.RadonSupport.Independent B C B)
    (full : ∀ j, InRationalSpan C B (C j))
    (fan nbc : List (List (Fin n))) (fND : fan.Nodup) (nND : nbc.Nodup)
    (count : fan.length=nbc.length)
    (faces : ∀ F∈fan, T.face F ∧ F.Pairwise (·<·) ∧ F.length=B.length)
    (allTop : ∀ F, T.face F → F.Pairwise (·<·) → F.length=B.length → F∈fan)
    (fullFaces : ∀ F∈fan, ∀ j, InRationalSpan C F (C j))
    (completeNBC : ∀ J, J.Nodup → J.Pairwise (·<·) → nbcWord (integralSpanRules C) J →
      J.length=B.length → J∈nbc)
    (expansion : List (Fin n) → WordSum (Fin n))
    (valid : ∀ F∈fan, Papers.FaceQuotientBoundary.SameClass (circuitWord (integralSpanRules C)) [(1,F)] (expansion F))
    (cover : ∀ F∈fan, ∀ t∈expansion F, t.2∈nbc) :
    UsesAll T ∧ RadonClosed (ground n) C := by
  obtain ⟨rows,rND,rLen,_,detect⟩ := independent_coordinate_rows B C bn bInd
  have positive : ∃ k, ∀ i, 0<C i k := ⟨0,fun j => by simp [section]⟩
  have refines : RefinesIndependent T := by
    apply refines_all_independent C T
    intro S sn sInd sFull q qS
    have sLen := extent_rank C B S bn sn bInd sInd (fun j _ => sFull j) (fun j _ => full j)
    have sGlobal : Papers.RadonSupport.Independent (ground n) C S := by
      intro v vs vn
      exact sInd v vs (fun k => (evaluation_extend_supported S (ground n) C v sn
        (Papers.Graph.fin_nd n) vs (fun j _ => Papers.Graph.fin_mem n j) k).trans (vn k))
    have sComb := independent_word_from_global C S sn sGlobal
    obtain ⟨W,relation,properties⟩ := sorted_nbc_expansion (integralSpanRules C) S sn sComb
    have covered (t : Int × List (Fin n)) (ht : t∈W) : t.2∈nbc := by
      obtain ⟨tn,sort,nb,span⟩ := properties t.1 t.2 (by cases t; exact ht)
      have ti := integral_independent_word C t.2 tn nb.1
      have tFull (j : Fin n) : InRationalSpan C t.2 (C j) :=
        (chart_span_iff_clearingSpan C t.2 tn _).mpr ((span j).mp ((chart_span_iff_clearingSpan C S sn _).mp (sFull j)))
      exact completeNBC t.2 tn sort nb ((extent_rank C B t.2 bn tn bInd ti
        (fun j _ => tFull j) (fun j _ => full j)))
    obtain ⟨a,a0,c,eq⟩ := equal_count_spans C T positive fan nbc fND nND count
      (fun F hF => ⟨(faces F hF).1,(faces F hF).2.1⟩) expansion valid cover S W relation covered
    obtain ⟨F,hF,qF,inS⟩ := basis_cone_fan_union C T B.length fan fND faces allTop fullFaces B rows rND
      rLen full rfl positive detect S sn sLen sInd sFull a a0 c eq q qS
    exact ⟨F,(faces F hF).1,qF,inS⟩
  exact ⟨refinement_uses_all C T section unique refines,
    radon_closed_of_refinement (Papers.Graph.fin_nd n) (fun j _ => section j) T refines⟩

end Papers.ConeIndicators
