import OrientationPapers.FullChart
import OrientationPapers.RadonRefinement

namespace Papers.ConeIndicators

open Papers.RadonSupport Papers.BrokenCircuit Papers.FaceQuotientBoundary Papers.OrientedMinors

variable {n : Nat} (C : Fin n → Nat → Int)

private abbrev Labels (n : Nat) := List.finRange n

def ChartGeneric (d : Nat) (q : Nat → Int) : Prop :=
  ∀ W∈shortWords n d, ¬ InRationalSpan C W q

private theorem generic_for_smaller (d : Nat) (q : Nat → Int) (generic : ChartGeneric C d q)
    (W : List (Fin n)) (small : W.length<d) : ¬ InRationalSpan C W q :=
  generic W ((shortWords_spec n d W).mpr small)

private theorem cone_rep_generic_positive (d : Nat) (q : Nat → Int) (generic : ChartGeneric C d q)
    (U : List (Fin n)) (nd : U.Nodup) (len : U.length=d) (t : Int) (v : Fin n → Int)
    (rep : InFiber U C q t v) : ∀ j∈U, 0<v j := by
  intro j hj
  have bound := rep.2.2.1 j
  by_contra! no
  have zero : v j=0 := by omega
  have less := filter_strict hj zero
  rw [len] at less
  exact generic_for_smaller C d q generic _ less (fiber_supported_span C q U t v nd rep)

private theorem cone_in_full_span (B U : List (Fin n)) (full : ∀ j, InRationalSpan C B (C j))
    (q : Nat → Int) : InGeneratedCone C q U → InRationalSpan C B q := by
  rintro ⟨d,v,h⟩
  apply span_of_nonzero_multiple C B d (Int.ne_of_gt h.1)
  rw [← funext h.2.2.2]
  exact span_evaluation C B U (fun i _ => full i) v

theorem local_cone_iff (T : List (Fin n)) (nd : T.Nodup) (q : Nat → Int) :
    InGeneratedCone C q T ↔ PositiveCone (Labels n) C T q := by
  have equal (v : Fin n → Int) (vs : Supported T v) (k : Nat) :=
    evaluation_extend_supported T (Labels n) C v nd (Papers.Graph.fin_nd n) vs (fun i _ => Papers.Graph.fin_mem n i) k
  constructor
  · rintro ⟨d,v,h⟩
    exact ⟨d,v,h.1,h.2.1,h.2.2.1,fun k => (equal v h.2.1 k).symm.trans (h.2.2.2 k)⟩
  · rintro ⟨d,v,d0,vs,nn,eq⟩
    exact ⟨d,v,d0,vs,nn,fun k => (equal v vs k).trans (eq k)⟩

theorem independent_local (U : List (Fin n))
    (nd : U.Nodup) (ind : Papers.RadonSupport.Independent (Labels n) C U) :
    Papers.RadonSupport.Independent U C U := by
  intro v vs vn
  exact ind v vs fun k => (evaluation_extend_supported U (Labels n) C v nd
    (Papers.Graph.fin_nd n) vs (fun i _ => Papers.Graph.fin_mem n i) k).symm.trans (vn k)

private theorem generic_unique_face (T : SectionTriangulation (Labels n) C) (d : Nat)
    (U V : List (Fin n)) (uFace : T.face U) (vFace : T.face V)
    (uSorted : U.Pairwise (·<·)) (vSorted : V.Pairwise (·<·)) (uLen : U.length=d) (vLen : V.length=d)
    (q : Nat → Int) (away : ChartGeneric C d q) (uIn : InGeneratedCone C q U)
    (vIn : InGeneratedCone C q V) : U=V := by
  obtain ⟨a,x,hx⟩ := uIn
  obtain ⟨b,y,hy⟩ := vIn
  have xu := cone_rep_generic_positive C d q away U (T.distinct U uFace) uLen a x hx
  have yv := cone_rep_generic_positive C d q away V (T.distinct V vFace) vLen b y hy
  let l (i : Fin n) := b*x i
  let r (i : Fin n) := a*y i
  have support (i : Fin n) (hi : i∉U) : l i=0 := by simp [l,hx.2.1 i hi]
  have support' (i : Fin n) (hi : i∉V) : r i=0 := by simp [r,hy.2.1 i hi]
  have localEq (k : Nat) : evaluation U C l k=evaluation V C r k := by
    rw [scale_evaluation,scale_evaluation,hx.2.2.2,hy.2.2.2]
    ac_rfl
  have eq (k : Nat) : evaluation (Labels n) C l k=evaluation (Labels n) C r k := by
    rw [← evaluation_extend_supported U (Labels n) C l (T.distinct U uFace) (Papers.Graph.fin_nd n)
      support (T.inside U uFace),← evaluation_extend_supported V (Labels n) C r
      (T.distinct V vFace) (Papers.Graph.fin_nd n) support' (T.inside V vFace)]
    exact localEq k
  have equal := T.intersection U V uFace vFace l r support support'
    (fun i => Int.mul_nonneg hy.1.le (hx.2.2.1 i)) (fun i => Int.mul_nonneg hx.1.le (hy.2.2.1 i)) eq
  apply sorted_words_eq U V uSorted vSorted
  intro j
  constructor
  · intro hj
    by_contra nv
    have z := congrFun equal j
    rw [support' j nv] at z
    exact Int.ne_of_gt (Int.mul_pos hy.1 (xu j hj)) z
  · intro hj
    by_contra nu
    have z := congrFun equal j
    rw [support j nu] at z
    exact Int.ne_of_gt (Int.mul_pos hx.1 (yv j hj)) z.symm

/-- The signed geometric value on a full fan face detects the
same cone inclusion at any two generic points of that face. -/
theorem top_basis_indicator_constant (T : SectionTriangulation (Labels n) C)
    (d : Nat) (fan : List (List (Fin n))) (nd : fan.Nodup)
    (faces : ∀ F∈fan, T.face F ∧ F.Pairwise (·<·) ∧ F.length=d)
    (B : List (Fin n)) (rows : List Nat) (rND : rows.Nodup) (rLen : rows.length=d)
    (full : ∀ i, InRationalSpan C B (C i)) (bLen : B.length=d)
    (positive : ∃ k, ∀ i, 0<C i k)
    (detect : ∀ v, Supported B v → (∀ k∈rows, evaluation B C v k=0) → ∀ i, v i=0)
    (S : List (Fin n)) (sn : S.Nodup) (sLen : S.length=d) (sInd : Papers.RadonSupport.Independent S C S)
    (a : Int) (a0 : a≠0) (c : List (Fin n) → Int)
    (relation : SameClass (circuitWord (integralSpanRules C)) [(a,S)] (fan.map fun U => (c U,U)))
    (F : List (Fin n)) (fmem : F∈fan) (x y : Nat → Int)
    (offX : ChartGeneric C d x) (offY : ChartGeneric C d y)
    (insideX : InGeneratedCone C x F) (insideY : InGeneratedCone C y F) :
    InGeneratedCone C x S ↔ InGeneratedCone C y S := by
  classical
  let D := determinant (rows.map fun k j => C j k)
  have sNZ : D S≠0 := full_chart_det C B S rows rND sn (sLen.trans rLen.symm) sInd
    (fun j _ => full j) detect
  have test (q : Nat → Int) (off : ChartGeneric C d q) (inF : InGeneratedCone C q F) :
      a*chartConeValue C B rows q S=c F*orientationSign (D F) := by
    let f := chartConeValue C B rows q
    have desc : Descends (circuitWord (integralSpanRules C)) f := by
      apply chartConeValue_descends C B rows q _ _ positive detect
      · exact fun U h nd => integral_circuit_strict C U nd h
      · intro U und len sub
        apply generic_chart_fiber C B q _ U und (by rwa [bLen,← rLen]) sub
        intro L small _
        exact generic_for_smaller C d q off L (by rwa [← bLen])
    have each (U : List (Fin n)) (hu : U∈fan) : c U*f U=delta F (orientationSign (D F)) U*c U := by
      obtain ⟨hFace,hSorted,hLen⟩ := faces U hu
      have onChart : f U=orientedConeValue C rows q U := if_pos ⟨hLen.trans rLen.symm,fun j _ => full j⟩
      have factF := faces F fmem
      by_cases eq : U=F
      · subst U
        simp [onChart,orientedConeValue,inF,delta,D,Int.mul_comm]
      · have no : ¬ InGeneratedCone C q U := fun h => eq
          (generic_unique_face C T d U F hFace factF.1 hSorted factF.2.1 hLen factF.2.2 q off h inF)
        simp [onChart,orientedConeValue,no,delta,eq]
    have h := relation f desc
    simp only [evaluate,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Int.add_zero,
      List.map_map,Function.comp_def] at h
    rw [List.map_congr_left each] at h
    change a*f S=evaluation fan (fun U (_ : Nat) => c U) (delta F (orientationSign (D F))) 0 at h
    rw [evaluation_single fan nd _ F fmem,Int.mul_comm] at h
    exact h
  have both := (test x offX insideX).trans (test y offY insideY).symm
  have cancel : chartConeValue C B rows x S=chartConeValue C B rows y S := by
    have h : a*(chartConeValue C B rows x S-chartConeValue C B rows y S)=0 := by rw [Int.mul_sub,both,Int.sub_self]
    exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp h).resolve_left a0)
  have nz : orientationSign (D S)≠0 := by
    unfold orientationSign
    by_cases hp : 0<D S
    · simp [hp]
    · have hn : D S<0 := by omega
      simp [hp,hn]
  have at (q : Nat → Int) : chartConeValue C B rows q S=
      if InGeneratedCone C q S then orientationSign (D S) else 0 := by
    rw [chartConeValue,if_pos ⟨sLen.trans rLen.symm,fun i _ => full i⟩]
    rfl
  rw [at x,at y] at cancel
  constructor
  · intro yes
    by_contra no
    simpa [yes,no] using cancel
  · intro yes
    by_contra no
    simpa [yes,no] using cancel.symm

private theorem generic_seed (d : Nat) (U : List (Fin n)) (nd : U.Nodup)
    (ind : Papers.RadonSupport.Independent U C U) (length : U.length=d)
    (full : ∀ j, InRationalSpan C U (C j)) :
    ∃ q, InGeneratedCone C q U ∧ ChartGeneric C d q := by
  obtain ⟨v,vs,vp,away⟩ := generic_chart_point C U nd ind
  refine ⟨evaluation U C v,⟨1,v,by decide,vs,?_ ,by simp⟩,?_⟩
  · intro j
    by_cases h : j∈U
    · exact (vp j h).le
    · rw [vs j h]
  · intro W hW
    exact away W (by simpa only [length] using (shortWords_spec n d W).mp hW) (fun j _ => full j)

/-- The closure argument in the top-count converse. A maximal
fan cone selected by a generic point is wholly inside the given
basis cone, and those maximal cones cover the closed basis cone. -/
theorem basis_cone_fan_union (T : SectionTriangulation (Labels n) C)
    (d : Nat) (fan : List (List (Fin n))) (nd : fan.Nodup)
    (faces : ∀ F∈fan, T.face F ∧ F.Pairwise (·<·) ∧ F.length=d)
    (allTop : ∀ F, T.face F → F.Pairwise (·<·) → F.length=d → F∈fan)
    (fullFaces : ∀ F∈fan, ∀ j, InRationalSpan C F (C j))
    (B : List (Fin n)) (rows : List Nat) (rND : rows.Nodup) (rLen : rows.length=d)
    (full : ∀ i, InRationalSpan C B (C i)) (bLen : B.length=d)
    (positive : ∃ k, ∀ i, 0<C i k)
    (detect : ∀ v, Supported B v → (∀ k∈rows, evaluation B C v k=0) → ∀ i, v i=0)
    (S : List (Fin n)) (sn : S.Nodup) (sLen : S.length=d) (sInd : Papers.RadonSupport.Independent S C S)
    (fullS : ∀ j, InRationalSpan C S (C j))
    (a : Int) (a0 : a≠0) (c : List (Fin n) → Int)
    (relation : SameClass (circuitWord (integralSpanRules C)) [(a,S)] (fan.map fun U => (c U,U)))
    (q : Nat → Int) (inS : InGeneratedCone C q S) :
    ∃ F∈fan, InGeneratedCone C q F ∧ ∀ v, InGeneratedCone C v F → InGeneratedCone C v S := by
  classical
  have constant := top_basis_indicator_constant C T d fan nd faces B rows rND rLen full bLen positive
    detect S sn sLen sInd a a0 c relation
  have good (F : List (Fin n)) (hf : F∈fan) (v : Nat → Int) (generic : ChartGeneric C d v)
      (onF : InGeneratedCone C v F) (onS : InGeneratedCone C v S) :
      ∀ q, InGeneratedCone C q F → InGeneratedCone C q S := by
    intro q hq
    by_contra outside
    have qs := cone_in_full_span C S F fullS q hq
    have vs := cone_in_full_span C S F fullS v onF
    obtain ⟨m₀,m₀h⟩ := outside_cone_eventually C S sInd q v qs vs outside
    obtain ⟨m₁,m₁h⟩ := approach_avoids_all C (shortWords n d) q v generic
    let t := max m₀ m₁
    let y := chartApproach t q v
    have yF := approach_inside_cone C F q v hq onF t
    have yOff : ChartGeneric C d y := m₁h t (le_max_right _ _)
    exact m₀h t (le_max_left _ _) ((constant F hf v y generic yOff onF yF).mp onS)
  obtain ⟨q₀,base,off⟩ := generic_seed C d S sn sInd sLen fullS
  have eventual (L : List (List (Fin n))) (sub : ∀ F∈L, F∈fan) :
      ∃ m : Nat, ∀ t≥m, ∀ F∈L, InGeneratedCone C (chartApproach t q q₀) F → InGeneratedCone C q F := by
    induction L with
    | nil => exact ⟨0,by simp⟩
    | cons F L ih =>
      obtain ⟨m,hm⟩ := ih (fun U hU => sub U (List.mem_cons_of_mem _ hU))
      by_cases qF : InGeneratedCone C q F
      · exact ⟨m,fun t ht U hU => (List.mem_cons.mp hU).elim (fun e _ => e.symm ▸ qF) (hm t ht U)⟩
      · have fmem := sub F List.mem_cons_self
        have fside := (faces F fmem).1
        have fInd := independent_local C F (T.distinct F fside) (T.independent F fside)
        have qspan := cone_in_full_span C F S (fullFaces F fmem) q inS
        have q₀span := cone_in_full_span C F S (fullFaces F fmem) q₀ base
        obtain ⟨k,hk⟩ := outside_cone_eventually C F fInd q q₀ qspan q₀span qF
        refine ⟨max m k,?_⟩
        intro t ht U hU onU
        rcases List.mem_cons.mp hU with rfl | tail
        · exact False.elim (hk t ((le_max_right _ _).trans ht) onU)
        · exact hm t ((le_max_left _ _).trans ht) U tail onU
  obtain ⟨m,belongs⟩ := eventual fan (fun _ h => h)
  obtain ⟨k,offk⟩ := approach_avoids_all C (shortWords n d) q q₀ off
  let t := max m k
  let v := chartApproach t q q₀
  have vS := approach_inside_cone C S q q₀ inS base t
  have vOff : ChartGeneric C d v := offk t (le_max_right _ _)
  have vAll : PositiveCone (Labels n) C (Labels n) v := by
    obtain ⟨p,w,pp,ws,wn,eq⟩ := (local_cone_iff C S sn v).mp vS
    exact ⟨p,w,pp,fun i hi => False.elim (hi (Papers.Graph.fin_mem n i)),wn,eq⟩
  obtain ⟨U,uFace,uIn⟩ := T.covers v vAll
  let F := orderWord U
  have perm : U.Perm F := orderWord_perm U
  have sorted := orderWord_sorted U (T.distinct U uFace)
  have fDistinct := perm.nodup_iff.mp (T.distinct U uFace)
  have fFace := T.downward F U uFace fDistinct (fun i h => perm.mem_iff.mpr h)
  have fIn : InGeneratedCone C v F := by
    apply (local_cone_iff C F fDistinct v).mpr
    obtain ⟨e,w,e0,ws,n0,eq⟩ := uIn
    exact ⟨e,w,e0,fun i hi => ws i (fun h => hi (perm.mem_iff.mp h)),n0,eq⟩
  have fSpan : InRationalSpan C F v := by
    obtain ⟨e,w,we⟩ := fIn
    exact ⟨e,Int.ne_of_gt we.1,w,we.2.1,we.2.2.2⟩
  have smaller : ¬ F.length<d := fun small => generic_for_smaller C d v vOff F small fSpan
  have rank : F.length≤d := by
    rw [← rLen]
    exact full_chart_rank_le C B F rows fDistinct (independent_local C F fDistinct (T.independent F fFace))
      (fun j _ => full j) detect
  have fmem := allTop F fFace sorted (le_antisymm rank (Nat.le_of_not_gt smaller))
  exact ⟨F,fmem,belongs t (le_max_left _ _) F fmem fIn,good F fmem v vOff fIn vS⟩

end Papers.ConeIndicators
