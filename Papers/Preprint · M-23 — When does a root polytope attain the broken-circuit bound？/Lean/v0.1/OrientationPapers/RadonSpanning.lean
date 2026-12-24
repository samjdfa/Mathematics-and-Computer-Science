import OrientationPapers.EmptyBasisExpansion

namespace Papers.ConeIndicators

open Papers.RadonSupport Papers.BrokenCircuit Papers.FaceQuotientBoundary Papers.OrientedMinors

/-- With the circuit Radon points present, every nonzero full
basis monomial expands into faces of the full-use fan. The descent
is integral and terminates by the strict normalized volume bound. -/
theorem radon_fan_spans_basis (C : Fin n → Nat → Int) (rows : List Nat)
    (section : ∀ j, C j 0=1) (noParallel : Function.Injective C)
    (radon : RadonClosed (List.finRange n) C) (T : SectionTriangulation (List.finRange n) C)
    (all : UsesAll T) (B : List (Fin n)) (nd : B.Nodup)
    (nonzero : determinant (rows.map fun k j => C j k) B≠0) :
    ∃ W : WordSum (Fin n), SameClass (circuitWord (integralSpanRules C)) [(1,B)] W ∧
      ∀ t∈W, T.face t.2 ∧ t.2.Pairwise (·<·) ∧ t.2.length=B.length := by
  classical
  let R := rows.map fun k j => C j k
  let volume (U : List (Fin n)) := (determinant R U).natAbs
  let circuits := circuitWord (integralSpanRules C)
  have go (m : Nat) : ∀ U, volume U=m → U.Nodup → determinant R U≠0 →
      ∃ W : WordSum (Fin n), SameClass circuits [(1,U)] W ∧
        ∀ t∈W, T.face t.2 ∧ t.2.Pairwise (·<·) ∧ t.2.length=U.length := by
    induction m using Nat.strongRecOn with
    | ind m smaller =>
      intro U uv uND det
      by_cases empty : EmptySimplex (List.finRange n) C U
      · have localInd : Papers.RadonSupport.Independent U C U := nonzero_det_independent C rows U uND det
        have globalInd : Papers.RadonSupport.Independent (List.finRange n) C U := by
          intro v vs vn
          apply localInd v vs
          intro k
          exact (evaluation_extend_supported U (List.finRange n) C v uND (Papers.Graph.fin_nd n) vs
            (fun j _ => Papers.Graph.fin_mem n j) k).trans (vn k)
        have full := empty_simplex_is_face (Papers.Graph.fin_nd n) radon T all U uND
          (fun j _ => Papers.Graph.fin_mem n j) globalInd empty
        let V := orderWord U
        have perm : U.Perm V := orderWord_perm U
        have nd : V.Nodup := perm.nodup_iff.mp uND
        have vFace := T.downward V U full nd (fun j h => perm.mem_iff.mpr h)
        obtain ⟨s,s0,rule⟩ := permutations_oriented (circuit := circuits) perm
        refine ⟨[(s,V)],?_ ,?_⟩
        · intro f df
          simpa [evaluate] using rule f df [] []
        · intro t ht
          obtain rfl : t=(s,V) := by simpa using ht
          exact ⟨vFace,orderWord_sorted U uND,perm.length_eq.symm⟩
      · obtain ⟨V,eq,replacements⟩ := lower_volume_expansion C rows U uND det section noParallel empty
        have sub (J : List (Fin n)) (found : ∃ t∈V, t.2=J) :
            ∃ W : WordSum (Fin n), SameClass circuits [(1,J)] W ∧
              ∀ t∈W, T.face t.2 ∧ t.2.Pairwise (·<·) ∧ t.2.length=U.length := by
          obtain ⟨t,ht,rfl⟩ := found
          obtain ⟨size,tn,det',small⟩ := replacements t ht
          obtain ⟨W,valid,covers⟩ := smaller (volume t.2) (by rwa [← uv]) t.2 rfl tn det'
          refine ⟨W,valid,?_⟩
          intro z hz
          obtain ⟨face,order,rank⟩ := covers z hz
          exact ⟨face,order,rank.trans size⟩
        let expansion (J : List (Fin n)) : WordSum (Fin n) :=
          if h : ∃ t∈V, t.2=J then (sub J h).choose else []
        have choice (t : Int × List (Fin n)) (ht : t∈V) :
            SameClass circuits [(1,t.2)] (expansion t.2) ∧
              ∀ q∈expansion t.2, T.face q.2 ∧ q.2.Pairwise (·<·) ∧ q.2.length=U.length := by
          have h : ∃ r∈V, r.2=t.2 := ⟨t,ht,rfl⟩
          simpa only [expansion,dif_pos h] using (sub t.2 h).choose_spec
        refine ⟨expandSum expansion V,?_ ,?_⟩
        · intro f df
          exact (eq f df).trans (expansion_preserves_class circuits V expansion
            (fun t ht => (choice t ht).1) f df)
        · intro t ht
          obtain ⟨a,ha,member⟩ := List.mem_flatMap.mp ht
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp member
          exact (choice a ha).2 q hq
  exact go (volume B) B rfl nd nonzero

/-- Cardinality comparison can be done directly on the integral
matrices. More columns than rows would give a nonzero integral
kernel vector by the same pivot argument used for chart walls. -/
theorem finite_matrix_count {A B : Type} [DecidableEq A] (cols : List A) (rows : List B)
    (distinct : cols.Nodup) (M : A → B → Int)
    (injective : ∀ x, (∀ j∈rows, bracket cols x (fun i => M i j)=0) → ∀ i∈cols, x i=0) :
    cols.length≤rows.length := by
  by_contra! larger
  obtain ⟨x,_,⟨i,hi,nz⟩,zero⟩ := fewer_equations_have_kernel cols rows M distinct larger
  exact nz (injective x zero i hi)

/-- If the Radon condition holds, the top fan and NBC bases have
exactly equal cardinalities. Both comparisons use the actual
integral expansion matrices, without an assumed dimension. -/
theorem radon_fan_top_count (C : Fin n → Nat → Int) (rows : List Nat) (rank : Nat)
    (section : ∀ j, C j 0=1) (noParallel : Function.Injective C)
    (radon : RadonClosed (List.finRange n) C) (T : SectionTriangulation (List.finRange n) C)
    (all : UsesAll T) (fan nbc : List (List (Fin n))) (fn : fan.Nodup) (nn : nbc.Nodup)
    (faces : ∀ U∈fan, T.face U ∧ U.Pairwise (·<·))
    (completeFan : ∀ U, T.face U → U.Pairwise (·<·) → U.length=rank → U∈fan)
    (nbcBases : ∀ U∈nbc, U.Nodup ∧ U.Pairwise (·<·) ∧ nbcWord (integralSpanRules C) U)
    (nbcRank : ∀ U∈nbc, U.length=rank ∧ determinant (rows.map fun k j => C j k) U≠0)
    (empty : ∀ j, ¬ (integralSpanRules C).spans (supportOf []) j)
    (forward : List (Fin n) → WordSum (Fin n))
    (valid : ∀ U∈fan, SameClass (circuitWord (integralSpanRules C)) [(1,U)] (forward U))
    (covered : ∀ U∈fan, ∀ t∈forward U, t.2∈nbc) : fan.length=nbc.length := by
  classical
  let cl := integralSpanRules C
  have self (s : Mask n) (j : Fin n) (hj : Selected s j) : cl.spans s j := by
    refine ⟨1,by decide,delta j 1,?_ ,evaluation_single (List.finRange n) (Papers.Graph.fin_nd n) C j
      (Papers.Graph.fin_mem n j) 1⟩
    intro a ha
    have ne : a≠j := fun eq => ha (eq.symm ▸ hj)
    simp [delta,ne]
  have forwardBound : fan.length≤nbc.length := by
    apply finite_matrix_count fan nbc fn (fun U V => expansionMatrix forward V U)
    intro x h
    apply actual_fan_expansion_injective C T ⟨0,fun e => by simp [section]⟩ fan nbc fn nn faces forward valid covered x
    intro V hV
    simpa only [bracket,Int.mul_comm] using h V hV
  have backExists (U : List (Fin n)) (hU : U∈nbc) :
      ∃ W : WordSum (Fin n), SameClass (circuitWord cl) [(1,U)] W ∧ ∀ t∈W, t.2∈fan := by
    obtain ⟨W,eq,cover⟩ := radon_fan_spans_basis C rows section noParallel radon T all U
      (nbcBases U hU).1 (nbcRank U hU).2
    refine ⟨W,eq,?_⟩
    intro t ht
    obtain ⟨h₀,h₁,h₂⟩ := cover t ht
    exact completeFan t.2 h₀ h₁ (h₂.trans (nbcRank U hU).1)
  let back (U : List (Fin n)) : WordSum (Fin n) := if h : U∈nbc then (backExists U h).choose else []
  have backValid (U : List (Fin n)) (h : U∈nbc) : SameClass (circuitWord cl) [(1,U)] (back U) := by
    simpa only [back,dif_pos h] using (backExists U h).choose_spec.1
  have backSupport (U : List (Fin n)) (h : U∈nbc) : ∀ t∈back U, t.2∈fan := by
    simpa only [back,dif_pos h] using (backExists U h).choose_spec.2
  have backwardBound : nbc.length≤fan.length := by
    apply finite_matrix_count nbc fan nn (fun U V => expansionMatrix back V U)
    intro x h
    apply nbc_independence_all_spans cl self empty nbc nn nbcBases x
    intro g df
    have e := expansionMatrix_evaluates (circuitWord cl) nbc fan fn back backValid backSupport x g df
    have zero (V : List (Fin n)) (hV : V∈fan) :
        (nbc.map fun U => expansionMatrix back V U*x U).sum*g V=0 := by
      have z : (nbc.map fun U => expansionMatrix back V U*x U).sum=0 := by
        simpa only [bracket,Int.mul_comm] using h V hV
      rw [z,Int.zero_mul]
    rw [List.map_congr_left zero] at e
    have nil (L : List (List (Fin n))) : (L.map fun _ => (0 : Int)).sum=0 := by induction L <;> simp_all
    simpa [evaluate,List.map_map,Function.comp_def,nil] using e
  exact Nat.le_antisymm forwardBound backwardBound

end Papers.ConeIndicators
