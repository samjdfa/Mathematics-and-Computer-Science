import OrientationPapers.RealVolumeDescent
import OrientationPapers.RadonSpanning

namespace Papers.RealRadon

open Papers.BrokenCircuit Papers.ConeIndicators Papers.FaceQuotientBoundary

variable {n d : ℕ}

private noncomputable def earlierVolumes (C : Fin n → Fin d → ℝ) (U : List (Fin n)) : Finset (List (Fin n)) :=
  (shortWords n (d+1)).toFinset.filter (fun V => realBasisVolume C V<realBasisVolume C U)

private theorem earlierVolumes_strict (C : Fin n → Fin d → ℝ) (V U : List (Fin n))
    (len : V.length=d) (small : realBasisVolume C V<realBasisVolume C U) :
    (earlierVolumes C V).card<(earlierVolumes C U).card := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro W hW
    obtain ⟨present,lt⟩ := Finset.mem_filter.mp hW
    exact Finset.mem_filter.mpr ⟨present,lt.trans small⟩
  · intro eq
    have mem : V∈earlierVolumes C U :=
      Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((shortWords_spec n (d+1) V).mpr (by omega)),small⟩
    exact (lt_irrefl _)((Finset.mem_filter.mp (eq.symm ▸ mem)).2)

private theorem sort_has_same_faces (L : List (Fin n)) : (orderWord L).toFinset=L.toFinset := by
  ext e
  exact List.mem_toFinset.trans ((orderWord_perm _).mem_iff.symm.trans (List.mem_toFinset.symm))

/-- A real volume descent terminates because there are finitely many
basis words. The induction measure counts the words of smaller
volume, so no discreteness of real determinant values is needed. -/
theorem real_radon_spans_top (C : Fin n → Fin d → ℝ) (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (norm : ∀ j, ℓ (C j)=1) (distinct : Function.Injective C) (radon : CircuitPointsPresent C)
    (T : RealTriangulation C) (all : FullUse T) (B : List (Fin n)) (len : B.length=d)
    (nd : B.Nodup) (ind : FaceIndependent C B.toFinset) (det : (basisMatrix C B len).det≠0) :
    ∃ W : WordSum (Fin n), SameClass (circuitWord (realSpanRules C)) [(1,B)] W ∧
      ∀ t∈W, T.face t.2.toFinset ∧ t.2.Pairwise (·<·) ∧ t.2.length=d := by
  classical
  let cl := realSpanRules C
  let m (U : List (Fin n)) := (earlierVolumes C U).card
  have descend (k : ℕ) :
      ∀ U, m U=k → ∀ l : U.length=d, U.Nodup → FaceIndependent C U.toFinset →
        (basisMatrix C U l).det≠0 →
        ∃ W : WordSum (Fin n), SameClass (circuitWord cl) [(1,U)] W ∧
          ∀ t∈W, T.face t.2.toFinset ∧ t.2.Pairwise (·<·) ∧ t.2.length=d := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro U measure l unique base nz
      by_cases empty : EmptySimplex C U.toFinset
      · let F := orderWord U
        have fFace : T.face F.toFinset := by
          rw [sort_has_same_faces]
          exact real_empty_simplex_face radon T all U.toFinset base empty
        obtain ⟨s,_,sign⟩ := permutations_oriented (circuit := circuitWord cl) (orderWord_perm U)
        refine ⟨[(s,F)],?_ ,?_⟩
        · intro f df
          simpa [evaluate,F] using sign f df [] []
        · rintro t ht
          obtain rfl := List.mem_singleton.mp ht
          exact ⟨fFace,orderWord_sorted _ unique,(orderWord_perm U).length_eq.symm.trans l⟩
      · obtain ⟨p,w,wn,we,notIn⟩ : ∃ (p : Fin n) (w : Fin n → ℝ),
            NonnegativeOn U.toFinset w ∧ combination C w=C p ∧ p∉U := by
          by_contra! no
          apply empty
          rintro p ⟨w,wp,we⟩
          exact List.mem_toFinset.mpr (no p w wp we)
        obtain ⟨steps,exp,decreases⟩ := real_insert_expansion C ℓ norm distinct U l unique base nz p notIn w wn we
        have each (J : List (Fin n)) (mem : ∃ z∈steps, z.2=J) :
            ∃ W : WordSum (Fin n), SameClass (circuitWord cl) [(1,J)] W ∧
              ∀ t∈W, T.face t.2.toFinset ∧ t.2.Pairwise (·<·) ∧ t.2.length=d := by
          obtain ⟨z,hz,rfl⟩ := mem
          obtain ⟨nd',ind',len',det',vol⟩ := decreases z hz
          have smaller : m z.2<k := by
            rw [← measure]
            exact earlierVolumes_strict C z.2 U len' vol
          exact ih _ smaller z.2 rfl len' nd' ind' det'
        let expansion (J : List (Fin n)) : WordSum (Fin n) :=
          if h : ∃ z∈steps, z.2=J then (each J h).choose else []
        have valid (z : Int × List (Fin n)) (hz : z∈steps) :
            SameClass (circuitWord cl) [(1,z.2)] (expansion z.2) ∧
              ∀ t∈expansion z.2, T.face t.2.toFinset ∧ t.2.Pairwise (·<·) ∧ t.2.length=d := by
          have mem : ∃ U∈steps, U.2=z.2 := ⟨z,hz,rfl⟩
          simpa only [expansion,dif_pos mem] using (each z.2 mem).choose_spec
        refine ⟨expandSum expansion steps,?_ ,?_⟩
        · intro f df
          exact (exp f df).trans (expansion_preserves_class _ steps expansion
            (fun z hz => (valid z hz).1) f df)
        · rintro t ht
          obtain ⟨z,hz,loc⟩ := List.mem_flatMap.mp ht
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp loc
          exact (valid z hz).2 a ha
  exact descend (m B) B rfl len nd ind det

/-- Under the real Radon condition the NBC basis count is bounded
by the number of maximal fan simplices. The left inverse comes
from the actual real volume descent and integer NBC flag tests. -/
theorem real_radon_nbc_le_fan (C : Fin n → Fin d → ℝ) (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (norm : ∀ j, ℓ (C j)=1) (distinct : Function.Injective C) (radon : CircuitPointsPresent C)
    (T : RealTriangulation C) (all : FullUse T) (fan nbc : List (List (Fin n)))
    (fn : fan.Nodup) (nn : nbc.Nodup)
    (completeFan : ∀ U, T.face U.toFinset → U.Pairwise (·<·) → U.length=d → U∈fan)
    (nbcBases : ∀ U∈nbc, U.Nodup ∧ U.Pairwise (·<·) ∧ nbcWord (realSpanRules C) U)
    (nbcRank : ∀ U∈nbc, ∃ l : U.length=d, (basisMatrix C U l).det≠0) :
    nbc.length≤fan.length := by
  classical
  let cl := realSpanRules C
  have empty (j : Fin n) : ¬cl.spans (supportOf []) j := by
    rintro ⟨v,vs,eq⟩
    have v0 : v=0 := by
      funext a
      by_contra ne
      have va := (mem_selectedSet _ _).mp (vs ((mem_weightSupport _ _).mpr ne))
      simp [supportOf_selected] at va
    rw [v0,map_zero] at eq
    have z := congrArg ℓ eq
    rw [map_zero,norm] at z
    norm_num at z
  have independent (U : List (Fin n)) (hU : U∈nbc) : FaceIndependent C U.toFinset := by
    have ind := nbc_independent cl (nbcBases U hU).2.2
    have supp : selectedSet (supportOf U)=U.toFinset := by ext i; simp [supportOf_selected]
    rw [← supp]
    exact (realSpanRules_independent C (supportOf U)).mp ind
  have existsExpansion (U : List (Fin n)) (hU : U∈nbc) :
      ∃ W : WordSum (Fin n), SameClass (circuitWord cl) [(1,U)] W ∧ ∀ t∈W, t.2∈fan := by
    obtain ⟨l,nz⟩ := nbcRank U hU
    obtain ⟨W,eq,cover⟩ := real_radon_spans_top C ℓ norm distinct radon T all U l
      (nbcBases U hU).1 (independent U hU) nz
    refine ⟨W,eq,?_⟩
    intro t ht
    obtain ⟨face,sorted,len⟩ := cover t ht
    exact completeFan _ face sorted len
  let expansion (U : List (Fin n)) := if h : U∈nbc then (existsExpansion U h).choose else []
  have valid (U : List (Fin n)) (h : U∈nbc) :
      SameClass (circuitWord cl) [(1,U)] (expansion U) := by
    simpa only [expansion,dif_pos h] using (existsExpansion U h).choose_spec.1
  have covers (U : List (Fin n)) (h : U∈nbc) : ∀ t∈expansion U, t.2∈fan := by
    simpa only [expansion,dif_pos h] using (existsExpansion U h).choose_spec.2
  apply finite_matrix_count nbc fan nn (fun U F => expansionMatrix expansion F U)
  intro v zero
  apply nbc_independence_all_spans cl (realSpanRules_self C) empty nbc nn nbcBases v
  intro f desc
  have eq := expansionMatrix_evaluates (circuitWord cl) nbc fan fn expansion valid covers v f desc
  have vanish (F : List (Fin n)) (hF : F∈fan) :
      (nbc.map fun U => expansionMatrix expansion F U*v U).sum*f F=0 := by
    rw [show (nbc.map fun U => expansionMatrix expansion F U*v U).sum=0 from
      by simpa [bracket,Int.mul_comm] using zero F hF,mul_zero]
  rw [List.map_congr_left vanish] at eq
  have z (L : List (List (Fin n))) : (L.map fun _ => (0 : Int)).sum=0 := by induction L <;> simp_all
  simpa [evaluate,List.map_map,Function.comp_def,z] using eq

end Papers.RealRadon
