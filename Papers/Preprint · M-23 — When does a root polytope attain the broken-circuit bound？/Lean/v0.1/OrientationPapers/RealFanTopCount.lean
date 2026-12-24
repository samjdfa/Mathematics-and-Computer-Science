import OrientationPapers.RealDeterminantChart

namespace Papers.RealRadon

open Papers.BrokenCircuit Papers.ConeIndicators Papers.FaceQuotientBoundary

variable {d n : ℕ}

theorem real_private_cone_evaluation (C : Fin n → Fin d → ℝ) (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (norm : ∀ j, ℓ (C j)=1) (T : RealTriangulation C)
    (fan : List (List (Fin n))) (traits : ∀ F∈fan,
      F.Nodup ∧ F.Pairwise (·<·) ∧ F.length=d ∧ T.face F.toFinset)
    (B : List (Fin n)) (hB : B∈fan) :
    ∃ q : Fin d → ℝ, (∀ F, F.card<d → ¬InCone C F q) ∧
      Descends (circuitWord (realSpanRules C)) (realConeTest C q) ∧ realConeTest C q B≠0 ∧
      ∀ U∈fan, U≠B → realConeTest C q U=0 := by
  classical
  obtain ⟨bn,bs,bl,bf⟩ := traits B hB
  obtain ⟨q,qB,qGeneric,private⟩ := real_fan_private_point C T B.toFinset bf
  have eq : B.toFinset.card=d := (List.toFinset_card_of_nodup bn).trans bl
  have generic (F : Finset (Fin n)) (h : F.card<d) : ¬InCone C F q := by
    rintro ⟨v,vs,ve⟩
    exact qGeneric F (by rwa [eq]) ((inRealSpan_iff C F q).mp ⟨v,vs.1,ve⟩)
  have basis := T.independent B.toFinset bf
  have det := real_face_nonzero_det C B bl bn basis
  have nonzero : realConeTest C q B≠0 := by
    rw [realConeTest,if_pos ⟨bn,bl,basis,qB⟩]
    rcases lt_or_gt_of_ne det with a | a
    · simp [realOrientation,a,show ¬0<realListDet (coordinateRows C) B by linarith]
    · simp [realOrientation,a]
  refine ⟨q,generic,realConeTest_descends C ℓ norm q generic,nonzero,?_⟩
  intro F hF diff
  obtain ⟨fn,fs,fl,ff⟩ := traits F hF
  have different : F.toFinset≠B.toFinset := by
    intro e
    apply diff
    apply sorted_words_eq F B fs bs
    intro j
    exact List.mem_toFinset.symm.trans ((congrArg (fun S => j∈S) e).to_iff.trans List.mem_toFinset)
  have card : F.toFinset.card≤B.toFinset.card := by
    rw [List.toFinset_card_of_nodup fn,eq,fl]
  exact if_neg (fun h => private F.toFinset ff card different h.2.2.2)

/-- Real top fan classes are linearly independent in the actual
circuit quotient. Each coefficient is isolated by its private
generic test point. -/
theorem real_top_fan_independent (C : Fin n → Fin d → ℝ) (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (norm : ∀ j, ℓ (C j)=1) (T : RealTriangulation C)
    (fan : List (List (Fin n))) (nodup : fan.Nodup)
    (traits : ∀ F∈fan, F.Nodup ∧ F.Pairwise (·<·) ∧ F.length=d ∧ T.face F.toFinset)
    (coef : List (Fin n) → Int)
    (rel : SameClass (circuitWord (realSpanRules C)) (fan.map fun F => (coef F,F)) []) :
    ∀ F∈fan, coef F=0 := by
  classical
  intro B hB
  obtain ⟨q,_,desc,nz,private⟩ := real_private_cone_evaluation C ℓ norm T fan traits B hB
  have eq := rel (realConeTest C q) desc
  simp only [evaluate,List.map_map,Function.comp_def,List.map_nil,List.sum_nil] at eq
  have vanish (j : List (Fin n)) (hj : j∈fan) :
      coef j*realConeTest C q j=
        Papers.RadonSupport.delta B (coef B*realConeTest C q B) j := by
    by_cases same : j=B
    · simp [same,Papers.RadonSupport.delta]
    · simp [private j hj same,Papers.RadonSupport.delta,same]
  rw [List.map_congr_left vanish] at eq
  have value := Papers.RadonSupport.evaluation_single fan nodup (fun _ (_ : Nat) => (1 : Int))
    B hB (coef B*realConeTest C q B) 0
  simp [Papers.RadonSupport.evaluation] at value
  rw [value] at eq
  exact (Int.mul_eq_zero.mp eq).resolve_right nz

theorem real_fan_le_nbc (C : Fin n → Fin d → ℝ) (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (norm : ∀ j, ℓ (C j)=1) (T : RealTriangulation C)
    (fan nbc : List (List (Fin n))) (fn : fan.Nodup) (nn : nbc.Nodup)
    (traits : ∀ F∈fan, F.Nodup ∧ F.Pairwise (·<·) ∧ F.length=d ∧ T.face F.toFinset)
    (expansion : List (Fin n) → WordSum (Fin n))
    (valid : ∀ F∈fan, SameClass (circuitWord (realSpanRules C)) [(1,F)] (expansion F))
    (covers : ∀ F∈fan, ∀ U∈expansion F, U.2∈nbc) :
    fan.length≤nbc.length := by
  apply finite_matrix_count fan nbc fn (fun F U => expansionMatrix expansion U F)
  intro c null
  apply real_top_fan_independent C ℓ norm T fan fn traits c
  intro f fd
  have e := expansionMatrix_evaluates (circuitWord (realSpanRules C)) fan nbc nn expansion valid covers c f fd
  have z (U : List (Fin n)) (hU : U∈nbc) :
      (fan.map fun F => expansionMatrix expansion U F*c F).sum*f U=0 := by
    have h := null U hU
    simp only [bracket,Int.mul_comm (c _)] at h
    rw [h,mul_zero]
  rw [List.map_congr_left z] at e
  have gone (L : List (List (Fin n))) : (L.map fun _ => (0 : Int)).sum=0 := by
    induction L <;> simp_all
  simpa [evaluate,List.map_map,Function.comp_def,gone] using e

/-- Real Radon closure forces equality of the top counts. The two
inequalities come from independent private fan tests and the
finite strict-volume descent, respectively. -/
theorem real_radon_top_count (C : Fin n → Fin d → ℝ) (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (norm : ∀ j, ℓ (C j)=1) (distinct : Function.Injective C) (radon : CircuitPointsPresent C)
    (T : RealTriangulation C) (used : FullUse T)
    (fan nbc : List (List (Fin n))) (fn : fan.Nodup) (nn : nbc.Nodup)
    (traits : ∀ F∈fan, F.Nodup ∧ F.Pairwise (·<·) ∧ F.length=d ∧ T.face F.toFinset)
    (completeFan : ∀ F, T.face F.toFinset → F.Pairwise (·<·) → F.length=d → F∈fan)
    (nbcBases : ∀ U∈nbc, U.Nodup ∧ U.Pairwise (·<·) ∧ nbcWord (realSpanRules C) U)
    (nbcRank : ∀ U∈nbc, U.length=d)
    (expansion : List (Fin n) → WordSum (Fin n))
    (valid : ∀ F∈fan, SameClass (circuitWord (realSpanRules C)) [(1,F)] (expansion F))
    (covers : ∀ F∈fan, ∀ U∈expansion F, U.2∈nbc) :
    fan.length=nbc.length := by
  have nonzero (U : List (Fin n)) (h : U∈nbc) :
      ∃ l : U.length=d, (basisMatrix C U l).det≠0 := by
    let l := nbcRank U h
    have real := (realSpanRules_independent C (supportOf U)).mp
      (nbc_independent _ (nbcBases U h).2.2)
    have eq : selectedSet (supportOf U)=U.toFinset := by ext j; simp [supportOf_selected]
    rw [eq] at real
    refine ⟨l,?_⟩
    rw [← realListDet_basisMatrix C U l]
    exact real_face_nonzero_det C U l (nbcBases U h).1 real
  exact Nat.le_antisymm (real_fan_le_nbc C ℓ norm T fan nbc fn nn traits expansion valid covers)
    (real_radon_nbc_le_fan C ℓ norm distinct radon T used fan nbc fn nn completeFan nbcBases nonzero)

/-- A square top fan expansion spans the entire degree. This is
an integral linear solve after clearing denominators; the actual
cone tests are over the given real geometry. -/
theorem real_equal_top_spans (C : Fin n → Fin d → ℝ) (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (norm : ∀ j, ℓ (C j)=1) (T : RealTriangulation C)
    (fan nbc : List (List (Fin n))) (fn : fan.Nodup) (nn : nbc.Nodup)
    (count : fan.length=nbc.length)
    (traits : ∀ F∈fan, F.Nodup ∧ F.Pairwise (·<·) ∧ F.length=d ∧ T.face F.toFinset)
    (expansion : List (Fin n) → WordSum (Fin n))
    (valid : ∀ F∈fan, SameClass (circuitWord (realSpanRules C)) [(1,F)] (expansion F))
    (covers : ∀ F∈fan, ∀ U∈expansion F, U.2∈nbc) (U : List (Fin n)) (W : WordSum (Fin n))
    (expanded : SameClass (circuitWord (realSpanRules C)) [(1,U)] W) (wordCover : ∀ t∈W, t.2∈nbc) :
    ∃ d : Int, d≠0 ∧ ∃ c : List (Fin n) → Int,
      SameClass (circuitWord (realSpanRules C)) [(d,U)] (fan.map fun F => (c F,F)) := by
  let cl := realSpanRules C
  let M (F J : List (Fin n)) := expansionMatrix expansion J F
  have inj (x : List (Fin n) → Int) (xs : Papers.RadonSupport.Supported fan x)
      (zero : ∀ J∈nbc, bracket fan x (fun F => M F J)=0) : ∀ F, x F=0 := by
    have on : ∀ F∈fan, x F=0 := by
      apply real_top_fan_independent C ℓ norm T fan fn traits x
      intro g desc
      have e := expansionMatrix_evaluates (circuitWord cl) fan nbc nn expansion valid covers x g desc
      have van (J : List (Fin n)) (hJ : J∈nbc) :
          (fan.map fun F => expansionMatrix expansion J F*x F).sum*g J=0 := by
        have z := zero J hJ
        simp only [bracket,M,Int.mul_comm (x _)] at z
        rw [z,mul_zero]
      rw [List.map_congr_left van] at e
      have gone (L : List (List (Fin n))) : (L.map fun _ => (0 : Int)).sum=0 := by induction L <;> simp_all
      simpa [evaluate,List.map_map,Function.comp_def,gone] using e
    intro F
    by_cases h : F∈fan
    · exact on F h
    · exact xs F h
  obtain ⟨a,an,c,_,eq⟩ := square_chart_solve fan nbc M fn nn count inj (coefficient W)
  refine ⟨a,an,c,?_⟩
  intro g desc
  have e := expansionMatrix_evaluates (circuitWord cl) fan nbc nn expansion valid covers c g desc
  have h := evaluate_coordinates W nbc nn wordCover g
  have replacement (J : List (Fin n)) (hJ : J∈nbc) :
      (fan.map fun F => expansionMatrix expansion J F*c F).sum*g J=a*(coefficient W J*g J) := by
    have e := eq J hJ
    simp only [bracket,M,Int.mul_comm (c _)] at e
    rw [e,Int.mul_assoc]
  rw [List.map_congr_left replacement] at e
  have pull (L : List (List (Fin n))) :
      (L.map fun J => a*(coefficient W J*g J)).sum=a*(L.map fun J => coefficient W J*g J).sum := by
    induction L <;> simp_all [Int.mul_add]
  rw [pull,← h,← expanded g desc] at e
  simpa [evaluate,List.map_map,Function.comp_def,Int.mul_assoc] using e.symm

end Papers.RealRadon
