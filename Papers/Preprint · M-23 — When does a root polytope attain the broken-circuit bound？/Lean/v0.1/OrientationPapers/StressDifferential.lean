import OrientationPapers.StressExterior

namespace Papers.StressChase

open Papers.FaceQuotientBoundary Papers.ConeIndicators Papers.BrokenCircuit

variable {n i : Nat}

private def wordTest {E : Type} [DecidableEq E] (J : List E) (V : List E) : Int :=
  if V=J then 1 else 0

private theorem coefficient_as_test {E : Type} [DecidableEq E] (T : WordSum E) (J : List E) :
    coefficient T J=evaluate T (wordTest J) := by
  unfold coefficient evaluate
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  by_cases h : t.2=J <;> simp [wordTest,h]

private theorem evaluate_append {E : Type} (U V : WordSum E) (f : List E → Int) :
    evaluate (U++V) f=evaluate U f+evaluate V f := by simp [evaluate,List.sum_append]

theorem evaluate_expandSum {E : Type} (expansion : List E → WordSum E)
    (T : WordSum E) (f : List E → Int) :
    evaluate (expandSum expansion T) f=(T.map fun t => t.1*evaluate (expansion t.2) f).sum := by
  have scale (a : Int) (X : WordSum E) :
      evaluate (X.map fun t => (a*t.1,t.2)) f=a*evaluate X f := by
    induction X with
    | nil => simp [evaluate]
    | cons t X ih =>
      simp only [evaluate,List.map_cons,List.sum_cons] at ih ⊢
      rw [← Int.mul_assoc,ih,Int.mul_add]
  induction T with
  | nil => rfl
  | cons t T ih =>
    change evaluate (((expansion t.2).map fun z => (t.1*z.1,z.2))++expandSum expansion T) f=_
    rw [evaluate_append,scale,ih]
    rfl

theorem coeff_expandSum {E : Type} [DecidableEq E] (expansion : List E → WordSum E)
    (T : WordSum E) (J : List E) :
    coefficient (expandSum expansion T) J=(T.map fun t => expansionMatrix expansion J t.2*t.1).sum := by
  rw [coefficient_as_test,evaluate_expandSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [expansionMatrix,coefficient_as_test,Int.mul_comm]

theorem deletion_subface {E : Type} (k : Int) (v : List E) (t : Int × List E)
    (hit : t∈deleteWord k v) : ∀ a∈t.2, a∈v := by
  induction v generalizing k t with
  | nil => simp [deleteWord] at hit
  | cons a v ih =>
    intro j hj
    rcases List.mem_cons.mp hit with eq | rest
    · rw [eq] at hj
      exact List.mem_cons_of_mem _ hj
    · obtain ⟨p,hp,eq⟩ := List.mem_map.mp rest
      rw [← eq] at hj
      exact (List.mem_cons.mp hj).elim (fun e => List.mem_cons.mpr (.inl e))
        (fun ht => List.mem_cons_of_mem _ (ih (-k) p hp j ht))

private theorem deletionWord_sameSupport {E : Type} (k : Int) (J : List E) (t : Int × List E)
    (ht : t∈deleteWord k J) : ∃ z : Int, (z,t.2)∈deleteWord 1 J := by
  induction J generalizing k t with
  | nil => simp [deleteWord] at ht
  | cons a J ih =>
    rcases List.mem_cons.mp ht with rfl | rhs
    · exact ⟨1,List.mem_cons_self⟩
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp rhs
      -- The two signs change in the same positions independently
      -- of the incoming coefficient.
      have changeSign (L : List E) (a b : Int) (z : Int × List E) (hz : z∈deleteWord a L) :
          ∃ c : Int, (c,z.2)∈deleteWord b L := by
        induction L generalizing a b z with
        | nil => simp [deleteWord] at hz
        | cons j L rec =>
          rcases List.mem_cons.mp hz with rfl | rest
          · exact ⟨b,List.mem_cons_self⟩
          · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp rest
            obtain ⟨c,hc⟩ := rec (-a) (-b) q hq
            exact ⟨c,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(c,q.2),hc,rfl⟩)⟩
      obtain ⟨c,hc⟩ := changeSign J (-k) (-1) v hv
      exact ⟨c,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(c,v.2),hc,rfl⟩)⟩

/-- Degree `j` contains the `j`-letter face words. It includes the
empty face when present, with the ordinary augmented convention. -/
structure FaceWords (n : Nat) where
  words : Nat → List (List (Fin n))
  distinct : ∀ j, (words j).Nodup
  deletion : ∀ j U, U∈words (j+1) → ∀ t∈deleteWord 1 U, t.2∈words j

def stressAsWords (L : List (List (Fin n))) (v : StressCoefficient i) (u : Arguments i) :
    WordSum (Fin n) := L.map fun U => ((v U).apply u,U)

def stressBoundary (L : List (List (Fin n))) (v : StressCoefficient i) (J : List (Fin n)) :
    ExteriorForm i := ExteriorForm.sum L (fun U => (v U).scale (coefficient (deleteWord 1 U) J))

theorem coefficient_delete_effect {E : Type} [DecidableEq E]
    (T : WordSum E) (J : List E) :
    coefficient (delete T) J=(T.map fun t => coefficient (deleteWord 1 t.2) J*t.1).sum := by
  rw [coefficient_as_test,evaluate_delete]
  unfold evaluate
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [coefficient_as_test,evaluate_deleteWord,Int.one_mul,Int.mul_comm]

theorem stressBoundary_apply (L : List (List (Fin n))) (v : StressCoefficient i)
    (J : List (Fin n)) (u : Arguments i) :
    (stressBoundary L v J).apply u=coefficient (delete (stressAsWords L v u)) J := by
  rw [coefficient_delete_effect]
  simp [stressBoundary,stressAsWords,ExteriorForm.scale,List.map_map,Function.comp_def]

theorem stressExpansion_apply (L : List (List (Fin n))) (expansion : List (Fin n) → WordSum (Fin n))
    (v : StressCoefficient i) (J : List (Fin n)) (u : Arguments i) :
    (stressExpansion L expansion v J).apply u=coefficient (expandSum expansion (stressAsWords L v u)) J := by
  rw [coeff_expandSum]
  simp [stressExpansion,stressAsWords,ExteriorForm.scale,List.map_map,Function.comp_def]

theorem boundary_word_coverage (F : FaceWords n) (j : Nat) (v : StressCoefficient i)
    (u : Arguments i) : ∀ t∈delete (stressAsWords (F.words (j+1)) v u), t.2∈F.words j := by
  intro t ht
  obtain ⟨p,hp,pt⟩ := List.mem_flatMap.mp ht
  obtain ⟨V,hv,rfl⟩ := List.mem_map.mp hp
  obtain ⟨k,hk⟩ := deletionWord_sameSupport _ _ t pt
  exact F.deletion j V hv (k,t.2) hk

theorem boundary_normalization (F : FaceWords n) (j : Nat) (v : StressCoefficient i)
    (u : Arguments i) (g : List (Fin n) → Int) :
    evaluate (stressAsWords (F.words j) (stressBoundary (F.words (j+1)) v) u) g =
      evaluate (delete (stressAsWords (F.words (j+1)) v u)) g := by
  rw [evaluate_coordinates _ _ (F.distinct j) (boundary_word_coverage F j v u)]
  simp only [evaluate,stressAsWords,List.map_map,Function.comp_def,stressBoundary_apply]

/-- Deleting two vertices cancels even before passing to the
circuit quotient. -/
theorem stressBoundary_squared (F : FaceWords n) (j : Nat) (v : StressCoefficient i)
    (J : List (Fin n)) (u : Arguments i) :
    (stressBoundary (F.words (j+1)) (stressBoundary (F.words (j+2)) v) J).apply u=0 := by
  rw [stressBoundary_apply,coefficient_as_test,evaluate_delete,boundary_normalization,
    evaluate_delete]
  simp [evaluate,Papers.ExteriorBoundary.boundary_squared]

/-- The ordinary deletion map sends allowed annihilator forms to
allowed forms on subfaces. -/
theorem stressBoundary_annihilates (C : Fin n → AmbientColumn) (L : List (List (Fin n)))
    (v : StressCoefficient i) (ann : ∀ U∈L, (v U).annihilates C U) (J : List (Fin n)) :
    (stressBoundary L v J).annihilates C J := by
  classical
  intro a ha u p
  simp only [stressBoundary,ExteriorForm.sum_apply,ExteriorForm.scale]
  have terms (U : List (Fin n)) (hU : U∈L) :
      coefficient (deleteWord 1 U) J*(v U).apply (replaceArgument u p (C a))=0 := by
    by_cases h : ∃ t∈deleteWord 1 U, t.2=J
    · obtain ⟨t,ht,rfl⟩ := h
      rw [ann U hU a (deletion_subface 1 U t ht a ha) u p,Int.mul_zero]
    · have zero := coefficient_zero_outside (deleteWord 1 U) J (fun t ht e => h ⟨t,ht,e⟩)
      rw [zero,Int.zero_mul]
  rw [List.map_congr_left terms]
  induction L <;> simp_all

end Papers.StressChase
