import OrientationPapers.StressDifferential

namespace Papers.StressChase

open Papers.FaceQuotientBoundary Papers.BrokenCircuit Papers.ConeIndicators Papers.RadonSupport

variable {n i : Nat}

private theorem expansion_coverage {E : Type} (X : WordSum E) (expansion : List E → WordSum E)
    (L : List (List E)) (cover : ∀ t∈X, ∀ e∈expansion t.2, e.2∈L) :
    ∀ t∈expandSum expansion X, t.2∈L := by
  intro t ht
  obtain ⟨w,hw,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  exact cover w hw r hr

private theorem expansion_normalization (F G : FaceWords n) (j : Nat)
    (expansion : List (Fin n) → WordSum (Fin n)) (v : StressCoefficient i) (u : Arguments i)
    (cover : ∀ U∈F.words j, ∀ t∈expansion U, t.2∈G.words j) (f : List (Fin n) → Int) :
    evaluate (stressAsWords (G.words j) (stressExpansion (F.words j) expansion v) u) f =
      evaluate (expandSum expansion (stressAsWords (F.words j) v u)) f := by
  have supported : ∀ t∈expandSum expansion (stressAsWords (F.words j) v u), t.2∈G.words j := by
    apply expansion_coverage
    intro t ht e he
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp ht
    exact cover A hA e he
  rw [evaluate_coordinates _ _ (G.distinct j) supported]
  simp only [evaluate,stressAsWords,List.map_map,Function.comp_def,stressExpansion_apply]

/-- Absolute commutation holds for the actual exterior-valued
operators. After evaluation on an arbitrary tuple of vectors,
uniqueness in all NBC spans identifies both compositions. -/
theorem stress_commutes_absolute (cl : SpanRules n)
    (self : ∀ s a, Selected s a → cl.spans s a) (empty : ∀ a, ¬ cl.spans (supportOf []) a)
    (F G : FaceWords n) (j : Nat) (expansion : List (Fin n) → WordSum (Fin n))
    (valid : ∀ k U, U∈F.words k → SameClass (circuitWord cl) [(1,U)] (expansion U))
    (cover : ∀ k U, U∈F.words k → ∀ t∈expansion U, t.2∈G.words k)
    (basis : ∀ U∈G.words j, U.Nodup ∧ U.Pairwise (·<·) ∧ nbcWord cl U)
    (v : StressCoefficient i) (J : List (Fin n)) (hJ : J∈G.words j) (u : Arguments i) :
    (stressBoundary (G.words (j+1)) (stressExpansion (F.words (j+1)) expansion v) J).apply u =
      (stressExpansion (F.words j) expansion (stressBoundary (F.words (j+1)) v) J).apply u := by
  let orig := stressAsWords (F.words (j+1)) v u
  let top := stressAsWords (G.words (j+1)) (stressExpansion (F.words (j+1)) expansion v) u
  let low := stressAsWords (F.words j) (stressBoundary (F.words (j+1)) v) u
  have covOrig (t : Int × List (Fin n)) (ht : t∈orig) : t.2∈F.words (j+1) := by
    obtain ⟨V,hV,rfl⟩ := List.mem_map.mp ht
    exact hV
  have covLow (t : Int × List (Fin n)) (ht : t∈low) : t.2∈F.words j := by
    obtain ⟨V,hV,rfl⟩ := List.mem_map.mp ht
    exact hV
  have relation : SameClass (circuitWord cl) (delete top) (expandSum expansion low) := by
    intro g desc
    calc
      evaluate (delete top) g = evaluate (delete (expandSum expansion orig)) g := by
        rw [evaluate_delete,evaluate_delete]
        exact expansion_normalization F G (j+1) expansion v u (cover (j+1)) _
      _ = evaluate (expandSum expansion (delete orig)) g :=
        expandSum_delete_same_class (circuitWord cl) orig expansion
          (fun t ht => valid _ _ (covOrig t ht))
          (fun t ht => valid _ _ (boundary_word_coverage F j v u t ht)) g desc
      _ = evaluate (expandSum expansion low) g := by
        rw [evaluate_expandSum,evaluate_expandSum]
        exact (boundary_normalization F j v u (fun U => evaluate (expansion U) g)).symm
  rw [stressBoundary_apply,stressExpansion_apply]
  exact all_nbc_coordinates_unique cl self empty (G.words j) (G.distinct j) basis _ _
    (boundary_word_coverage G j (stressExpansion (F.words (j+1)) expansion v) u)
    (expansion_coverage low expansion (G.words j) (fun t ht => cover j _ (covLow t ht))) relation J hJ

/-- A boundary cut is a predicate on oriented words that is closed
under subfaces. The map uses the same cut on both complexes. -/
structure BoundaryCut (n : Nat) where
  discarded : List (Fin n) → Bool
  subface : ∀ U J, discarded U=true → (∀ a∈J, a∈U) → discarded J=true

def stressProject (cut : BoundaryCut n) (v : StressCoefficient i) (J : List (Fin n)) : ExteriorForm i :=
  if cut.discarded J then ExteriorForm.zero else v J

def relativeStressBoundary (cut : BoundaryCut n) (L : List (List (Fin n)))
    (v : StressCoefficient i) (J : List (Fin n)) : ExteriorForm i :=
  stressProject cut (stressBoundary L (stressProject cut v)) J

def relativeStressExpansion (cut : BoundaryCut n) (L : List (List (Fin n)))
    (expansion : List (Fin n) → WordSum (Fin n)) (v : StressCoefficient i) (J : List (Fin n)) :
  ExteriorForm i := stressProject cut (stressExpansion L expansion (stressProject cut v)) J

private theorem boundary_projection_kept (cut : BoundaryCut n) (L : List (List (Fin n)))
    (v : StressCoefficient i) (J : List (Fin n)) (hJ : cut.discarded J=false) (u : Arguments i) :
    (stressBoundary L (stressProject cut v) J).apply u=(stressBoundary L v J).apply u := by
  classical
  simp only [stressBoundary,ExteriorForm.sum_apply,ExteriorForm.scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro U _
  by_cases drop : cut.discarded U=true
  · have gone := coefficient_zero_outside (deleteWord 1 U) J (fun t ht e => by
      have h := cut.subface U J drop (fun a ha => deletion_subface 1 U t ht a (e.symm ▸ ha))
      simp [hJ] at h)
    simp [gone]
  · simp [stressProject,drop]

private theorem expansion_projection_kept (cut : BoundaryCut n) (L : List (List (Fin n)))
    (expansion : List (Fin n) → WordSum (Fin n)) (v : StressCoefficient i)
    (preserves : ∀ U∈L, ∀ t∈expansion U, cut.discarded t.2=cut.discarded U)
    (J : List (Fin n)) (hJ : cut.discarded J=false) (u : Arguments i) :
    (stressExpansion L expansion (stressProject cut v) J).apply u=(stressExpansion L expansion v J).apply u := by
  classical
  simp only [stressExpansion,ExteriorForm.sum_apply,ExteriorForm.scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro U hU
  by_cases drop : cut.discarded U=true
  · have gone := coefficient_zero_outside (expansion U) J (fun t ht e => by
      have h := preserves U hU t ht
      simp [e,drop,hJ] at h)
    simp [expansionMatrix,gone]
  · simp [stressProject,drop]

/-- The relative map commutes with deletion, including mixed-span
boundaries. Discarded terms contribute zero to every retained face. -/
theorem stress_commutes_relative (cl : SpanRules n)
    (self : ∀ s a, Selected s a → cl.spans s a) (empty : ∀ a, ¬ cl.spans (supportOf []) a)
    (F G : FaceWords n) (j : Nat) (cut : BoundaryCut n) (expansion : List (Fin n) → WordSum (Fin n))
    (valid : ∀ k U, U∈F.words k → SameClass (circuitWord cl) [(1,U)] (expansion U))
    (cover : ∀ k U, U∈F.words k → ∀ t∈expansion U, t.2∈G.words k)
    (preserves : ∀ k U, U∈F.words k → ∀ t∈expansion U, cut.discarded t.2=cut.discarded U)
    (basis : ∀ U∈G.words j, U.Nodup ∧ U.Pairwise (·<·) ∧ nbcWord cl U)
    (v : StressCoefficient i) (J : List (Fin n)) (hJ : J∈G.words j) (u : Arguments i) :
    (relativeStressBoundary cut (G.words (j+1))
        (relativeStressExpansion cut (F.words (j+1)) expansion v) J).apply u =
      (relativeStressExpansion cut (F.words j) expansion
        (relativeStressBoundary cut (F.words (j+1)) v) J).apply u := by
  by_cases drop : cut.discarded J=true
  · simp [relativeStressBoundary,relativeStressExpansion,stressProject,drop]
  · have kept : cut.discarded J=false := Bool.eq_false_of_not_eq_true drop
    have comp (w : StressCoefficient i) (A : List (Fin n)) :
        stressProject cut (stressProject cut w) A=stressProject cut w A := by
      cases h : cut.discarded A <;> simp [stressProject,h]
    have idempotent (w : StressCoefficient i) : stressProject cut (stressProject cut w)=stressProject cut w :=
      funext (comp w)
    have abs := stress_commutes_absolute cl self empty F G j expansion valid cover basis
      (stressProject cut v) J hJ u
    simp only [relativeStressBoundary,relativeStressExpansion]
    rw [show ∀ w : StressCoefficient i, stressProject cut w J=w J by intro w; simp [stressProject,drop]]
    rw [idempotent,idempotent]
    rw [boundary_projection_kept cut _ _ J kept u,expansion_projection_kept cut _ _ _ (preserves j) J kept u]
    exact abs

end Papers.StressChase
