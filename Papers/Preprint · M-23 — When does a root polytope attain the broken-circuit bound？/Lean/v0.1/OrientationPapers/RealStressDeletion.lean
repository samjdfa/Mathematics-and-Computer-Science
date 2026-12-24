import OrientationPapers.RealStressExpansion
import OrientationPapers.StressDifferential

namespace Papers.RealStress

open Papers.BrokenCircuit Papers.ExteriorBoundary Papers.FaceQuotientBoundary
  Papers.ConeIndicators Papers.ShellingCohomology
open scoped BigOperators

variable {n d : ℕ}
local notation "Coord" => Fin d → ℝ

def deletionCoefficient (F G : Finset (Fin n)) : ℤ :=
  coefficient (deleteWord 1 (faceWord F)) (faceWord G)

private theorem cochainFaceUnit_value (Z : Finset (Fin n) → Prop) (j : ℕ)
    (G : ExteriorFace Z j) (U : List (Fin n)) (sorted : U.Pairwise (·<·)) :
    (cochainFaceUnit Z j G).val U=if U=faceWord G.val then 1 else 0 := by
  classical
  let E := exteriorWordEquiv (K := ℝ) Z j
  let f := cochainFaceUnit Z j G
  by_cases len : U.length=j
  · by_cases z : Z U.toFinset
    · let F : ExteriorFace Z j :=
        ⟨U.toFinset,(List.toFinset_card_of_nodup (sorted.imp fun h => ne_of_lt h)).trans len,z⟩
      have canon : faceWord F.val=U := by
        apply sorted_words_eq
        · exact orderWord_sorted _ (Finset.nodup_toList _)
        · exact sorted
        · intro a
          rw [← List.mem_toFinset,faceWord_set,List.mem_toFinset]
      have h : (E f) F=if F=G then 1 else 0 :=
        congrFun (E.apply_symm_apply (fun F => if F=G then 1 else 0)) F
      have identifies : F=G ↔ U=faceWord G.val := by
        rw [← canon]
        exact ⟨fun eq => congrArg (fun H : ExteriorFace Z j => faceWord H.val) eq,
          fun eq => Subtype.ext (by simpa only [faceWord_set] using congrArg List.toFinset eq)⟩
      change f.val (faceWord F.val)=_ at h
      rw [canon,identifies] at h
      exact h
    · have no : U≠faceWord G.val := fun e => z (by rw [e,faceWord_set]; exact G.property.2)
      simp [f.property.2 U (.inr z),no]
  · have no : U≠faceWord G.val := fun e => len (e.symm ▸ (faceWord_length G.val).trans G.property.1)
    simp [f.property.2 U (.inl len),no]

private theorem coboundary_int_cast (L : List (Fin n)) (f : List (Fin n) → ℤ) :
    coboundary L (fun B => (f B : ℝ))=(boundary L f : ℝ) := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih => simp [coboundary,boundary,ih]

theorem coface_unit_delete (Z : Finset (Fin n) → Prop) (j : ℕ)
    (G : ExteriorFace Z j) (F : ExteriorFace Z (j+1)) :
    (cofaceMap Z j (cochainFaceUnit Z j G)).val (faceWord F.val)=(deletionCoefficient F.val G.val : ℝ) := by
  classical
  let U := faceWord F.val
  let f (V : List (Fin n)) : ℤ := if V=faceWord G.val then 1 else 0
  have inside : Z U.toFinset := by simpa [U,faceWord_set] using F.property.2
  have eq : coboundary U (cochainFaceUnit Z j G).val=coboundary U (fun V => (f V : ℝ)) := by
    apply coboundary_ext
    intro V sub _
    have sorted := (orderWord_sorted F.val.toList (Finset.nodup_toList F.val)).sublist sub
    simpa [f] using cochainFaceUnit_value Z j G V sorted
  change restrictTo Z (fun L => coboundary L (cochainFaceUnit Z j G).val) U=_
  rw [restrictTo,if_pos inside,eq,coboundary_int_cast,← show evaluate (deleteWord 1 U) f=boundary U f by
    simpa using evaluate_deleteWord 1 U f]
  unfold deletionCoefficient coefficient evaluate
  apply congrArg Int.cast
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases h : a.2=faceWord G.val <;> simp [f,h]

variable (C : Fin n → Coord) (X Y : Finset (Fin n) → Prop)
local notation "Faces" j => ExteriorFace (relativeFaces X Y) j
local notation "Stroke" j i => ∀ F : Faces j, columnAnnForms C F.val i

private theorem stressConstant_read (j i : ℕ) (f : Stroke j i) (F : Faces j) (w : List Coord) :
    globalAtFace X Y j i 0 (stressFaceEquiv C X Y i j f).val F 0 w=(f F).val w := by
  have eq : globalFaceEquiv X Y j i 0 (stressFaceEquiv C X Y i j f).val F=
      localAnnConstant C F.val i (f F) :=
    congrFun ((globalFaceEquiv X Y j i 0).apply_symm_apply (fun F => localAnnConstant C F.val i (f F))) F
  have read := congrFun (congrFun (congrArg Subtype.val eq) 0) w
  change globalAtFace X Y j i 0 (stressFaceEquiv C X Y i j f).val F 0 w=_
    at read ⊢
  rw [read]
  simp [localAnnConstant,formAsConstant]

noncomputable def deleteAnnForms (i j : ℕ) : Stroke (j+1) i →ₗ[ℝ] Stroke j i :=
  (stressFaceEquiv C X Y i j).symm.toLinearMap.comp
    ((stressBoundary C X Y i j).comp (stressFaceEquiv C X Y i (j+1)).toLinearMap)

private theorem zeroMonomialSupport (n : ℕ) : monomialSupport (0 : Fin n → ℕ)=∅ := by
  ext i
  simp [monomialSupport]

/-- In the actual stress complex the coefficient of a face after
deletion is the signed sum of the unchanged forms on its cofaces.
Terms on the relative boundary are absent on both sides. -/
theorem deleteAnnForms_formula (i j : ℕ) (f : Stroke (j+1) i) (G : Faces j) (w : List Coord) :
    letI := finiteFaces (relativeFaces X Y) (j+1)
    (deleteAnnForms C X Y i j f G).val w=
      ∑ F : Faces (j+1), (deletionCoefficient F.val G.val : ℝ)*(f F).val w := by
  classical
  intro I
  let a : Fin n → ℕ := 0
  let Z := supportedFaces X Y (monomialSupport a)
  letI := finiteFaces Z (j+1)
  let x := stressFaceEquiv C X Y i (j+1) f
  let y := stressBoundary C X Y i j x
  let g := deleteAnnForms C X Y i j f
  have yEq : stressFaceEquiv C X Y i j g=y := (stressFaceEquiv C X Y i j).apply_symm_apply _
  rw [← stressConstant_read C X Y j i g G w,yEq]
  have sup (F : Finset (Fin n)) : exponentSupport F a := fun _ _ => rfl
  let G' := relativeAsSupported X Y j G (sup G.val)
  rw [globalAtFace,dif_pos (sup G.val)]
  change (faceBoundary Z j (x.val.val a w)) (cochainFaceUnit Z j G')=_
  change (x.val.val a w) (cofaceMap Z j (cochainFaceUnit Z j G'))=_
  rw [faceValues_cochain_eval]
  let forget (F : ExteriorFace Z (j+1)) : Faces (j+1) := supportedAsRelative X Y (j+1) F
  apply Finset.sum_bij (fun F _ => forget F)
  · intro F _
    exact Finset.mem_univ _
  · intro F _ H _ e
    exact Subtype.ext (congrArg Subtype.val e)
  · intro F _
    exact ⟨relativeAsSupported X Y (j+1) F (sup F.val),Finset.mem_univ _,Subtype.ext rfl⟩
  · intro F _
    have same : relativeAsSupported X Y (j+1) (forget F) (sup (forget F).val)=F := Subtype.ext rfl
    have h := stressConstant_read C X Y (j+1) i f (forget F) w
    rw [globalAtFace,dif_pos (sup (forget F).val),same] at h
    change faceValue Z (j+1) F (x.val.val a w)*
       (cofaceMap Z j (cochainFaceUnit Z j G')).val (faceWord F.val)=_
    rw [coface_unit_delete Z j G' F,h]
    exact mul_comm _ _

end Papers.RealStress
