import OrientationPapers.GlobalFaceCoordinates

namespace Papers.RealStress

open Papers.ShellingCohomology
open scoped BigOperators

variable {n d : ℕ}
local notation "Coord" => Fin d → ℝ
local notation "Exponent" => Fin n → ℕ

variable (X Y : Finset (Fin n) → Prop)

noncomputable def supportCochainInclude {A B : Finset (Fin n)} (inc : A⊆B) (j : ℕ) :
    exteriorWordSpace (K := ℝ) (supportedFaces X Y B) j →ₗ[ℝ]
      exteriorWordSpace (K := ℝ) (supportedFaces X Y A) j where
  toFun f := ⟨f.val,⟨f.property.1,fun w bad => f.property.2 w
    (bad.imp id (fun h fw => h ⟨fw.1,inc.trans fw.2⟩))⟩⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

noncomputable def supportChainProject {A B : Finset (Fin n)} (inc : A⊆B) (j : ℕ) :
    FaceChains (K := ℝ) (supportedFaces X Y A) j →ₗ[ℝ]
      FaceChains (K := ℝ) (supportedFaces X Y B) j where
  toFun v := v.comp (supportCochainInclude X Y inc j)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private theorem coface_of_missing_support (B : Finset (Fin n)) (j : ℕ)
    (f : exteriorWordSpace (K := ℝ) (supportedFaces X Y B) j) (w : List (Fin n))
    (missing : ¬B⊆w.toFinset) : coboundary w f.val=0 := by
  rw [coboundary_ext f.val (fun _ => 0)]
  · induction w with
    | nil => rfl
    | cons i w ih => simp [coboundary,ih]
  · intro u sub _
    apply f.property.2
    right
    intro inside
    exact missing (inside.2.trans (fun e mem => List.mem_toFinset.mpr
      (sub.subset (List.mem_toFinset.mp mem))))

theorem supportCochainInclude_comm {A B : Finset (Fin n)} (inc : A⊆B) (j : ℕ)
    (f : exteriorWordSpace (K := ℝ) (supportedFaces X Y B) j) :
    cofaceMap (supportedFaces X Y A) j (supportCochainInclude X Y inc j f)=
      supportCochainInclude X Y inc (j+1) (cofaceMap (supportedFaces X Y B) j f) := by
  classical
  apply Subtype.ext
  funext w
  change restrictTo (supportedFaces X Y A) (fun z => coboundary z f.val) w =
    restrictTo (supportedFaces X Y B) (fun z => coboundary z f.val) w
  by_cases b : supportedFaces X Y B w.toFinset
  · simp [restrictTo,b,show supportedFaces X Y A w.toFinset from ⟨b.1,inc.trans b.2⟩]
  · by_cases a : supportedFaces X Y A w.toFinset
    · have m : ¬B⊆w.toFinset := fun e => b ⟨a.1,e⟩
      rw [restrictTo,if_pos a,restrictTo,if_neg b,coface_of_missing_support X Y B j f w m]
    · simp [restrictTo,b,a]

theorem supportChainProject_comm {A B : Finset (Fin n)} (inc : A⊆B) (j : ℕ)
    (v : FaceChains (K := ℝ) (supportedFaces X Y A) (j+1)) :
    faceBoundary (supportedFaces X Y B) j (supportChainProject X Y inc (j+1) v)=
      supportChainProject X Y inc j (faceBoundary (supportedFaces X Y A) j v) := by
  ext f
  change v (supportCochainInclude X Y inc (j+1) (cofaceMap (supportedFaces X Y B) j f))=
    v (cofaceMap (supportedFaces X Y A) j (supportCochainInclude X Y inc j f))
  rw [supportCochainInclude_comm]

private def forgetExtraSupport {A B : Finset (Fin n)} (inc : A⊆B) {j : ℕ}
    (F : ExteriorFace (supportedFaces X Y B) j) : ExteriorFace (supportedFaces X Y A) j :=
  ⟨F.val,F.property.1,F.property.2.1,inc.trans F.property.2.2⟩

theorem supportChainProject_value {A B : Finset (Fin n)} (inc : A⊆B) (j : ℕ)
    (v : FaceChains (K := ℝ) (supportedFaces X Y A) j)
    (F : ExteriorFace (supportedFaces X Y B) j) :
    faceValue (supportedFaces X Y B) j F (supportChainProject X Y inc j v)=
      faceValue (supportedFaces X Y A) j (forgetExtraSupport X Y inc F) v := by
  classical
  apply congrArg v
  apply Subtype.ext
  apply exterior_coordinates_injective
  · exact (supportCochainInclude X Y inc j (cochainFaceUnit _ j F)).property
  · exact (cochainFaceUnit _ j (forgetExtraSupport X Y inc F)).property
  intro G
  by_cases good : B⊆G.val
  · let G' : ExteriorFace (supportedFaces X Y B) j :=
      ⟨G.val,G.property.1,G.property.2.1,good⟩
    have h : G'=F ↔ G=forgetExtraSupport X Y inc F :=
      ⟨fun e => Subtype.ext (congrArg Subtype.val e),
        fun e => Subtype.ext (congrArg Subtype.val e)⟩
    change (exteriorWordEquiv (K := ℝ) _ j (cochainFaceUnit _ j F)) G'=
      (exteriorWordEquiv (K := ℝ) _ j (cochainFaceUnit _ j (forgetExtraSupport X Y inc F))) G
    simp [cochainFaceUnit,h]
  · have missing : ¬supportedFaces X Y B (faceWord G.val).toFinset := by
      rw [faceWord_set]
      exact fun z => good z.2
    have zero := (cochainFaceUnit (supportedFaces X Y B) j F).property.2 (faceWord G.val) (.inr missing)
    have different : G≠forgetExtraSupport X Y inc F := by
      intro e
      apply good
      rw [e]
      exact F.property.2.2
    change (cochainFaceUnit (supportedFaces X Y B) j F).val (faceWord G.val)=
      (exteriorWordEquiv (K := ℝ) _ j (cochainFaceUnit _ j (forgetExtraSupport X Y inc F))) G
    simp [cochainFaceUnit,different,zero]

theorem supportPred_subset (a : Exponent) (e : Fin n) :
    monomialSupport (exponentPred a e)⊆monomialSupport a := by
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have pos := (Finset.mem_filter.mp hi).2
  by_cases eq : i=e
  · simp [exponentPred,eq] at pos
    omega
  · simpa [exponentPred,eq] using pos

noncomputable def globalVertical (C : Fin n → Coord) (j r s : ℕ) :
    globalTerm (d := d) X Y j (r+1) s →ₗ[ℝ] globalTerm (d := d) X Y j r (s+1) where
  toFun f := (globalFaceEquiv X Y j r (s+1)).symm
    (fun F => koszulMap C F.val r s (globalFaceEquiv X Y j (r+1) s f F))
  map_add' := by
    intro f g
    rw [← map_add]
    apply congrArg (globalFaceEquiv X Y j r (s+1)).symm
    funext F
    simp
  map_smul' := by
    intro c f
    rw [← map_smul]
    apply congrArg (globalFaceEquiv X Y j r (s+1)).symm
    funext F
    simp

@[simp] theorem globalVertical_at_face (C : Fin n → Coord) (j r s : ℕ)
    (f : globalTerm (d := d) X Y j (r+1) s) (F : ExteriorFace (relativeFaces X Y) j) :
    globalFaceEquiv X Y j r (s+1) (globalVertical X Y C j r s f) F=
      koszulMap C F.val r s (globalFaceEquiv X Y j (r+1) s f F) := by
  exact congrFun ((globalFaceEquiv X Y j r (s+1)).apply_symm_apply _) F

theorem globalVertical_square (C : Fin n → Coord) (j r s : ℕ)
    (f : globalTerm (d := d) X Y j (r+2) s) :
    globalVertical X Y C j r (s+1) (globalVertical X Y C j (r+1) s f)=0 := by
  apply (globalFaceEquiv X Y j r (s+2)).injective
  funext F
  rw [globalVertical_at_face,globalVertical_at_face,map_zero]
  exact koszulMap_square C F.val r s _

theorem global_vertical_exact (C : Fin n → Coord) (j r s : ℕ)
    (ind : ∀ F, X F → FaceIndependent C F)
    (f : globalTerm (d := d) X Y j (r+1) (s+1))
    (closed : globalVertical X Y C j r (s+1) f=0) :
    ∃ g, globalVertical X Y C j (r+1) s g=f := by
  classical
  have each (F : ExteriorFace (relativeFaces X Y) j) :
      ∃ g, koszulMap C F.val (r+1) s g=globalFaceEquiv X Y j (r+1) (s+1) f F := by
    apply real_local_koszul_exact C F.val (ind F.val F.property.2.1) r s
    have e := congrFun (congrArg (globalFaceEquiv X Y j r (s+2)) closed) F
    simpa using e
  choose g e using each
  refine ⟨(globalFaceEquiv X Y j (r+2) s).symm g,(globalFaceEquiv X Y j (r+1) (s+1)).injective ?_⟩
  funext F
  rw [globalVertical_at_face,LinearEquiv.apply_symm_apply,e]

theorem global_vertical_terminal (C : Fin n → Coord) (j s : ℕ)
    (ind : ∀ F, X F → FaceIndependent C F) : Function.Surjective (globalVertical X Y C j 0 s) := by
  classical
  intro f
  have each (F : ExteriorFace (relativeFaces X Y) j) :
      ∃ g, koszulMap C F.val 0 s g=globalFaceEquiv X Y j 0 (s+1) f F :=
    real_local_koszul_terminal C F.val (ind F.val F.property.2.1) s _
  choose g e using each
  refine ⟨(globalFaceEquiv X Y j 1 s).symm g,(globalFaceEquiv X Y j 0 (s+1)).injective ?_⟩
  funext F
  rw [globalVertical_at_face,LinearEquiv.apply_symm_apply,e]

/-- In a fixed output monomial, multiplication by a deleted exterior
coordinate keeps the larger support. Thus the facewise resolution map
is the sum of the scalar projections followed by contractions. -/
theorem globalVertical_coefficient (C : Fin n → Coord) (j r s : ℕ)
    (f : globalTerm (d := d) X Y j (r+1) s) (a : Exponent) (w : List Coord) :
    (globalVertical X Y C j r s f).val a w=
      ∑ e∈monomialSupport a, supportChainProject X Y (supportPred_subset a e) j
        (f.val (exponentPred a e) (C e::w)) := by
  classical
  let A := monomialSupport a
  apply (faceValues (supportedFaces X Y A) j).injective
  funext F
  let G := supportedAsRelative X Y j F
  have hs : exponentSupport G.val a := supportedExponent X Y j F
  have feq : relativeAsSupported X Y j G hs=F := Subtype.ext rfl
  have c := congrFun (congrFun (congrArg Subtype.val (globalVertical_at_face X Y C j r s f G)) a) w
  change globalAtFace X Y j r (s+1) (globalVertical X Y C j r s f) G a w =
    koszulOn C G.val (globalAtFace X Y j (r+1) s f G) a w at c
  rw [globalAtFace,dif_pos hs,feq,koszulOn] at c
  change faceValue (supportedFaces X Y A) j F ((globalVertical X Y C j r s f).val a w)=_
  rw [c,map_sum,← Finset.sum_subset F.property.2.2 (fun e _ he => by
    have no : ¬0<a e := fun pos => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩)
    simp [no])]
  apply Finset.sum_congr rfl
  intro e he
  have hp : 0<a e := (Finset.mem_filter.mp he).2
  have allowed : exponentSupport G.val (exponentPred a e) :=
    (support_iff_monomialSupport _).mpr ((supportPred_subset a e).trans F.property.2.2)
  rw [if_pos hp,globalAtFace,dif_pos allowed,supportChainProject_value]
  rfl

theorem global_vertical_horizontal_comm (C : Fin n → Coord) (j r s : ℕ)
    (f : globalTerm (d := d) X Y (j+1) (r+1) s) :
    globalVertical X Y C j r s (globalBoundary X Y j (r+1) s f)=
      globalBoundary X Y j r (s+1) (globalVertical X Y C (j+1) r s f) := by
  apply Subtype.ext
  funext a w
  rw [globalVertical_coefficient]
  change _=boundaryLinear (supportedFaces X Y (monomialSupport a)) j
    ((globalVertical X Y C (j+1) r s f).val a w)
  rw [globalVertical_coefficient,map_sum]
  apply Finset.sum_congr rfl
  intro e _
  exact (supportChainProject_comm X Y (supportPred_subset a e) j _).symm

end Papers.RealStress
