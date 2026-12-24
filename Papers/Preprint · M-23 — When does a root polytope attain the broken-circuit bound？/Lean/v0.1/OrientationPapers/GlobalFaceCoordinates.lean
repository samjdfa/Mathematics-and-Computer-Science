import OrientationPapers.GlobalKoszulTerms

namespace Papers.RealStress

open Papers.ShellingCohomology
open scoped BigOperators

variable {n d : ℕ}
local notation "Coord" => Fin d → ℝ
local notation "Exponent" => Fin n → ℕ

noncomputable def cochainFaceUnit (Z : Finset (Fin n) → Prop) (j : ℕ)
    (F : ExteriorFace Z j) : exteriorWordSpace (K := ℝ) Z j := by
  classical
  exact (exteriorWordEquiv (K := ℝ) Z j).symm (fun G => if G=F then 1 else 0)

noncomputable def faceValue (Z : Finset (Fin n) → Prop) (j : ℕ)
    (F : ExteriorFace Z j) : FaceChains (K := ℝ) Z j →ₗ[ℝ] ℝ where
  toFun u := u (cochainFaceUnit Z j F)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

noncomputable def finiteFaces (Z : Finset (Fin n) → Prop) (j : ℕ) :
    Fintype (ExteriorFace Z j) := by
  classical
  exact Fintype.ofFinset ((Finset.univ.powersetCard j).filter Z)
    (by intro F; simp [Finset.mem_powersetCard])

noncomputable def faceValues (Z : Finset (Fin n) → Prop) (j : ℕ) :
    FaceChains (K := ℝ) Z j ≃ₗ[ℝ] (ExteriorFace Z j → ℝ) := by
  classical
  letI := finiteFaces Z j
  let E := exteriorWordEquiv (K := ℝ) Z j
  let eval (v : ExteriorFace Z j → ℝ) : FaceChains (K := ℝ) Z j :=
    { toFun := fun x => ∑ F, v F*E x F
      map_add' := by simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [map_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  have expansion (f : exteriorWordSpace (K := ℝ) Z j) :
      (∑ F, E f F • cochainFaceUnit Z j F)=f := by
    apply E.injective
    funext G
    simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,cochainFaceUnit]
    simp
  refine { toFun := fun u F => faceValue Z j F u
           invFun := eval
           left_inv := ?_
           right_inv := ?_
           map_add' := by intros; rfl
           map_smul' := by intros; rfl }
  · intro u
    ext x
    change (∑ F, u (cochainFaceUnit Z j F)*E x F)=u x
    conv_rhs => rw [← expansion x,map_sum]
    simp only [map_smul,smul_eq_mul,mul_comm]
  · intro c
    funext F
    change (∑ G, c G*E (cochainFaceUnit Z j F) G)=c F
    simp only [cochainFaceUnit,show exteriorWordEquiv (K := ℝ) Z j=E from rfl,LinearEquiv.apply_symm_apply]
    simp

theorem faceValues_cochain_eval (Z : Finset (Fin n) → Prop) (j : ℕ)
    (c : FaceChains (K := ℝ) Z j) (f : exteriorWordSpace (K := ℝ) Z j) :
    c f=(letI := finiteFaces Z j; ∑ F, faceValues Z j c F*f.val (faceWord F.val)) := by
  classical
  letI := finiteFaces Z j
  have h := congrArg (fun u => u f) ((faceValues Z j).symm_apply_apply c)
  exact h.symm

theorem support_iff_monomialSupport {F : Finset (Fin n)} (a : Exponent) :
    exponentSupport F a ↔ monomialSupport a⊆F := by
  constructor
  · intro h i hi
    by_contra outside
    have pos := (Finset.mem_filter.mp hi).2
    rw [show a i=0 from h i outside] at pos
    omega
  · intro h i outside
    by_contra positive
    exact outside (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.pos_of_ne_zero positive⟩))

variable (X Y : Finset (Fin n) → Prop) (j r s : ℕ)

local notation "Rel" => relativeFaces X Y
local notation "Supported" a => supportedFaces X Y (monomialSupport a)
local notation "Global" => globalTerm (d := d) X Y j r s

def relativeAsSupported (F : ExteriorFace Rel j) {a : Exponent} (h : exponentSupport F.val a) :
    ExteriorFace (Supported a) j :=
  ⟨F.val,F.property.1,F.property.2,(support_iff_monomialSupport a).mp h⟩

def supportedAsRelative {a : Exponent} (F : ExteriorFace (Supported a) j) : ExteriorFace Rel j :=
  ⟨F.val,F.property.1,F.property.2.1⟩

theorem supportedExponent {a : Exponent} (F : ExteriorFace (Supported a) j) : exponentSupport F.val a :=
  (support_iff_monomialSupport a).mpr F.property.2.2

noncomputable def globalAtFace (f : Global) (F : ExteriorFace Rel j) (a : Exponent) (w : List Coord) : ℝ :=
  if h : exponentSupport F.val a then
    faceValue (Supported a) j (relativeAsSupported X Y j F h) (f.val a w)
  else 0

private theorem globalAtFace_form (f : Global) (F : ExteriorFace Rel j) (a : Exponent) :
    IsRealForm r (globalAtFace X Y j r s f F a) := by
  classical
  by_cases h : exponentSupport F.val a
  · have z := (f.property.1 a).map (faceValue (Supported a) j (relativeAsSupported X Y j F h))
    exact ⟨fun p x y q => by simpa [globalAtFace,h] using z.1 p x y q,
      fun u neq => by simpa [globalAtFace,h] using z.2.1 u neq,
      fun p q x y a b => by simpa [globalAtFace,h,smul_eq_mul] using z.2.2 p q x y a b⟩
  · simp [globalAtFace,h,IsRealForm,Alternates]

noncomputable def globalFaceMap :
    Global →ₗ[ℝ] (∀ F : ExteriorFace Rel j, koszulSpace (V := Coord) F.val r s) where
  toFun f F := ⟨globalAtFace X Y j r s f F,by
    refine ⟨globalAtFace_form X Y j r s f F,?_⟩
    intro a illegal
    funext w
    by_cases h : exponentSupport F.val a
    · rw [globalAtFace,dif_pos h,f.property.2 a (fun e => illegal ⟨e,h⟩)]
      exact map_zero _
    · simp [globalAtFace,h]⟩
  map_add' := by
    classical
    intro f g
    funext F
    apply Subtype.ext
    funext a w
    by_cases h : exponentSupport F.val a <;> simp [globalAtFace,h]
  map_smul' := by
    classical
    intro c f
    funext F
    apply Subtype.ext
    funext a w
    by_cases h : exponentSupport F.val a <;> simp [globalAtFace,h]

/-- Reassemble an exterior-valued chain face by face. In a fixed
monomial component only faces containing the monomial support enter. -/
noncomputable def globalFromFaces (f : ∀ F : ExteriorFace Rel j, koszulSpace (V := Coord) F.val r s)
    (a : Exponent) (w : List Coord) : FaceChains (K := ℝ) (Supported a) j :=
  (faceValues (Supported a) j).symm (fun F => (f (supportedAsRelative X Y j F)).val a w)

private theorem globalFromFaces_mem (f : ∀ F : ExteriorFace Rel j, koszulSpace (V := Coord) F.val r s) :
    globalFromFaces X Y j r s f∈Global := by
  refine ⟨?_ ,?_⟩
  · intro a
    have vector :
        IsVectorForm r (fun (w : List Coord) (F : ExteriorFace (Supported a) j) =>
          (f (supportedAsRelative X Y j F)).val a w) := by
      refine ⟨?_ ,?_ ,?_⟩
      · intro p u v q
        funext F
        exact (f (supportedAsRelative X Y j F)).property.1 a |>.1 p u v q
      · intro w len
        funext F
        exact (f (supportedAsRelative X Y j F)).property.1 a |>.2.1 w len
      · intro p q u v a' b'
        funext F
        exact (f (supportedAsRelative X Y j F)).property.1 a |>.2.2 p q u v a' b'
    exact vector.map (faceValues (Supported a) j).symm.toLinearMap
  · intro a h
    funext w
    unfold globalFromFaces
    rw [← map_zero (faceValues (Supported a) j).symm]
    apply congrArg (faceValues (Supported a) j).symm
    funext F
    have eq := (f (supportedAsRelative X Y j F)).property.2 a (fun e => h e.1)
    exact congrFun eq w

theorem globalFaceMap_bijective : Function.Bijective (globalFaceMap (d := d) X Y j r s) := by
  classical
  constructor
  · intro f g eq
    apply Subtype.ext
    funext a w
    apply (faceValues (Supported a) j).injective
    funext F
    let G := supportedAsRelative X Y j F
    have h : exponentSupport G.val a := supportedExponent X Y j F
    have actual : relativeAsSupported X Y j G h=F := Subtype.ext rfl
    have t := congrFun (congrFun (congrArg Subtype.val (congrFun eq G)) a) w
    change globalAtFace X Y j r s f G a w=globalAtFace X Y j r s g G a w at t
    simpa only [globalAtFace,dif_pos h,actual] using t
  · intro f
    refine ⟨⟨globalFromFaces X Y j r s f,globalFromFaces_mem X Y j r s f⟩,?_⟩
    funext F
    apply Subtype.ext
    funext a w
    change globalAtFace X Y j r s ⟨_,globalFromFaces_mem X Y j r s f⟩ F a w=_
    by_cases h : exponentSupport F.val a
    · rw [globalAtFace,dif_pos h,globalFromFaces]
      exact congrFun ((faceValues (Supported a) j).apply_symm_apply _) (relativeAsSupported X Y j F h)
    · rw [globalAtFace,dif_neg h,(f F).property.2 a (fun e => h e.2)]
      rfl

/-- The monomial-wise chain model is linearly equivalent to the actual
direct sum of the fixed-face homogeneous Koszul spaces. -/
noncomputable def globalFaceEquiv :
    Global ≃ₗ[ℝ] (∀ F : ExteriorFace Rel j, koszulSpace (V := Coord) F.val r s) :=
  LinearEquiv.ofBijective (globalFaceMap X Y j r s) (globalFaceMap_bijective X Y j r s)

end Papers.RealStress
