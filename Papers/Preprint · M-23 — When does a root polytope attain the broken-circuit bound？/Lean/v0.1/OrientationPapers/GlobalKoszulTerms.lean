import OrientationPapers.SupportedLinkExact
import OrientationPapers.IntrinsicKoszulExact

namespace Papers.RealStress

open Papers.ShellingCohomology
open scoped BigOperators

variable {n d : ℕ}
local notation "Coord" => Fin d → ℝ
local notation "Exponent" => Fin n → ℕ

def monomialSupport (a : Exponent) : Finset (Fin n) :=
  Finset.univ.filter (fun j => 0<a j)

def IsVectorForm {V : Type} [AddCommGroup V] [Module ℝ V] (r : ℕ) (f : List Coord → V) : Prop :=
  (∀ p x y q, f (p++x::y::q)+f (p++y::x::q)=0) ∧
  (∀ w, w.length≠r → f w=0) ∧
  ∀ p q x y (a b : ℝ), f (p++(a • x+b • y)::q)=a • f (p++x::q)+b • f (p++y::q)

namespace IsVectorForm

variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {r : ℕ} {f g : List Coord → V}

theorem zero : IsVectorForm (d := d) r (0 : List Coord → V) := by
  simp [IsVectorForm]

theorem add (fF : IsVectorForm r f) (gF : IsVectorForm r g) : IsVectorForm r (f+g) := by
  refine ⟨?_ ,?_ ,?_⟩
  · intro p x y q
    change (f (p++x::y::q)+g (p++x::y::q))+(f (p++y::x::q)+g (p++y::x::q))=0
    rw [add_add_add_comm,fF.1,gF.1,add_zero]
  · intro w hw
    simp [fF.2.1 w hw,gF.2.1 w hw]
  · intro p q x y a b
    simp only [Pi.add_apply,fF.2.2,gF.2.2,smul_add]
    abel

theorem scale (c : ℝ) (h : IsVectorForm r f) : IsVectorForm r (c • f) := by
  refine ⟨?_ ,?_ ,?_⟩
  · intro p x y q
    change c • f (p++x::y::q)+c • f (p++y::x::q)=0
    rw [← smul_add,h.1,smul_zero]
  · intro w hw
    simp [h.2.1 w hw]
  · intro p q x y a b
    simp only [Pi.smul_apply,h.2.2,smul_add,smul_comm c a,smul_comm c b]

theorem map (L : V →ₗ[ℝ] W) (h : IsVectorForm r f) : IsVectorForm r (fun u => L (f u)) := by
  refine ⟨?_ ,?_ ,?_⟩
  · intro p x y q
    rw [← map_add,h.1,map_zero]
  · intro u len
    rw [h.2.1 u len,map_zero]
  · intro p q x y a b
    rw [h.2.2,map_add,map_smul,map_smul]

theorem subtype {S : Submodule ℝ V} (h : IsVectorForm r f) (hf : ∀ u, f u∈S) :
    IsVectorForm r (fun u => (⟨f u,hf u⟩ : S)) := by
  refine ⟨?_ ,?_ ,?_⟩
  · intro p x y q
    exact Subtype.ext (h.1 p x y q)
  · intro w len
    exact Subtype.ext (h.2.1 w len)
  · intro p q x y a b
    exact Subtype.ext (h.2.2 p q x y a b)

end IsVectorForm

noncomputable def boundaryLinear (Z : Finset (Fin n) → Prop) (j : ℕ) :
    FaceChains (K := ℝ) Z (j+1) →ₗ[ℝ] FaceChains (K := ℝ) Z j where
  toFun := faceBoundary Z j
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

noncomputable def scalarCycles (Z : Finset (Fin n) → Prop) (j : ℕ) :
    Submodule ℝ (FaceChains (K := ℝ) Z j) :=
  match j with | 0 => ⊤ | i+1 => (boundaryLinear Z i).ker

theorem scalarCycles_iff (Z : Finset (Fin n) → Prop) (j : ℕ) (v : FaceChains (K := ℝ) Z j) :
    v∈scalarCycles Z j ↔
      (match j with | 0 => True | i+1 => faceBoundary Z i v=0) := by
  cases j <;> simp [scalarCycles,boundaryLinear]

/-- A linear choice of primitives on a cycle space, constructed by
lifting each element of a Hamel basis through the boundary. -/
noncomputable def scalarPrimitive (Z : Finset (Fin n) → Prop) (j : ℕ)
    (exact : ∀ v : scalarCycles Z j, ∃ w, faceBoundary Z j w=v.val) :
    scalarCycles Z j →ₗ[ℝ] FaceChains (K := ℝ) Z (j+1) := by
  classical
  let B := Module.Basis.ofVectorSpace ℝ (scalarCycles Z j)
  exact B.constr ℝ (fun i => (exact (B i)).choose)

theorem scalarPrimitive_exact (Z : Finset (Fin n) → Prop) (j : ℕ)
    (exact : ∀ v : scalarCycles Z j, ∃ w, faceBoundary Z j w=v.val)
    (v : scalarCycles Z j) :
    faceBoundary Z j (scalarPrimitive Z j exact v)=v.val := by
  classical
  let B := Module.Basis.ofVectorSpace ℝ (scalarCycles Z j)
  have e : (boundaryLinear Z j).comp (scalarPrimitive Z j exact)=(scalarCycles Z j).subtype := by
    apply B.ext
    intro i
    change faceBoundary Z j (scalarPrimitive Z j exact (B i))=(B i).val
    unfold scalarPrimitive
    rw [Module.Basis.constr_basis]
    exact (exact (B i)).choose_spec
  exact congrArg (fun f => f v) e

def globalTerm (X Y : Finset (Fin n) → Prop) (j r s : ℕ) :
    Submodule ℝ (∀ a : Exponent, List Coord → FaceChains (K := ℝ)
      (supportedFaces X Y (monomialSupport a)) j) where
  carrier := {f | (∀ a, IsVectorForm r (f a)) ∧ ∀ a, exponentDegree a≠s → f a=0}
  zero_mem' := ⟨fun _ => IsVectorForm.zero,fun _ _ => rfl⟩
  add_mem' := by
    intro f g h k
    exact ⟨fun a => (h.1 a).add (k.1 a),fun a ha => by
      change f a+g a=0
      rw [h.2 a ha,k.2 a ha,add_zero]⟩
  smul_mem' := by
    intro c f h
    exact ⟨fun a => (h.1 a).scale c,fun a ha => by
      change c • f a=0
      rw [h.2 a ha,smul_zero]⟩

noncomputable def globalBoundary (X Y : Finset (Fin n) → Prop) (j r s : ℕ) :
    globalTerm (d := d) X Y (j+1) r s →ₗ[ℝ] globalTerm (d := d) X Y j r s where
  toFun f := ⟨fun a w => faceBoundary (supportedFaces X Y (monomialSupport a)) j (f.val a w),by
    refine ⟨fun a => (f.property.1 a).map (boundaryLinear _ j),?_⟩
    intro a h
    rw [f.property.2 a h]
    rfl⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem globalBoundary_squared (X Y : Finset (Fin n) → Prop) (xDown : DownClosed X)
    (yDown : DownClosed Y) (j r s : ℕ) (f : globalTerm (d := d) X Y (j+2) r s) :
    globalBoundary X Y j r s (globalBoundary X Y (j+1) r s f)=0 := by
  apply Subtype.ext
  funext a w
  exact supported_faceBoundary_squared X Y (monomialSupport a) xDown yDown j (f.val a w)

/-- Coefficients in each symmetric monomial and exterior slot have
primitives below d. Taking a linear primitive on each scalar link
cycle space preserves multilinearity and its alternating signs. -/
theorem globalTerm_exact_below (X Y : Finset (Fin n) → Prop) {rank : ℕ}
    (xDown : DownClosed X) (yDown : DownClosed Y)
    (abs : LinksExactBelow (K := ℝ) X rank)
    (boundary : LinksExactBelow (K := ℝ) (boundaryWithin X Y) (rank-1))
    (j r s : ℕ) (low : j<rank) (f : globalTerm (d := d) X Y j r s)
    (cycle : match j with | 0 => True | k+1 => globalBoundary X Y k r s f=0) :
    ∃ g, globalBoundary X Y j r s g=f := by
  classical
  let Z (a : Exponent) := supportedFaces X Y (monomialSupport a)
  have scalarExact (a : Exponent) (v : scalarCycles (Z a) j) :
      ∃ w, faceBoundary (Z a) j w=v.val :=
    supported_faceChains_exact_within X Y (monomialSupport a) xDown yDown abs boundary j low v.val
      ((scalarCycles_iff (Z a) j _).mp v.property)
  have closed (a : Exponent) (w : List Coord) : f.val a w ∈ scalarCycles (Z a) j := by
    apply (scalarCycles_iff _ j _).mpr
    cases j with
    | zero => trivial
    | succ k =>
      exact congrFun (congrFun (congrArg Subtype.val cycle) a) w
  let primitive (a : Exponent) (w : List Coord) :=
    scalarPrimitive (Z a) j (scalarExact a) ⟨f.val a w,closed a w⟩
  have belongs : primitive∈globalTerm (d := d) X Y (j+1) r s := by
    refine ⟨?_ ,?_⟩
    · intro a
      exact ((f.property.1 a).subtype (closed a)).map (scalarPrimitive (Z a) j (scalarExact a))
    · intro a off
      funext w
      have e : (⟨f.val a w,closed a w⟩ : scalarCycles (Z a) j)=0 :=
        Subtype.ext (congrFun (f.property.2 a off) w)
      simp only [primitive,e,map_zero]
  refine ⟨⟨primitive,belongs⟩,Subtype.ext (funext fun a => funext fun w => ?_)⟩
  exact scalarPrimitive_exact (Z a) j (scalarExact a) ⟨f.val a w,closed a w⟩

end Papers.RealStress
