import OrientationPapers.ExtremalRoot
import OrientationPapers.RadonRefinement

namespace Papers.ExtremalRoot

/-- Integral coordinate functionals, as supplied by the inverse of
a unimodular basis matrix. -/
structure IntegralFunctional (V : Type) where
  apply : (V → Int) → Int
  zero : apply (fun _ => 0)=0
  add : ∀ x y, apply (fun i => x i+y i)=apply x+apply y
  scale : ∀ (a : Int) (x : V → Int), apply (fun i => a*x i)=a*apply x

def Primitive (x : V → Int) : Prop :=
  ∃ f : IntegralFunctional V, f.apply x=1

def SamePositiveRay (x y : V → Int) : Prop :=
  ∃ a b : Int, 0<a ∧ 0<b ∧ ∀ i, a*x i=b*y i

theorem primitive_ray_iff_eq {x y : V → Int} (xp : Primitive x) (yp : Primitive y) :
    SamePositiveRay x y ↔ x=y := by
  constructor
  · rintro ⟨a,b,ap,bp,eq⟩
    obtain ⟨f,hf⟩ := xp
    obtain ⟨g,hg⟩ := yp
    have scaled : (fun i => a*x i)=(fun i => b*y i) := funext eq
    have first := congrArg f.apply scaled
    have last := congrArg g.apply scaled
    rw [f.scale,f.scale,hf,Int.mul_one] at first
    rw [g.scale,g.scale,hg,Int.mul_one] at last
    have fp : 0 < f.apply y := by
      by_contra hx
      have hh := Int.mul_nonpos_of_nonneg_of_nonpos bp.le (show f.apply y≤0 by omega)
      omega
    have gp : 0 < g.apply x := by
      by_contra hx
      have hh := Int.mul_nonpos_of_nonneg_of_nonpos ap.le (show g.apply x≤0 by omega)
      omega
    have ba : b≤a := by
      rw [first]
      simpa only [Int.mul_one] using
        Int.mul_le_mul_of_nonneg_left (show 1≤f.apply y by omega) bp.le
    have ab : a≤b := by
      rw [← last]
      simpa only [Int.mul_one] using
        Int.mul_le_mul_of_nonneg_left (show 1≤g.apply x by omega) ap.le
    have aa : a=b := by omega
    funext i
    have h := eq i
    rw [← aa] at h
    have z : a*(x i-y i)=0 := by rw [Int.mul_sub,h,Int.sub_self]
    exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp z).resolve_left (Int.ne_of_gt ap))
  · rintro rfl
    exact ⟨1,1,by omega,by omega,fun _ => rfl⟩

def CoordinateDual {E V : Type} (b : E → V → Int) (basis : List E)
    (label : E) (f : IntegralFunctional V) : Prop :=
  f.apply (b label)=1 ∧ ∀ j ∈ basis, j≠label → f.apply (b j)=0

private theorem evaluation_sum (f : IntegralFunctional V) (xs : List (V → Int)) :
    f.apply (CycleReduction.sumVectors xs)=(xs.map f.apply).sum := by
  induction xs with
  | nil => exact f.zero
  | cons a as ih =>
    change f.apply (fun i => a i+CycleReduction.sumVectors as i)=_
    rw [f.add,ih]
    rfl

theorem basis_sum_primitive {E V : Type} (b : E → V → Int) (basis positives : List E)
    (nd : positives.Nodup) (sub : ∀ i ∈ positives, i ∈ basis)
    (i : E) (hi : i ∈ positives) (f : IntegralFunctional V) (dual : CoordinateDual b basis i f) :
    Primitive (CycleReduction.sumVectors (positives.map b)) := by
  refine ⟨f,?_⟩
  rw [evaluation_sum,List.map_map]
  have gen (s : List E) (hn : s.Nodup) (hs : ∀ j∈s, j∈basis) (hits : i∈s) :
      (s.map (fun j => f.apply (b j))).sum=1 := by
    induction s with
    | nil => simp at hits
    | cons a as ih =>
      obtain ⟨no,nd⟩ := List.nodup_cons.mp hn
      have inTail (j : E) (hj : j∈as) := hs j (List.mem_cons_of_mem _ hj)
      rcases List.mem_cons.mp hits with rfl | other
      · have all (j : E) (hj : j∈as) : f.apply (b j)=0 :=
          dual.2 j (inTail j hj) (fun e => no (e ▸ hj))
        simp only [List.map_cons,List.sum_cons,dual.1]
        have zero (t : List E) (sub : ∀ x∈t, x∈as) :
            (t.map fun j => f.apply (b j)).sum=0 := by
          induction t with
          | nil => rfl
          | cons x t ih =>
            simp [all x (sub x List.mem_cons_self),ih (fun y hy => sub y (List.mem_cons_of_mem _ hy))]
        simp [zero as (fun _ h => h)]
      · have ne : a≠i := fun e => no (e.symm ▸ other)
        simp [dual.2 a (hs a List.mem_cons_self) ne,ih nd inTail other]
  exact gen positives nd sub hi

/-- The primitive ray criterion for a signed circuit with positive
side extended to a unimodular basis. Normalizing the rays to any
positive section does not change this test. -/
theorem circuit_ray_is_column {E V : Type} (b : E → V → Int)
    (basis positives : List E) (nd : positives.Nodup) (sub : ∀ i∈positives, i∈basis)
    (i : E) (hi : i∈positives) (f : IntegralFunctional V) (dual : CoordinateDual b basis i f)
    (primitiveCols : ∀ j, Primitive (b j)) :
    (∃ j, SamePositiveRay (CycleReduction.sumVectors (positives.map b)) (b j)) ↔
      ∃ j, CycleReduction.sumVectors (positives.map b)=b j := by
  have prim := basis_sum_primitive b basis positives nd sub i hi f dual
  exact ⟨fun ⟨j,h⟩ => ⟨j,(primitive_ray_iff_eq prim (primitiveCols j)).mp h⟩,
    fun ⟨j,h⟩ => ⟨j,(primitive_ray_iff_eq prim (primitiveCols j)).mpr h⟩⟩

end Papers.ExtremalRoot
