import OrientationPapers.PrimitiveCircuit

namespace Papers.ExtremalRoot

variable {V I : Type}

abbrev RationalCone (V : Type) := List (IntegralFunctional V)

def ConeInside (walls : RationalCone V) (x : V → Int) : Prop :=
  ∀ w ∈ walls, 0 ≤ w.apply x

def ConeInterior (walls : RationalCone V) (x : V → Int) : Prop :=
  ∀ w ∈ walls, 0 < w.apply x

def OffWalls (walls : RationalCone V) (x : V → Int) : Prop :=
  ∀ w ∈ walls, w.apply x≠0

def approach (t : Int) (x y : V → Int) (i : V) : Int := t*x i+y i

theorem approach_eval (w : IntegralFunctional V) (t : Int) (x y : V → Int) :
    w.apply (approach t x y)=t*w.apply x+w.apply y := by
  rw [approach,w.add,w.scale]

theorem approach_inside (walls : RationalCone V) (t : Int) (t0 : 0≤t)
    (x y : V → Int) (hx : ConeInside walls x) (hy : ConeInside walls y) :
    ConeInside walls (approach t x y) := by
  intro w hw
  rw [approach_eval]
  exact Int.add_nonneg (Int.mul_nonneg t0 (hx w hw)) (hy w hw)

theorem approach_interior (walls : RationalCone V) (t : Int) (t0 : 0≤t)
    (x y : V → Int) (hx : ConeInside walls x) (hy : ConeInterior walls y) :
    ConeInterior walls (approach t x y) := by
  intro w hw
  rw [approach_eval]
  have h := Int.mul_nonneg t0 (hx w hw)
  have k := hy w hw
  omega

private theorem finite_wall_bound (walls : RationalCone V) (y : V → Int) :
    ∃ C : Int, 0≤C ∧ ∀ w ∈ walls, -C≤w.apply y ∧ w.apply y≤C := by
  induction walls with
  | nil => exact ⟨0,le_rfl,by simp⟩
  | cons w ws ih =>
    obtain ⟨C,c0,cap⟩ := ih
    let D := C+|w.apply y|
    refine ⟨D,Int.add_nonneg c0 (abs_nonneg _),?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | ht
    · have h := le_abs_self (w.apply y)
      have l := neg_abs_le (w.apply y)
      unfold D
      omega
    · obtain ⟨h,l⟩ := cap k ht
      have sq := abs_nonneg (w.apply y)
      unfold D
      omega

theorem rational_approach (walls seed : RationalCone V) (x y : V → Int)
    (generic : OffWalls seed y) :
    ∃ t : Int, 0<t ∧ OffWalls seed (approach t x y) ∧
      ∀ w ∈ walls, w.apply x<0 → w.apply (approach t x y)<0 := by
  obtain ⟨C,c0,hC⟩ := finite_wall_bound (seed++walls) y
  let t := C+1
  have tp : 0<t := by omega
  have sign (w : IntegralFunctional V) (mem : w∈seed++walls) :
      (w.apply x<0 → w.apply (approach t x y)<0) ∧
        (0<w.apply x → 0<w.apply (approach t x y)) := by
    obtain ⟨bottom,top⟩ := hC w mem
    rw [approach_eval]
    constructor
    · intro h
      have h' : w.apply x≤-1 := by omega
      have q := Int.mul_le_mul_of_nonneg_left h' tp.le
      rw [Int.mul_neg,Int.mul_one] at q
      change t*w.apply x+w.apply y<0
      omega
    · intro h
      have h' : 1≤w.apply x := by omega
      have q := Int.mul_le_mul_of_nonneg_left h' tp.le
      rw [Int.mul_one] at q
      change 0<t*w.apply x+w.apply y
      omega
  refine ⟨t,tp,?_ ,?_⟩
  · intro w hw
    have sw := sign w (List.mem_append.mpr (Or.inl hw))
    by_cases zero : w.apply x=0
    · rw [approach_eval,zero,Int.mul_zero,Int.zero_add]
      exact generic w hw
    · rcases Int.lt_trichotomy (w.apply x) 0 with a|a|a
      · exact Int.ne_of_lt (sw.1 a)
      · exact (zero a).elim
      · exact Int.ne_of_gt (sw.2 a)
  · intro w hw
    exact (sign w (List.mem_append.mpr (Or.inr hw))).1

/-- A constant indicator on generic interior points of a cone
extends to containment of the entire closed cone when the
constant is one. This is an algebraic replacement for taking
limits from the complement of finitely many walls. -/
theorem generic_inclusion (source dest seed : RationalCone V)
    (q : V → Int) (hq : ConeInterior source q) (off : OffWalls seed q)
    (indicator : ∀ p, ConeInterior source p → OffWalls seed p → ConeInside dest p) :
    ∀ p, ConeInside source p → ConeInside dest p := by
  intro p hp w hw
  by_contra! fail
  obtain ⟨t,tp,away,negative⟩ := rational_approach dest seed p q off
  have mid := approach_interior source t tp.le p q hp hq
  exact (not_lt_of_ge (indicator (approach t p q) mid away w hw)) (negative w hw fail)

/-- The target cone is a union of the fan's closed maximal cones
selected by its generic indicator. This proves both containments
with one finite perturbation argument. -/
theorem generic_fan_union (faces : List I) (shape : I → RationalCone V)
    (target seed : RationalCone V) (selected : I → Prop)
    (targetGeneric : ∃ q, ConeInside target q ∧ OffWalls seed q)
    (privatePoint : ∀ F ∈ faces, ∃ q, ConeInterior (shape F) q ∧ OffWalls seed q)
    (faceValue : ∀ F ∈ faces, ∀ q, ConeInterior (shape F) q → OffWalls seed q →
      (ConeInside target q ↔ selected F))
    (covers : ∀ q, ConeInside target q → OffWalls seed q →
      ∃ F ∈ faces, ConeInterior (shape F) q) :
    ∀ p, ConeInside target p ↔ ∃ F ∈ faces, selected F ∧ ConeInside (shape F) p := by
  classical
  intro p
  constructor
  · intro inside
    by_contra none
    let allWalls := faces.flatMap shape
    obtain ⟨q,hq,away⟩ := targetGeneric
    obtain ⟨t,tp,off,negative⟩ := rational_approach allWalls seed p q away
    let v := approach t p q
    have targetV := approach_inside target t tp.le p q inside hq
    obtain ⟨F,hF,mid⟩ := covers v targetV off
    have chosen := (faceValue F hF v mid off).mp targetV
    have notF : ¬ ConeInside (shape F) p := fun hc => none ⟨F,hF,chosen,hc⟩
    obtain ⟨w,wm,small⟩ : ∃ w ∈ shape F, w.apply p<0 := by
      by_contra! all
      exact notF all
    have mem : w∈allWalls := List.mem_flatMap.mpr ⟨F,hF,wm⟩
    exact (not_lt_of_ge (mid w wm).le) (negative w mem small)
  · rintro ⟨F,hF,chosen,closedF⟩
    obtain ⟨q,hq,off⟩ := privatePoint F hF
    exact generic_inclusion (shape F) target seed q hq off
      (fun a loc generic => (faceValue F hF a loc generic).mpr chosen) p closedF

end Papers.ExtremalRoot
