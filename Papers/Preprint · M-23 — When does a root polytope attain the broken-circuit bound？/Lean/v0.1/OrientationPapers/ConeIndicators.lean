import OrientationPapers.RadonIntersection
import Mathlib.Logic.ExistsUnique

namespace Papers.ConeIndicators

open Papers.RadonSupport

variable {E : Type} [DecidableEq E]

/-- A common numerator vector q represents the cone point. The
denominator can be rescaled while searching a fiber. -/
def InFiber (labels : List E) (C : E → Nat → Int) (q : Nat → Int)
    (d : Int) (x : E → Int) : Prop :=
  0 < d ∧ Supported labels x ∧ (∀ i, 0 ≤ x i) ∧
    ∀ j, evaluation labels C x j = d * q j

/-- The extremal point of a rational representation fiber reached by
moving against a kernel vector. No division in the coefficient
functions is needed. -/
theorem fiber_endpoint (labels : List E) (C : E → Nat → Int) (q : Nat → Int)
    (w : E → Int) (null : ∀ j, evaluation labels C w j = 0)
    (ws : Supported labels w) (x : E → Int) (d : Int) (fiber : InFiber labels C q d x)
    (plus : ∃ i, 0 < w i) :
    ∃ i ∈ labels, 0 < w i ∧ ∃ d' y, InFiber labels C q d' y ∧ y i = 0 := by
  let active := labels.filter fun i => decide (0 < w i)
  have pos (i : E) (h : i ∈ active) : 0 < w i := by
    simpa using (List.mem_filter.mp h).2
  have ne : active ≠ [] := by
    obtain ⟨i, hi⟩ := plus
    have mem : i ∈ labels := by
      by_cases h : i ∈ labels
      · exact h
      · exact (Int.ne_of_gt hi (ws i h)).elim
    intro empty
    have inActive : i ∈ active := List.mem_filter.mpr ⟨mem, by simp [hi]⟩
    simpa [empty] using inActive
  obtain ⟨i, hi, maximal⟩ := select_ratio_max active w (fun k => -x k) pos ne
  have wi := pos i hi
  let y := fun k => w i * x k - x i * w k
  have supported : Supported labels y := by
    intro k hk
    simp [y, ws k hk, fiber.2.1 k hk]
  have nonneg (k : E) : 0 ≤ y k := by
    by_cases hk : 0 < w k
    · have kl : k ∈ labels := by
        by_cases h : k ∈ labels
        · exact h
        · exact (Int.ne_of_gt hk (ws k h)).elim
      have ka : k ∈ active := List.mem_filter.mpr ⟨kl, by simp [hk]⟩
      have h := maximal k ka
      simp only [Int.mul_neg] at h
      unfold y
      rw [Int.mul_comm (x i) (w k)]
      omega
    · have h₁ := Int.mul_nonneg (Int.le_of_lt wi) (fiber.2.2.1 k)
      have h₂ : x i * w k ≤ 0 := by
        simpa using Int.mul_le_mul_of_nonneg_left (show w k ≤ 0 by omega) (fiber.2.2.1 i)
      unfold y
      omega
  have eq (j : Nat) : evaluation labels C y j = (w i * d) * q j := by
    rw [evaluation_combine, null, Int.mul_zero, Int.sub_zero, fiber.2.2.2, Int.mul_assoc]
  refine ⟨i, (List.mem_filter.mp hi).1, wi, w i * d, y,
    ⟨Int.mul_pos wi fiber.1, supported, nonneg, eq⟩, ?_⟩
  simp [y, Int.mul_comm]

def FiberGeneric (labels : List E) (C : E → Nat → Int) (q : Nat → Int) : Prop :=
  ∀ d x, InFiber labels C q d x →
    ∀ i ∈ labels, ∀ j ∈ labels, x i = 0 → x j = 0 → i = j

/-- Two distinct deletions of the same sign cannot contain the given
generic point. Subtract the two representations at a common
denominator, and use the signs of the differences at those deletions. -/
theorem only_one_deletion (labels : List E) (C : E → Nat → Int) (q : Nat → Int)
    (w : E → Int) (generic : FiberGeneric labels C q)
    (rankOne : ∀ v, Supported labels v → (∀ j, evaluation labels C v j = 0) →
      ∀ i ∈ labels, ∀ j ∈ labels, w i * v j = w j * v i)
    (i j : E) (hi : i ∈ labels) (hj : j ∈ labels)
    (sameSign : 0 < w i ∧ 0 < w j ∨ w i < 0 ∧ w j < 0)
    (d e : Int) (x y : E → Int)
    (fx : InFiber labels C q d x) (fy : InFiber labels C q e y)
    (xi : x i = 0) (yj : y j = 0) : i = j := by
  by_contra ne
  have yi : 0 < y i := by
    have neq : y i ≠ 0 := fun eq => ne (generic e y fy i hi j hj eq yj)
    have non := fy.2.2.1 i
    omega
  have xj : 0 < x j := by
    have neq : x j ≠ 0 := fun eq => ne (generic d x fx i hi j hj xi eq)
    have non := fx.2.2.1 j
    omega
  let v (k : E) := e * x k - d * y k
  have vs : Supported labels v := by intro k hk; simp [v, fx.2.1 k hk, fy.2.1 k hk]
  have null (k : Nat) : evaluation labels C v k = 0 := by
    rw [evaluation_combine, fx.2.2.2, fy.2.2.2]
    rw [← Int.mul_assoc e d (q k), Int.mul_comm e d, Int.mul_assoc d e (q k), Int.sub_self]
  have vi : v i < 0 := by
    have product := Int.mul_pos fx.1 yi
    simp only [v, xi, Int.mul_zero, Int.zero_sub]
    omega
  have vj : 0 < v j := by
    have product := Int.mul_pos fy.1 xj
    simpa only [v, yj, Int.mul_zero, Int.sub_zero] using product
  have eq := rankOne v vs null i hi j hj
  rcases sameSign with ⟨a, b⟩ | ⟨a, b⟩
  · have left := Int.mul_pos a vj
    have right := Int.mul_neg_of_pos_of_neg b vi
    omega
  · have left := Int.mul_neg_of_neg_of_pos a vj
    have right := Int.mul_pos_of_neg_of_neg b vi
    omega

def DeletionContains (labels : List E) (C : E → Nat → Int) (q : Nat → Int) (i : E) : Prop :=
  ∃ d x, InFiber labels C q d x ∧ x i = 0

/-- For a generic point in the common cone, there is exactly one
deletion in each sign class of the circuit. These are the two terms
with opposite orientations in the indicator relation. -/
theorem circuit_indicator_endpoints (labels : List E) (C : E → Nat → Int) (q : Nat → Int)
    (w : E → Int) (null : ∀ k, evaluation labels C w k = 0) (ws : Supported labels w)
    (positive : ∃ i, 0 < w i) (negative : ∃ i, w i < 0)
    (inside : ∃ d x, InFiber labels C q d x) (generic : FiberGeneric labels C q)
    (rankOne : ∀ v, Supported labels v → (∀ k, evaluation labels C v k = 0) →
      ∀ i ∈ labels, ∀ j ∈ labels, w i * v j = w j * v i) :
    (∃! i, i ∈ labels ∧ 0 < w i ∧ DeletionContains labels C q i) ∧
    (∃! j, j ∈ labels ∧ w j < 0 ∧ DeletionContains labels C q j) := by
  obtain ⟨d, x, fx⟩ := inside
  obtain ⟨i, hi, wi, fi⟩ := fiber_endpoint labels C q w null ws x d fx positive
  have null' (k : Nat) : evaluation labels C (fun i => -w i) k = 0 := by
    have eq := evaluation_combine labels C w w 0 1 k
    simpa [null] using eq
  have ws' : Supported labels (fun i => -w i) := by intro i hi; simp [ws i hi]
  obtain ⟨j, hj, wj, fj⟩ := fiber_endpoint labels C q (fun i => -w i) null' ws' x d fx
    (by
      obtain ⟨j, hj⟩ := negative
      exact ⟨j, Int.neg_pos_of_neg hj⟩)
  refine ⟨⟨i, ⟨hi, wi, fi⟩, ?_⟩, ⟨j, ⟨hj, by omega, fj⟩, ?_⟩⟩
  · rintro k ⟨hk, wk, a, u, fu, uk⟩
    obtain ⟨b, v, fv, vi⟩ := fi
    exact only_one_deletion labels C q w generic rankOne k i hk hi (Or.inl ⟨wk,wi⟩)
      a b u v fu fv uk vi
  · rintro k ⟨hk, wk, a, u, fu, uk⟩
    obtain ⟨b, v, fv, vj⟩ := fj
    exact only_one_deletion labels C q w generic rankOne k j hk hj (Or.inr ⟨wk,by omega⟩)
      a b u v fu fv uk vj

end Papers.ConeIndicators
