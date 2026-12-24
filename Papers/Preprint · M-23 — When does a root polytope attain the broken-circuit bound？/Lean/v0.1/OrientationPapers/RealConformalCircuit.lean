import OrientationPapers.EliminateInequalities
import OrientationPapers.IntegralSpanExchange

namespace Papers.RationalLift

open Papers.GenericFanPoints (linearForm)

variable {n d : Nat}

private theorem unit_evaluate (A : OrderedCoordinates K) (n : Nat)
    (one : ∀ x, A.scale 1 x = x) (i : Fin n) (x : Fin n → K) :
    A.evaluate n (fun j => if i=j then 1 else 0) x = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have zeros (xs : Fin n → K) : A.evaluate n (fun _ => 0) xs = A.integer 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [OrderedCoordinates.evaluate, A.scale_zero, A.zero_add, ih]
    cases i using Fin.cases with
    | zero =>
      simp only [OrderedCoordinates.evaluate, if_pos rfl, Fin.zero_ne_succ, if_false, one, zeros]
      exact (A.add_comm _ _).trans (A.zero_add _)
    | succ i =>
      simp only [OrderedCoordinates.evaluate, Fin.succ_ne_zero, Fin.succ_inj, if_false,
        A.scale_zero, ih, A.zero_add]

private theorem unit_form (n : Nat) (i : Fin n) (x : Fin n → Int) :
    linearForm n (fun j => if i=j then 1 else 0) x = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have zeros (z : Fin n → Int) : linearForm n (fun _ => 0) z = 0 := by
      induction n with
      | zero => rfl
      | succ n hd => simp [linearForm, hd]
    cases i using Fin.cases
    · simp [linearForm, zeros]
    · simp [linearForm, ih]

private theorem negate_form (n : Nat) (f x : Fin n → Int) :
    linearForm n (fun i => -f i) x = -linearForm n f x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [linearForm, Int.neg_mul, ih]; omega

def dependenceRows (C : Fin n → Fin d → Int) (allowed : Fin n → Bool) (witness : Fin n) :
    List (Inequality n) :=
  [⟨fun i => if witness=i then 1 else 0, 1⟩] ++
    ((List.finRange n).map (fun i => ⟨fun j => if i=j then 1 else 0, 0⟩)) ++
    (((List.finRange n).filter fun i => ! allowed i).map
      (fun i => ⟨fun j => if i=j then -1 else 0, 0⟩)) ++
    ((List.finRange d).flatMap fun j => [⟨fun i => C i j, 0⟩, ⟨fun i => -C i j, 0⟩])

/-- A real sign certificate of dependence can be rationalized while
keeping forbidden coefficients zero and one prescribed allowed
coefficient positive. Scaling a positive coefficient to at least one
is the only Archimedean step needed before applying this lemma. -/
theorem rationalize_conformal_dependence (A : OrderedCoordinates K)
    (one : ∀ x, A.scale 1 x = x) (refl : ∀ x, A.le x x)
    (C : Fin n → Fin d → Int) (allowed : Fin n → Bool) (i : Fin n)
    (x : Fin n → K)
    (geOne : A.le (A.integer 1) (x i))
    (nonnegative : ∀ j, A.le (A.integer 0) (x j))
    (support : ∀ j, allowed j = false → x j = A.integer 0)
    (null : ∀ j, A.evaluate n (fun k => C k j) x = A.integer 0) :
    ∃ y : Fin n → Int, 0 < y i ∧ (∀ j, 0 ≤ y j) ∧
      (∀ j, allowed j = false → y j = 0) ∧ (∀ j, linearForm n (fun k => C k j) y = 0) := by
  have step : A.Feasible n (dependenceRows C allowed i) := by
    refine ⟨x, ?_⟩
    intro row mr
    rcases List.mem_append.mp mr with before | system
    · rcases List.mem_append.mp before with before | zeros
      · rcases List.mem_append.mp before with atI | nn
        · obtain rfl := List.mem_singleton.mp atI
          simpa only [unit_evaluate A n one i x] using geOne
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp nn
          simpa only [unit_evaluate A n one j x] using nonnegative j
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp zeros
        have none : allowed j = false := by simpa using (List.mem_filter.mp hj).2
        have eq : (fun k => if j=k then (-1 : Int) else 0) =
            fun k => (-1 : Int)*(if j=k then 1 else 0) := by
          funext k
          by_cases h : j=k <;> simp [h]
        simp only [eq, ← A.scale_evaluate, unit_evaluate A n one j x,
          support j none, ← A.integer_scale, Int.mul_zero]
        exact refl _
    · obtain ⟨j, _, term⟩ := List.mem_flatMap.mp system
      simp only [List.mem_cons, List.mem_singleton] at term
      rcases term with rfl | rfl
      · rw [null]; exact refl _
      · simp only [← Int.neg_one_mul (C _ _), ← A.scale_evaluate,
          null, ← A.integer_scale, Int.mul_zero]
        exact refl _
  obtain ⟨den, dp, y, sol⟩ := A.rationalize _ _ step
  have witness : (⟨fun k => if i=k then 1 else 0, 1⟩ : Inequality n) ∈ dependenceRows C allowed i :=
    List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr
      (Or.inl List.mem_cons_self)))))
  have positive := sol _ witness
  simp only [Int.one_mul, unit_form] at positive
  have nn (j : Fin n) : 0 ≤ y j := by
    have member : (⟨fun k => if j=k then 1 else 0, 0⟩ : Inequality n) ∈ dependenceRows C allowed i :=
      List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inr (List.mem_map.mpr ⟨j, Graph.fin_mem _ j, rfl⟩))))))
    simpa only [Int.zero_mul, unit_form] using sol _ member
  refine ⟨y, by omega, nn, ?_, ?_⟩
  · intro j absent
    have mem : j ∈ (List.finRange n).filter (fun i => !allowed i) :=
      List.mem_filter.mpr ⟨Graph.fin_mem _ j, by simp [absent]⟩
    have row : (⟨fun k => if j=k then -1 else 0, 0⟩ : Inequality n) ∈ dependenceRows C allowed i :=
      List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j,mem,rfl⟩))))
    have eq : (fun k => if j=k then (-1 : Int) else 0) = fun k => -(if j=k then 1 else 0) := by
      funext k
      by_cases h : j=k <;> simp [h]
    have le := sol _ row
    simp only [eq, Int.zero_mul, negate_form, unit_form] at le
    have lo := nn j
    omega
  · intro j
    have plus : (⟨fun k => C k j, 0⟩ : Inequality n) ∈ dependenceRows C allowed i :=
      List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨j, Graph.fin_mem _ j, by simp⟩))
    have minus : (⟨fun k => -C k j, 0⟩ : Inequality n) ∈ dependenceRows C allowed i :=
      List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨j, Graph.fin_mem _ j, by simp⟩))
    have lo := sol _ plus
    have hi := sol _ minus
    simp only [Int.zero_mul, negate_form] at lo hi
    omega

end Papers.RationalLift
