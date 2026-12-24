import OrientationPapers.LatticeBall

namespace Papers.EhrhartCoefficients

open GraphSupportRule

def netEq (n : Nat) (x y : Fin n → Int) : Bool :=
  (List.finRange n).all (fun i => x i == y i)

theorem netEq_true {n : Nat} {x y : Fin n → Int} : netEq n x y = true ↔ x = y := by
  rw [netEq, List.all_eq_true]
  constructor
  · intro h
    funext j
    exact beq_iff_eq.mp (h j (Graph.fin_mem n j))
  · rintro rfl
    exact fun j _ => by simp

def uniqueNets (n : Nat) : List (Fin n → Int) → List (Fin n → Int)
  | [] => []
  | x :: xs =>
    let rest := uniqueNets n xs
    if rest.any (netEq n x) then rest else x :: rest

theorem uniqueNets_mem (n : Nat) (xs : List (Fin n → Int)) (y : Fin n → Int) :
    y ∈ uniqueNets n xs ↔ y ∈ xs := by
  induction xs generalizing y with
  | nil => simp [uniqueNets]
  | cons x xs ih =>
    change (y ∈ (if (uniqueNets n xs).any (netEq n x) then uniqueNets n xs
      else x :: uniqueNets n xs)) ↔ _
    by_cases duplicate : (uniqueNets n xs).any (netEq n x) = true
    · obtain ⟨j, hj, same⟩ := List.any_eq_true.mp duplicate
      have eq : x = j := netEq_true.mp same
      have hx : x ∈ xs := (ih x).mp (eq.symm ▸ hj)
      rw [if_pos duplicate, ih y, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ hx) id⟩
    · rw [if_neg duplicate, List.mem_cons, List.mem_cons, ih y]

theorem uniqueNets_nodup (n : Nat) (xs : List (Fin n → Int)) :
    (uniqueNets n xs).Nodup := by
  induction xs with
  | nil => simp [uniqueNets]
  | cons x xs ih =>
    simp only [uniqueNets]
    split
    · exact ih
    · apply List.nodup_cons.mpr
      refine ⟨?_, ih⟩
      intro hx
      have yes := List.any_eq_true.mpr ⟨x, hx, netEq_true.mpr rfl⟩
      simp [yes] at *

/-- Counts the exact lattice-ball recurrence on full incidence
coordinates, discarding repeated representations at each radius. -/
noncomputable def ballCount (n : Nat) (D : Orientation (Fin n)) (e : Enumeration (Label D))
    (j : Nat) : Nat :=
  (uniqueNets n (successiveNets D e j)).length

theorem ballCount_representation (n : Nat) (D : Orientation (Fin n)) (e : Enumeration (Label D))
    (j : Nat) :
    ∃ points : List (Fin n → Int), points.Nodup ∧ points.length = ballCount n D e j ∧
      ∀ v, v ∈ points ↔ integralBall D e j v :=
  ⟨_, uniqueNets_nodup _ _, rfl, fun v =>
    (uniqueNets_mem _ _ v).trans (successiveNets_mem _ _ _ v)⟩

def seriesDifference (a : Nat → Int) : Nat → Int
  | 0 => a 0
  | i+1 => a (i+1) - a i

def prefix (a : Nat → Int) (j : Int) : Int := if 0 ≤ j then a j.toNat else 0

theorem difference_prefix (a : Nat → Int) (i : Int) :
    prefix (seriesDifference a) i = prefix a i - prefix a (i-1) := by
  by_cases zero : i = 0
  · subst i; simp [prefix, seriesDifference]
  · by_cases positive : 0 < i
    · have h : 0 ≤ i-1 := by omega
      have iNat : i.toNat = (i-1).toNat+1 := by omega
      simp only [prefix, if_pos positive.le, if_pos h, iNat, seriesDifference]
    · have negative : ¬ 0 ≤ i := by omega
      have prev : ¬ 0 ≤ i-1 := by omega
      simp [prefix, negative, prev]

def numerator : Nat → (Nat → Int) → Nat → Int
  | 0, a => a
  | n+1, a => seriesDifference (numerator n a)

def binom : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, j+1 => binom n j + binom n (j+1)

def signedBinom (n i : Nat) : Int := (-1 : Int)^i * binom n i

private theorem signedBinom_next (n j : Nat) :
    signedBinom (n+1) (j+1) = signedBinom n (j+1) - signedBinom n j := by
  simp only [signedBinom, binom, Int.mul_add]
  have eq : (-1 : Int)^(j+1) * binom n j = -((-1 : Int)^j * binom n j) := by
    rw [Int.pow_succ, Int.mul_neg, Int.mul_one, Int.neg_mul]
  rw [eq]
  omega

theorem binom_vanish (n i : Nat) (h : n < i) : binom n i = 0 := by
  induction n generalizing i with
  | zero => cases i <;> simp [binom] at h ⊢
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i => simp [binom, ih i (by omega), ih (i+1) (by omega)]

def coefficientSum (n : Nat) (a : Nat → Int) (i : Int) : Int :=
  ((List.range (n+1)).map fun j => signedBinom n j * prefix a (i-(j : Int))).sum

theorem coefficientSum_step (n : Nat) (a : Nat → Int) (i : Int) :
    coefficientSum (n+1) a i = coefficientSum n a i - coefficientSum n a (i-1) := by
  have first : ((List.range (n+2)).map fun j => signedBinom (n+1) j * prefix a (i-(j : Int))).sum =
      prefix a i + ((List.range (n+1)).map fun j =>
        signedBinom (n+1) (j+1) * prefix a (i-(j+1 : Nat))).sum := by
    rw [List.range_succ_eq_map]
    simp [signedBinom, binom, Function.comp_def, Nat.succ_eq_add_one]
  have sub (xs : List Nat) (f g : Nat → Int) :
      (xs.map (fun j => f j-g j)).sum = (xs.map f).sum-(xs.map g).sum := by
    induction xs with
    | nil => simp
    | cons j xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  have shift (j : Nat) : i-((j+1 : Nat) : Int) = (i-1)-(j : Int) := by
    simp only [Int.natCast_add, Int.natCast_one]
    omega
  have tail : prefix a i + ((List.range (n+1)).map fun j =>
      signedBinom n (j+1) * prefix a (i-((j+1 : Nat) : Int))).sum = coefficientSum n a i := by
    unfold coefficientSum
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, signedBinom,
      binom, Int.pow_zero, Int.one_mul, Int.natCast_zero, Int.sub_zero, Nat.succ_eq_add_one]
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      binom_vanish n (n+1) (by omega), Int.mul_zero, Int.mul_zero, Int.add_zero]
  unfold coefficientSum
  rw [first]
  simp only [signedBinom_next, Int.sub_mul]
  rw [sub]
  simp_rw [shift]
  have eq := tail
  unfold coefficientSum at eq
  omega

/-- Coefficients of (1-t)^n times the lattice point series, in the
finite alternating-binomial formula of the threshold proof. -/
theorem numerator_formula (n : Nat) (a : Nat → Int) (i : Int) :
    prefix (numerator n a) i = coefficientSum n a i := by
  induction n generalizing i with
  | zero => simp [numerator, coefficientSum, signedBinom, binom]
  | succ n ih =>
    rw [numerator, difference_prefix, ih, ih, coefficientSum_step]

theorem root_coefficient_formula (n : Nat) (D : Orientation (Fin n))
    (e : Enumeration (Label D)) (i : Nat) :
    numerator n (fun j => ballCount n D e j) i =
      ((List.range (n+1)).map fun j =>
        if j ≤ i then signedBinom n j * (ballCount n D e (i-j) : Int) else 0).sum := by
  have h := numerator_formula n (fun j => (ballCount n D e j : Int)) (i : Int)
  rw [show prefix (numerator n fun j => ballCount n D e j) ↑i =
    numerator n (fun j => ballCount n D e j) i by simp [prefix], coefficientSum] at h
  rw [h]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  by_cases le : j ≤ i
  · have h' : 0 ≤ (i : Int)-j := by omega
    simp [prefix, h', le, Int.toNat_sub]
  · have h' : ¬ 0 ≤ (i : Int)-j := by omega
    simp [prefix, h', le]

end Papers.EhrhartCoefficients
