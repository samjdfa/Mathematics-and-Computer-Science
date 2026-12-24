import OrientationPapers.ExteriorBoundary
import OrientationPapers.StressChase

namespace Papers.KoszulMonomials

open ExteriorBoundary

variable {E : Type} [DecidableEq E]

def exponentAdd (a : E → Nat) (x : E) : E → Nat :=
  fun e => if e = x then a e + 1 else a e

def exponentSub (a : E → Nat) (x : E) : E → Nat :=
  fun e => if e = x then a e - 1 else a e

def totalDegree (a : E → Nat) (xs : List E) : E → Nat :=
  fun e => a e + xs.count e

def complementDegree (m : E → Nat) (xs : List E) : E → Nat :=
  fun e => m e - xs.count e

/-- A monomial is reconstructed from the total multidegree and
the active exterior factor. -/
theorem complement_total (a : E → Nat) (xs : List E) :
    complementDegree (totalDegree a xs) xs = a := by
  funext e
  unfold complementDegree totalDegree
  omega

theorem total_complement (m : E → Nat) (xs : List E) (fits : ∀ e, xs.count e ≤ m e) :
    totalDegree (complementDegree m xs) xs = m := by
  funext e
  have h := fits e
  unfold complementDegree totalDegree
  omega

theorem totalDegree_deletion (a : E → Nat) (x : E) (before after : List E) :
    totalDegree (exponentAdd a x) (before ++ after) = totalDegree a (before ++ x :: after) := by
  funext e
  by_cases h : e = x
  · subst e
    simp only [totalDegree, exponentAdd, if_true, List.count_append, List.count_cons_self]
    omega
  · simp [totalDegree, exponentAdd, List.count_append, h, Ne.symm h]

/-- At fixed multidegree the symmetric factor evolves by moving a
deleted exterior coordinate into its monomial exponent. The resulting
differential is an ordinary alternating boundary on the active list. -/
def monomialDifferential (m : E → Nat) (xs : List E) (f : List E → (E → Nat) → Int) : Int :=
  boundary xs fun ys => f ys (complementDegree m ys)

theorem monomialDifferential_squared (m : E → Nat) (xs : List E)
    (f : List E → (E → Nat) → Int) :
    boundary xs (fun ys => monomialDifferential m ys f) = 0 :=
  boundary_squared xs _

theorem differential_at_first (m : E → Nat) (x : E) (xs : List E)
    (f : List E → (E → Nat) → Int) :
    monomialDifferential m (x :: xs) f =
      f xs (complementDegree m xs) -
        boundary xs (fun ys => f (x :: ys) (complementDegree m (x :: ys))) := rfl

theorem degree_after_first_insert (m : E → Nat) (x : E) (xs : List E)
    (positive : 0 < m x) (absent : x ∉ xs) :
    complementDegree m (x :: xs) = exponentSub (complementDegree m xs) x := by
  funext i
  by_cases eq : i = x
  · subst i
    simp [complementDegree, exponentSub, List.count_eq_zero_of_not_mem absent]
  · simp [complementDegree, exponentSub, eq, Ne.symm eq]

/-- Evaluate the formal chain ∂h+h∂ on a test function when the
chosen first exterior variable is absent. -/
theorem koszul_contract_absent (m : E → Nat) (x : E) (xs : List E)
    (f : List E → (E → Nat) → Int) :
    monomialDifferential m (x :: xs) f +
      boundary xs (fun ys => f (x :: ys) (complementDegree m (x :: ys))) =
        f xs (complementDegree m xs) := by
  rw [differential_at_first]
  omega

/-- On a chain beginning with the contracting variable, h kills the
chain and all boundary terms except the first deletion. -/
theorem koszul_contract_present (m : E → Nat) (x : E) (xs : List E)
    (f : List E → (E → Nat) → Int) :
    boundary (x :: xs) (fun ys =>
      match ys with
      | [] => f [x] (complementDegree m [x])
      | y :: tail => if y = x then 0 else f (x :: y :: tail) (complementDegree m (x :: y :: tail))) =
      f (x :: xs) (complementDegree m (x :: xs)) ∨ ∃ tail, xs = x :: tail := by
  by_cases h : ∃ tail, xs = x :: tail
  · exact Or.inr h
  · left
    simp only [boundary]
    have zero (L : List E) : boundary L (fun _ => (0 : Int)) = 0 := by
      induction L with
      | nil => rfl
      | cons e L ih => simp [boundary, ih]
    change (match xs with
        | [] => f [x] (complementDegree m [x])
        | y :: tail => if y = x then 0 else f (x :: y :: tail) (complementDegree m (x :: y :: tail))) -
      boundary xs (fun ys => if x = x then 0 else f (x :: x :: ys) (complementDegree m (x :: x :: ys))) = _
    simp only [if_pos rfl, zero, sub_zero]
    cases xs with
    | nil => rfl
    | cons y tail =>
      have ne : y ≠ x := fun eq => h ⟨tail, by rw [eq]⟩
      simp [ne]

theorem project_exponent_commutes (a : E → Nat) (delete x : E) :
    (if exponentAdd a x delete = 0 then (1 : Int) else 0) =
      if a delete = 0 then (if x = delete then 0 else 1) else 0 := by
  by_cases eq : x = delete
  · subst x
    simp [exponentAdd]
  · simp [exponentAdd, eq, Ne.symm eq]

/-- Coefficient-level splitting of a positive multidegree. Write a
chain as the sum of the faces omitting the first coordinate and the
faces containing it. Its boundary is the mapping cone of the identity. -/
theorem split_complex_exact (d : Nat → (List E → Int) → List E → Int)
    (linear : ∀ n f g,
      d n (fun J => f J - g J) = fun J => d n f J - d n g J)
    (zero : ∀ n, d n (fun _ => 0) = fun _ => 0)
    (n : Nat) (u v : List E → Int)
    (cycle : ∀ J, d n u J + v J = 0) :
    ∃ U V : List E → Int, (∀ J, d (n+1) U J + V J = u J) ∧
      (∀ J, -d n V J = v J) := by
  refine ⟨fun _ => 0, u, ?_, ?_⟩
  · intro J
    simp [zero]
  · intro J
    have h := cycle J
    omega

end Papers.KoszulMonomials
