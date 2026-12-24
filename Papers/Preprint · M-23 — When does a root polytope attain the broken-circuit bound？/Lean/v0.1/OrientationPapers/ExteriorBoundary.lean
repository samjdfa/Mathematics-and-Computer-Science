import Std

namespace Papers.ExteriorBoundary

/-- Apply the oriented deletion chain of a face to an integer coefficient
function. This is the circuit boundary before quotienting. -/
def boundary : List E → (List E → Int) → Int
  | [], _ => 0
  | a :: xs, f => f xs - boundary xs (fun s => f (a :: s))

theorem boundary_sub (xs : List E) (f g : List E → Int) :
    boundary xs (fun s => f s - g s) = boundary xs f - boundary xs g := by
  induction xs generalizing f g with
  | nil => simp [boundary]
  | cons a xs ih =>
    simp only [boundary, ih]
    omega

/-- Every twice-deleted face occurs with opposite signs. -/
theorem boundary_squared (xs : List E) (f : List E → Int) :
    boundary xs (fun s => boundary s f) = 0 := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih =>
    change boundary xs f - boundary xs (fun s =>
      f s - boundary s (fun t => f (a :: t))) = 0
    rw [boundary_sub, ih, Int.sub_zero, Int.sub_self]

theorem boundary_append (xs ys : List E) (f : List E → Int) :
    boundary (xs ++ ys) f =
      boundary xs (fun s => f (s ++ ys)) +
        ((-1 : Int) ^ xs.length) * boundary ys (fun s => f (xs ++ s)) := by
  induction xs generalizing f with
  | nil => simp [boundary]
  | cons a xs ih =>
    simp only [List.cons_append, boundary, ih, List.length_cons, Int.pow_succ, Int.mul_neg,
      Int.mul_one, Int.neg_mul]
    omega

/-- Once a circuit relation straightens into strictly earlier faces, it
suffices to span by NBC faces. The predicate P can be membership in the
linear span of the NBC monomials; the step proof then uses the circuit
relation and closure under signed linear combinations. -/
theorem straightening_induction {Face : Type} (size : Face → Nat) (NBC P : Face → Prop)
    (base : ∀ F, NBC F → P F)
    (straighten : ∀ F, ¬ NBC F → (∀ G, size G < size F → P G) → P F) :
    ∀ F, P F := by
  suffices bounded : ∀ n : Nat, ∀ F, size F ≤ n → P F from
    fun F => bounded (size F) F (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro F hF
    by_cases good : NBC F
    · exact base F good
    · exact straighten F good (fun G hG => False.elim (by omega))
  | succ n ih =>
    intro F hF
    by_cases good : NBC F
    · exact base F good
    · exact straighten F good (fun G hG => ih G (by omega))

/-- Replacing a deleted circuit member by the smaller, missing least
label strictly reduces the sum of rank labels. -/
theorem replacement_weight (before after : List Nat) {small large : Nat}
    (h : small < large) : (before ++ small :: after).sum < (before ++ large :: after).sum := by
  induction before with
  | nil => simpa [List.sum_cons] using Nat.add_lt_add_right h after.sum
  | cons a before ih =>
    simpa only [List.cons_append, List.sum_cons] using Nat.add_lt_add_left ih a

end Papers.ExteriorBoundary
