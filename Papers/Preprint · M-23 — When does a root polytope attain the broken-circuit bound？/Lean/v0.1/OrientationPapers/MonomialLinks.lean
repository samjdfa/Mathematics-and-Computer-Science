import OrientationPapers.KoszulMonomials
import OrientationPapers.RelativeLink
import OrientationPapers.GraphBase

namespace Papers.KoszulMonomials

open Papers.ExteriorBoundary

variable {E : Type} [DecidableEq E]

def KeepsSupport (support face : List E) : Prop :=
  ∀ x ∈ support, x ∈ face

def supportedCoefficient (support : List E) (f : List E → Int) (face : List E) : Int :=
  if support.all (fun x => face.contains x) then f face else 0

theorem supportedCoefficient_kept {support face : List E} (f : List E → Int)
    (h : KeepsSupport support face) : supportedCoefficient support f face = f face := by
  have good : support.all (fun x => face.contains x) = true :=
    List.all_eq_true.mpr (fun x hx => by simpa using h x hx)
  simp [supportedCoefficient, good]

theorem supportedCoefficient_lost {support face : List E} (f : List E → Int)
    (h : ¬ KeepsSupport support face) : supportedCoefficient support f face = 0 := by
  have bad : support.all (fun x => face.contains x) ≠ true := by
    intro yes
    exact h (fun x hx => by simpa using List.all_eq_true.mp yes x hx)
  simp [supportedCoefficient, bad]

private theorem boundary_zero_on_deletions (xs : List E) (f : List E → Int)
    (zero : ∀ before x after, xs = before++x::after → f (before++after) = 0) :
    boundary xs f = 0 := by
  induction xs generalizing f with
  | nil => rfl
  | cons e xs ih =>
    have h : f xs = 0 := zero [] e xs rfl
    have tail : boundary xs (fun l => f (e::l)) = 0 := by
      apply ih
      intro pre x endL eq
      exact zero (e::pre) x endL (by simp [eq])
    simp [boundary, h, tail]

private theorem deletion_removes {xs : List E} (nd : xs.Nodup) {before after : List E} {x : E}
    (eq : xs = before++x::after) : x ∉ before++after := by
  intro h
  rw [eq] at nd
  have parts := Papers.Graph.nodup_parts nd
  rcases List.mem_append.mp h with l | r
  · exact parts.2.2 x l List.mem_cons_self
  · exact (List.nodup_cons.mp parts.2.1).1 r

/-- For a monomial with nonempty symmetric support A, every deletion
of a support vertex vanishes after projection. The other deletions
give the augmented link boundary, with the orientation sign shift. -/
theorem monomial_link_boundary (support link : List E) (distinct : (support++link).Nodup)
    (f : List E → Int) :
    boundary (support++link) (supportedCoefficient support f) =
      ((-1 : Int)^support.length) * boundary link (fun J => f (support++J)) := by
  classical
  rw [boundary_append]
  have forbid :
      boundary support (fun J => supportedCoefficient support f (J++link)) = 0 := by
    apply boundary_zero_on_deletions
    intro a x b eq
    apply supportedCoefficient_lost
    intro preserves
    have eq' : support++link = a++x::(b++link) := by rw [eq]; simp [List.append_assoc]
    have gone : x ∉ (a++b)++link := by
      simpa [List.append_assoc] using deletion_removes distinct eq'
    have originally : x ∈ support := by rw [eq]; simp
    exact gone (preserves x originally)
  rw [forbid, Int.zero_add]
  congr 1
  apply congrArg (boundary link)
  funext J
  exact supportedCoefficient_kept f (fun x hx => List.mem_append.mpr (Or.inl hx))

/-- The same identity holds for the relative boundary: its test
coefficient is already zero when the deleted face belongs to L. -/
theorem relative_monomial_link_boundary (support link : List E)
    (distinct : (support++link).Nodup) (boundaryFace : List E → Bool) (f : List E → Int) :
    boundary (support++link)
      (supportedCoefficient support (fun J => if boundaryFace J then 0 else f J)) =
      ((-1 : Int)^support.length) *
        boundary link (fun J => if boundaryFace (support++J) then 0 else f (support++J)) :=
  monomial_link_boundary support link distinct
    (fun J => if boundaryFace J then 0 else f J)

theorem relative_monomial_degree (support : List E) (degree : ℕ) (linkLen : ℕ)
    (lengthEq : support.length+linkLen = degree) :
    linkLen = degree-support.length := by omega

end Papers.KoszulMonomials
