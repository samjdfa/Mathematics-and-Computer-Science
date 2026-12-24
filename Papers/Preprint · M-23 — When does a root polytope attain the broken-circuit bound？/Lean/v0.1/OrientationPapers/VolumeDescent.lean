import OrientationPapers.RadonIntersection
import OrientationPapers.ExteriorBoundary

namespace Papers.VolumeDescent

open Papers.RadonSupport (evaluation delta evaluation_single)

variable {E : Type} [DecidableEq E]

/-- The cofactor functional for the replaced coordinate of an ordered
basis. Its values at the old columns are the surviving determinant
and zeros on repeated columns. -/
structure ReplacementCofactor (label : E) (labels : List E) where
  onColumn : E → Int
  old : Int
  along : onColumn label = old
  repeated : ∀ j ∈ labels, j ≠ label → onColumn j = 0

private theorem cofactor_sum (labels : List E) (nd : labels.Nodup) (i : E) (hi : i ∈ labels)
    (D : ReplacementCofactor i labels) (w : E → Int) :
    (labels.map fun j => w j * D.onColumn j).sum = w i * D.old := by
  let C := fun j (_ : Nat) => w j
  have eq (j : E) (hj : j ∈ labels) :
      w j * D.onColumn j = delta i D.old j * C j 0 := by
    by_cases he : j = i
    · subst j
      simp [D.along, delta, C, Int.mul_comm]
    · simp [D.repeated j hj he, delta, he]
  have lists : (labels.map fun j => w j * D.onColumn j) =
      labels.map (fun j => delta i D.old j * C j 0) := by
    apply List.map_congr_left
    exact eq
  rw [lists]
  change evaluation labels C (delta i D.old) 0 = _
  rw [evaluation_single labels nd C i hi]
  simp [C, Int.mul_comm]

/-- Replacing one vertex of a basis by a point in its closed simplex
scales the oriented determinant by that vertex's barycentric weight.
The equation is written with the denominator cleared. -/
theorem determinant_replacement (labels : List E) (nd : labels.Nodup) (i : E) (hi : i ∈ labels)
    (D : ReplacementCofactor i labels) (p : E) (w : E → Int) (den : Int)
    (linear : den * D.onColumn p = (labels.map fun j => w j * D.onColumn j).sum) :
    den * D.onColumn p = w i * D.old :=
  linear.trans (cofactor_sum labels nd i hi D w)

/-- A positive proper barycentric coefficient gives a nonzero
determinant with strictly smaller normalized volume. -/
theorem replacement_smaller (d w a b : Int) (wpos : 0 < w) (strict : w < d)
    (old : a ≠ 0) (eq : d * b = w * a) :
    b ≠ 0 ∧ b.natAbs < a.natAbs := by
  have dpos : 0 < d := Int.lt_trans wpos strict
  have ab := congrArg Int.natAbs eq
  rw [Int.natAbs_mul, Int.natAbs_mul] at ab
  have wabs : (w.natAbs : Int) = w := Int.natAbs_of_nonneg (Int.le_of_lt wpos)
  have dabs : (d.natAbs : Int) = d := Int.natAbs_of_nonneg (Int.le_of_lt dpos)
  have lt : w.natAbs < d.natAbs := by omega
  have za : 0 < a.natAbs := Int.natAbs_pos.mpr old
  have less : w.natAbs * a.natAbs < d.natAbs * a.natAbs :=
    Nat.mul_lt_mul_of_pos_right lt za
  rw [← ab] at less
  refine ⟨?_, ?_⟩
  · intro zero
    subst b
    simp only [Int.mul_zero] at eq
    exact old ((Int.mul_eq_zero.mp eq.symm).resolve_left (Int.ne_of_gt wpos))
  · by_contra fail
    have le : a.natAbs ≤ b.natAbs := by omega
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left _ le)) less

theorem replace_vertex_volume (labels : List E) (nd : labels.Nodup) (i : E) (hi : i ∈ labels)
    (D : ReplacementCofactor i labels) (p : E) (w : E → Int) (den : Int)
    (linear : den * D.onColumn p = (labels.map fun j => w j * D.onColumn j).sum)
    (interiorOnSupport : 0 < w i) (proper : w i < den) (nonzero : D.old ≠ 0) :
    D.onColumn p ≠ 0 ∧ (D.onColumn p).natAbs < D.old.natAbs :=
  replacement_smaller den (w i) D.old (D.onColumn p) interiorOnSupport proper nonzero
    (determinant_replacement labels nd i hi D p w den linear)

/-- The positive relation of a point on a face gives only strictly
smaller simplex monomials in the circuit expansion. This also covers
points on proper faces because the relation's support is used. -/
theorem span_by_empty_simplices {Basis : Type} (volume : Basis → Nat)
    (empty inSpan : Basis → Prop)
    (generator : ∀ B, empty B → inSpan B)
    (circuitExpansion : ∀ B, ¬ empty B →
      ∃ replacement : List Basis, (∀ T ∈ replacement, volume T < volume B) ∧
        ((∀ T ∈ replacement, inSpan T) → inSpan B)) :
    ∀ B, inSpan B := by
  apply Papers.ExteriorBoundary.straightening_induction volume empty inSpan generator
  intro B nonempty earlier
  obtain ⟨terms, decreases, expand⟩ := circuitExpansion B nonempty
  exact expand (fun T hT => earlier T (decreases T hT))

end Papers.VolumeDescent
