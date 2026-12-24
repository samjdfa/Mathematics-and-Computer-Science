import Saf.MarkerIntervals

open scoped BigOperators

namespace Saf.Scalar

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [PartialOrder X]

/-- Every orbit of a free action contributes a group-size multiple
to an invariant weighted sum. Applied to marker images, reducing
modulo the marker cycle length deletes their contributions. -/
theorem free_weighted_sum_multiple (A : RightAction G X) (hA : Free A)
    {R : Type*} [Semiring R] (w : X → R)
    (h : ∀ x g, w (A.act x g) = w x) :
    (∑ x : X, w x) = (Fintype.card G : R) * (∑ i : Orbits A, w (Quotient.out i)) := by
  classical
  let e := freeOrbitCoordinates A hA
  letI : Fintype (Orbits A) := Fintype.ofFinite _
  have hW (i : Orbits A) (g : G) : w (e (i,g)) = w (Quotient.out i) :=
    h (Quotient.out i) g
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl),Fintype.sum_prod_type]
  simp only [hW,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.mul_sum]

theorem free_marker_sum_zero (A : RightAction G X) (hA : Free A)
    (p : ℕ) (hp : p ∣ Fintype.card G)
    (w : X → ZMod p) (h : ∀ x g, w (A.act x g) = w x) :
    ∑ x : X, w x = 0 := by
  rw [free_weighted_sum_multiple A hA w h]
  obtain ⟨k,hk⟩ := hp
  rw [hk,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_mul]

end Saf.Scalar
