import Saf.TrialRootBound

open scoped BigOperators

namespace Saf.Scalar

variable {I : Type*} [Fintype I] {n p : ℕ} [Fact p.Prime]

/-- The unmatched component multiplicity survives in F_p as long
as both input orders are strictly below p. -/
theorem multiplicity_cast_sub_ne_zero (a b : ℕ) (ha : a<p) (hb : b<p) (hne : a ≠ b) :
    (a:ZMod p)-(b:ZMod p) ≠ 0 := by
  intro h
  have he := congrArg ZMod.val (sub_eq_zero.mp h)
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at he
  exact hne he

noncomputable def leastDegreeDifference (P : I → MvPolynomial (Fin n) (ZMod p))
    (degree : I → ℕ) (a : I → ZMod p) (x y : I → ℕ) (m : ℕ) :
    MvPolynomial (Fin n) (ZMod p) := by
  classical
  exact ∑ i, (if degree i=m then ((x i:ZMod p)-(y i:ZMod p))*(a i)⁻¹ else 0) • P i

/-- After common components cancel, the least remaining arc count
gives a nonzero homogeneous difference. Every one of its surviving
monomials has the prescribed positive degree. -/
theorem least_remaining_difference (P : I → MvPolynomial (Fin n) (ZMod p))
    (degree : I → ℕ) (a : I → ZMod p) (x y : I → ℕ)
    (hDegreePos : ∀ i, 0 < degree i)
    (hHom : ∀ i s, s ∈ (P i).support → (∑ k, s k) = degree i)
    (hIndependent : ∀ c : I → ZMod p, (∑ i, c i • P i) = 0 → ∀ i, c i=0)
    (hUnit : ∀ i, a i ≠ 0) (hx : ∀ i, x i < p) (hy : ∀ i, y i < p)
    (hDiff : ∃ i, x i ≠ y i) :
    ∃ m, 0 < m ∧ (∀ i, x i ≠ y i → m ≤ degree i) ∧
      (∃ i, degree i=m ∧ x i ≠ y i) ∧
      leastDegreeDifference P degree a x y m ≠ 0 ∧
      ∀ s ∈ (leastDegreeDifference P degree a x y m).support, (∑ k, s k) = m := by
  classical
  let S := (Finset.univ : Finset I).filter (fun i => x i ≠ y i)
  have hS : S.Nonempty := by
    obtain ⟨i,hi⟩ := hDiff
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hMin⟩ := Finset.exists_min_image S degree hS
  let m := degree i
  let c (i : I) : ZMod p := if degree i=m then ((x i:ZMod p)-(y i:ZMod p))*(a i)⁻¹ else 0
  have hNot : c i ≠ 0 := by
    dsimp [c,m]
    simp only [↓reduceIte,ne_eq,mul_eq_zero,inv_eq_zero,not_or]
    exact ⟨multiplicity_cast_sub_ne_zero _ _ (hx i) (hy i) (Finset.mem_filter.mp hi).2,hUnit i⟩
  refine ⟨m,hDegreePos i,fun j hj => hMin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩),
    ⟨i,rfl,(Finset.mem_filter.mp hi).2⟩,?_ ,?_⟩
  · intro h
    exact hNot (hIndependent c h i)
  · intro s hs
    have hh : MvPolynomial.coeff s (∑ i, c i • P i) ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    rw [MvPolynomial.coeff_sum] at hh
    by_contra h
    apply hh
    refine Finset.sum_eq_zero (fun j _ => ?_)
    by_cases he : degree j=m
    · have hz : MvPolynomial.coeff s (P j) = 0 := by
        by_contra H
        exact h ((hHom j s (MvPolynomial.mem_support_iff.mpr H)).trans he)
      simp [hz]
    · have h' : c j=0 := if_neg he
      simp [h']

/-- The homogeneous component difference at a positive arc count
fits the root bound even after adding an arbitrary earlier
offset. This is the conditional probability estimate for that
window's nonzero polynomial. -/
theorem least_difference_trial_estimate
    (P : I → MvPolynomial (Fin n) (ZMod p)) (degree : I → ℕ) (a : I → ZMod p)
    (x y : I → ℕ) (m S : ℕ) (hS : 0 < S) (hDeg : 2*m ≤ S) (hm : 0 < m)
    (hF : leastDegreeDifference P degree a x y m ≠ 0)
    (hHom : ∀ s ∈ (leastDegreeDifference P degree a x y m).support, (∑ k, s k) = m)
    (b : FractionRing (ZMod p)[X]) :
    let ι : ZMod p →+* FractionRing (ZMod p)[X] :=
      (algebraMap (ZMod p)[X] (FractionRing (ZMod p)[X])).comp Polynomial.C
    let sample (i : Fin S) := (algebraMap (ZMod p)[X] (FractionRing (ZMod p)[X]) Polynomial.X)^i.val
    2*Nat.card {w : Fin n → Fin S //
      MvPolynomial.eval (sample ∘ w) (MvPolynomial.map ι (leastDegreeDifference P degree a x y m)) + b = 0} ≤ S^n := by
  classical
  let F := leastDegreeDifference P degree a x y m
  have hs : F.support.Nonempty := by
    by_contra h
    exact hF (MvPolynomial.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h))
  obtain ⟨s,hs⟩ := hs
  have hsn : s ≠ 0 := by
    intro he
    have h := hHom s hs
    rw [he] at h
    simp at h
    omega
  let ι : ZMod p →+* FractionRing (ZMod p)[X] :=
    (algebraMap (ZMod p)[X] (FractionRing (ZMod p)[X])).comp Polynomial.C
  let sample (i : Fin S) := (algebraMap (ZMod p)[X] (FractionRing (ZMod p)[X]) Polynomial.X)^i.val
  have hI : Function.Injective sample :=
    indeterminate_powers_injective.comp Fin.val_injective
  exact offset_trial_half_bound ι F s hsn (MvPolynomial.mem_support_iff.mp hs)
    m S hS hDeg (fun t ht => (hHom t ht).le) sample hI b

end Saf.Scalar
