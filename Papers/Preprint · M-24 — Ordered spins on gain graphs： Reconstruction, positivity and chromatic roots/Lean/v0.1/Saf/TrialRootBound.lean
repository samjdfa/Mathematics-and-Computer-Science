import Saf.GridCoordinates

open scoped BigOperators
open Polynomial

namespace Saf.Scalar

variable {R K : Type*} [Field R] [Field K]

/-- A fixed earlier-trial offset cannot cancel a nonconstant
monomial of the current homogeneous difference. -/
theorem offset_polynomial_nonzero {n : ℕ} (ι : R →+* K) (P : MvPolynomial (Fin n) R)
    (s : Fin n →₀ ℕ) (hs : s ≠ 0) (hCoeff : MvPolynomial.coeff s P ≠ 0) (b : K) :
    MvPolynomial.map ι P + MvPolynomial.C b ≠ 0 := by
  intro h
  have h' := congrArg (MvPolynomial.coeff s) h
  rw [MvPolynomial.coeff_add,MvPolynomial.coeff_map,MvPolynomial.coeff_C,
    if_neg hs,add_zero,MvPolynomial.coeff_zero] at h'
  exact hCoeff (ι.injective (h'.trans (map_zero ι).symm))

theorem offset_degree {n : ℕ} (ι : R →+* K) (P : MvPolynomial (Fin n) R) (d : ℕ)
    (hDegree : ∀ s ∈ P.support, (∑ i, s i) ≤ d) (b : K) :
    ∀ s ∈ (MvPolynomial.map ι P+MvPolynomial.C b).support, (∑ i, s i) ≤ d := by
  classical
  intro s hs
  by_cases hz : s=0
  · simp [hz]
  · apply hDegree s
    have hn := MvPolynomial.mem_support_iff.mp hs
    rw [MvPolynomial.coeff_add,MvPolynomial.coeff_map,MvPolynomial.coeff_C,if_neg hz,add_zero] at hn
    exact MvPolynomial.mem_support_iff.mpr (fun h => hn (by rw [h,map_zero]))

/-- For every fixed earlier-trial offset, at most half of the
unshifted power samples can cancel the nonzero component difference.
The condition 2*d ≤ S is precisely the manuscript's grid-size bound. -/
theorem offset_trial_half_bound {n : ℕ} (ι : R →+* K) (P : MvPolynomial (Fin n) R)
    (s : Fin n →₀ ℕ) (hs : s ≠ 0) (hCoeff : MvPolynomial.coeff s P ≠ 0)
    (d S : ℕ) (hS : 0 < S) (hLarge : 2*d ≤ S)
    (hDegree : ∀ t ∈ P.support, (∑ i, t i) ≤ d)
    (x : Fin S → K) (hx : Function.Injective x) (b : K) :
    2*Nat.card {a : Fin n → Fin S //
        MvPolynomial.eval (x ∘ a) (MvPolynomial.map ι P)+b=0} ≤ S^n := by
  let Q := MvPolynomial.map ι P+MvPolynomial.C b
  have hQ : Q ≠ 0 := offset_polynomial_nonzero ι P s hs hCoeff b
  have hb := GridPoly.mv_grid_bound x hx n d Q hQ (offset_degree ι P d hDegree b)
  have hC : S*Nat.card {a : Fin n → Fin S //
        MvPolynomial.eval (x ∘ a) (MvPolynomial.map ι P)+b=0} ≤ d*S^n := by
    simpa [Q,Fintype.card_fin] using hb
  have hh := Nat.mul_le_mul_left 2 hC
  have h' : S*(2*Nat.card {a : Fin n → Fin S //
        MvPolynomial.eval (x ∘ a) (MvPolynomial.map ι P)+b=0}) ≤ S*S^n := by
    calc
      _ = 2*(S*Nat.card {a : Fin n → Fin S //
        MvPolynomial.eval (x ∘ a) (MvPolynomial.map ι P)+b=0}) := by ac_rfl
      _ ≤ 2*(d*S^n) := hh
      _ = (2*d)*S^n := by ring
      _ ≤ S*S^n := Nat.mul_le_mul_right _ hLarge
  exact Nat.le_of_mul_le_mul_left h' hS

/-- The S powers used for sampling are distinct in the fraction
field of the univariate polynomial ring. -/
theorem indeterminate_powers_injective :
    Function.Injective (fun i : ℕ => (algebraMap R[X] (FractionRing R[X]) Polynomial.X)^i) := by
  intro i j h
  rw [← map_pow,← map_pow] at h
  have hEq := (IsFractionRing.injective R[X] (FractionRing R[X])) h
  have hDeg := congrArg Polynomial.natDegree hEq
  simpa only [Polynomial.natDegree_X_pow] using hDeg

end Saf.Scalar
