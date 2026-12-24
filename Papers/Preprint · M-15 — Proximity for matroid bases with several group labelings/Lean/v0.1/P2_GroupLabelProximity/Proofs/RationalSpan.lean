import P2_GroupLabelProximity.Proofs.MinorBounds

namespace BasisExchange.P2

open Finset

variable {E : Type} {n : ℕ}

def rationalCombination (columns : Fin n → E → ℤ) (c : Fin n → ℚ) (x : E) : ℚ :=
  ∑ i, c i * (columns i x : ℚ)

/-- A common positive denominator turns a rational span relation among
integer columns into an integer relation. -/
theorem clear_span_denominators (columns : Fin n → E → ℤ) (v : E → ℤ)
    (c : Fin n → ℚ) (relation : ∀ x, (v x : ℚ) = rationalCombination columns c x) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ coeff : Fin n → ℤ, d • v = ∑ i, coeff i • columns i := by
  classical
  let D : ℕ := ∏ i : Fin n, (c i).den
  have denNe (i : Fin n) : (c i).den ≠ 0 := by
    first | exact (c i).den_nz | exact (c i).den_ne_zero | exact?
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr fun i _ => denNe i
  have divisor (i : Fin n) : (c i).den ∣ D := by
    first | exact dvd_prod_of_mem _ (mem_univ i) | exact?
  choose f hf using divisor
  let coeff (i : Fin n) : ℤ := (c i).num * (f i : ℤ)
  have coefficient (i : Fin n) : (D : ℚ) * c i = (coeff i : ℚ) := by
    have den : ((c i).den : ℚ) ≠ 0 := by exact_mod_cast denNe i
    have eq : (D : ℚ) = ((c i).den : ℚ) * (f i : ℚ) := by exact_mod_cast hf i
    rw [eq]
    have rational : ((c i).num : ℚ) / ((c i).den : ℚ) = c i := by
      first | exact Rat.num_div_den _ | exact?
    rw [← rational]
    push_cast [coeff]
    field_simp [den] <;> ring
  refine ⟨(D : ℤ), by exact_mod_cast hD, coeff, ?_⟩
  funext x
  have lifted : (D : ℚ) * (v x : ℚ) = ∑ i, (coeff i : ℚ) * (columns i x : ℚ) := by
    rw [relation x, rationalCombination, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, coefficient]
  simp only [Pi.smul_apply, Finset.sum_apply, zsmul_eq_mul]
  exact_mod_cast lifted

/-- With an invertible square minor, the row projection is injective on
the span of the chosen rational columns. -/
theorem minor_projection_injective (rows : Fin n → E) (columns : Fin n → E → ℤ)
    (invertible : IsUnit (fun i j => (columns j (rows i) : ℚ) : Matrix (Fin n) (Fin n) ℚ).det)
    {c d : Fin n → ℚ}
    (same : ∀ i, rationalCombination columns c (rows i) =
      rationalCombination columns d (rows i)) : c = d := by
  classical
  let Q : Matrix (Fin n) (Fin n) ℚ := fun i j => columns j (rows i)
  have eq : Q.mulVec c = Q.mulVec d := by
    funext i
    simpa [Matrix.mulVec, dotProduct, Q, rationalCombination, mul_comm] using same i
  have result := congrArg (fun z => Q⁻¹.mulVec z) eq
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul Q invertible, Matrix.one_mulVec, Matrix.one_mulVec] at result
  exact result

/-- Preserve the required nonmembership in the projected integral span
using the square minor, provided all the vectors in question have the
indicated rational combinations. -/
theorem integral_projection_separates (rows : Fin n → E) (columns : Fin n → E → ℤ)
    (invertible : IsUnit (fun i j => (columns j (rows i) : ℚ) : Matrix (Fin n) (Fin n) ℚ).det)
    {L : Submodule ℤ (E → ℤ)} {v : E → ℤ}
    (all : ∀ x ∈ L, ∃ c, ∀ e, (x e : ℚ) = rationalCombination columns c e)
    (hv : ∃ c, ∀ e, (v e : ℚ) = rationalCombination columns c e)
    (outside : v ∉ L) :
    let π : (E → ℤ) →ₗ[ℤ] (Fin n → ℤ) :=
      { toFun := fun x i => x (rows i)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    (fun i => v (rows i)) ∉ L.map π := by
  rintro ⟨x, hx, eq⟩
  obtain ⟨c, hc⟩ := all x hx
  obtain ⟨d, hd⟩ := hv
  have same : ∀ i, rationalCombination columns c (rows i) =
      rationalCombination columns d (rows i) := by
    intro i
    rw [← hc, ← hd]
    exact_mod_cast congrFun eq i
  have coeff := minor_projection_injective rows columns invertible same
  apply outside
  have vectors : x = v := by
    funext e
    have ce : (x e : ℚ) = (v e : ℚ) := by rw [hc, hd, coeff]
    exact_mod_cast ce
  simpa only [vectors] using hx

end BasisExchange.P2
