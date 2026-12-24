import QuantumPath.Commutator

namespace QuantumPath

open scoped BigOperators

theorem weighted_cauchy {V : Type} [Fintype V] (w u : V → ℝ)
    (nonneg : ∀ i, 0 ≤ w i) :
    (∑ i, w i * u i) ^ 2 ≤ (∑ i, w i) * (∑ i, w i * (u i) ^ 2) := by
  have one (i : V) : Real.sqrt (w i) * (Real.sqrt (w i) * u i) = w i * u i := by
    rw [← mul_assoc, Real.mul_self_sqrt (nonneg i)]
  have two (i : V) : (Real.sqrt (w i) * u i) ^ 2 = w i * (u i) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (nonneg i)]
  have h :
      (∑ i ∈ (Finset.univ : Finset V), Real.sqrt (w i) * (Real.sqrt (w i) * u i)) ^ 2 ≤
        (∑ i ∈ (Finset.univ : Finset V), (Real.sqrt (w i)) ^ 2) *
          (∑ i ∈ (Finset.univ : Finset V), (Real.sqrt (w i) * u i) ^ 2) := by
    first
    | exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    | exact?
  simpa only [one, two, Real.sq_sqrt, nonneg] using h

/-- A row and column bound on absolute entries controls the squared
Euclidean norm of matrix multiplication. -/
theorem matrix_euclidean_contraction {V : Type} [Fintype V] (K : Matrix V V ℂ)
    (row : ∀ i, ∑ j, ‖K i j‖ ≤ 1)
    (col : ∀ j, ∑ i, ‖K i j‖ ≤ 1)
    (v : V → ℂ) :
    (∑ i, ‖(K.mulVec v) i‖ ^ 2) ≤ ∑ j, ‖v j‖ ^ 2 := by
  classical
  have rowBound (i : V) :
      ‖(K.mulVec v) i‖ ^ 2 ≤ ∑ j, ‖K i j‖ * ‖v j‖ ^ 2 := by
    have tri : ‖(K.mulVec v) i‖ ≤ ∑ j, ‖K i j‖ * ‖v j‖ := by
      unfold Matrix.mulVec dotProduct
      simpa only [norm_mul] using
        norm_sum_le (Finset.univ : Finset V) (fun j => K i j * v j)
    have nonneg : 0 ≤ ∑ j, ‖K i j‖ * ‖v j‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => by positivity
    calc
      _ ≤ (∑ j, ‖K i j‖ * ‖v j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) tri 2
      _ ≤ (∑ j, ‖K i j‖) * ∑ j, ‖K i j‖ * ‖v j‖ ^ 2 :=
        weighted_cauchy _ _ (fun _ => norm_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right (row i) nonneg
  calc
    _ ≤ ∑ i, ∑ j, ‖K i j‖ * ‖v j‖ ^ 2 := Finset.sum_le_sum fun i _ => rowBound i
    _ = ∑ j, (∑ i, ‖K i j‖) * ‖v j‖ ^ 2 := by rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (col j) (sq_nonneg ‖v j‖)

theorem sqrt_abs_potential_lipschitz (x y target : ℝ) :
    |Real.sqrt |x - target| - Real.sqrt |y - target|| ≤ Real.sqrt |x - y| := by
  have root_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    have h₁ := Real.sq_sqrt ha
    have h₂ := Real.sq_sqrt hb
    have h₃ := Real.sq_sqrt (add_nonneg ha hb)
    have h₄ := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
    by_contra! h
    have h₅ := mul_pos (sub_pos.mpr h)
      (show 0 < Real.sqrt (a + b) + (Real.sqrt a + Real.sqrt b) by
        linarith only [h, Real.sqrt_nonneg a, Real.sqrt_nonneg b])
    nlinarith only [h₁, h₂, h₃, h₄, h₅]
  have compare (x y : ℝ) :
      Real.sqrt |x - target| - Real.sqrt |y - target| ≤ Real.sqrt |x - y| := by
    have tri : |x - target| ≤ |x - y| + |y - target| := by
      convert abs_add_le (x - y) (y - target) using 1 <;> ring
    have h₁ := Real.sqrt_le_sqrt tri
    have h₂ := root_add |x - y| |y - target| (abs_nonneg _) (abs_nonneg _)
    linarith
  apply abs_le.mpr
  refine ⟨?_, compare x y⟩
  have reverse := compare y x
  rw [abs_sub_comm y x] at reverse
  linarith

/-- The commutator of the generator with a diagonal observable that
changes by at most one on adjacent sites has Euclidean operator norm
at most one. This applies to position and to the square-root potential. -/
theorem generator_commutator_contraction (N : ℕ) (f : ℕ → ℝ)
    (local : ∀ i k : Site N, separation i k = 1 → |f k.val - f i.val| ≤ 1)
    (v : Site N → ℂ) :
    (∑ i, ‖((commutator (generator N) (Matrix.diagonal fun j => (f j.val : ℂ))).mulVec v) i‖ ^ 2)
      ≤ ∑ j, ‖v j‖ ^ 2 := by
  let K := commutator (generator N) (Matrix.diagonal fun j => (f j.val : ℂ))
  have entry (i j : Site N) :
      ‖K i j‖ ≤ if separation i j = 1 then (1 / 2 : ℝ) else 0 := by
    dsimp only [K]
    rw [commutator_diag_entry, norm_mul]
    by_cases h : separation i j = 1
    · rw [if_pos h]
      have hlocal := local i j h
      have cast : ‖((f j.val : ℂ) - (f i.val : ℂ))‖ = |f j.val - f i.val| := by
        rw [← Complex.ofReal_sub]
        simp [Real.norm_eq_abs]
      rw [cast]
      simp only [generator, if_pos h]
      have normHalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [normHalf]
      linarith
    · simp [generator, h]
  have degree (i : Site N) :
      (∑ j, if separation i j = 1 then (1 / 2 : ℝ) else 0) ≤ 1 := by
    rw [adjacent_sum (fun _ => (1 / 2 : ℝ)) i]
    split <;> split <;> norm_num
  apply matrix_euclidean_contraction K _ _ v
  · intro i
    exact (Finset.sum_le_sum fun j _ => entry i j).trans (degree i)
  · intro j
    apply le_trans (Finset.sum_le_sum fun i _ => entry i j)
    simpa only [separation_comm _ j] using degree j

end QuantumPath
