import P2_GroupLabelProximity.Proofs.PrimePower

namespace BasisExchange.P2

open Finset

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Restricting an incidence vector of a rank-r basis to distinct rows
does not increase its squared Euclidean norm. -/
theorem projected_incidence_norm_sq {n : ℕ} (rows : Fin n ↪ E) (T : Finset E) :
    ∑ i, (incidence T (rows i) : ℝ) ^ 2 ≤ T.card := by
  classical
  let I : Finset (Fin n) := univ.filter fun i => rows i ∈ T
  have sub : I.image rows ⊆ T := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2
  have card : I.card ≤ T.card := by
    have h := card_le_card sub
    simpa only [card_image_of_injective _ rows.injective] using h
  calc
    _ = (I.card : ℝ) := by
      simp only [I, incidence]
      have sq (i : Fin n) : (↑(if rows i ∈ T then (1 : ℤ) else 0) : ℝ) ^ 2 =
          if rows i ∈ T then 1 else 0 := by split <;> norm_num
      simp only [sq, ← sum_filter]
      simp
    _ ≤ _ := by exact_mod_cast card

/-- Hadamard's bound for incidence minors reduces to an integer bound
with no fractional exponent in the conclusion. -/
theorem incidence_minor_bound {n r : ℕ} (rankPositive : 0 < r) (width : n ≤ 2 * r)
    (rows : Fin n ↪ E) (columns : Fin n → Finset E) (rank : ∀ j, (columns j).card = r)
    (D : ℤ)
    (hadamard : (D.natAbs : ℝ) ≤ ∏ j, Real.sqrt (∑ i, (incidence (columns j) (rows i) : ℝ) ^ 2)) :
    D.natAbs ≤ r ^ r := by
  classical
  have norms (j : Fin n) : Real.sqrt (∑ i, (incidence (columns j) (rows i) : ℝ) ^ 2)
      ≤ Real.sqrt r := by
    apply Real.sqrt_le_sqrt
    simpa only [rank j] using projected_incidence_norm_sq rows (columns j)
  have prodBound : (D.natAbs : ℝ) ≤ (Real.sqrt r) ^ n := by
    apply hadamard.trans
    calc
      _ ≤ ∏ _j : Fin n, Real.sqrt r := prod_le_prod
        (fun _ _ => Real.sqrt_nonneg _) (fun j _ => norms j)
      _ = _ := by simp
  have root : 1 ≤ Real.sqrt (r : ℝ) := by
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast rankPositive
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hr
  have bound : (D.natAbs : ℝ) ≤ (r : ℝ) ^ r := by
    calc
      _ ≤ (Real.sqrt r) ^ n := prodBound
      _ ≤ (Real.sqrt r) ^ (2 * r) := pow_le_pow_right₀ root width
      _ = _ := by rw [pow_mul, Real.sq_sqrt (by positivity)]
  exact_mod_cast bound

/-- When the chosen projection columns are genuine incidence vectors,
the determinant size assumption in the first separator case follows
from the Euclidean column estimate and Hadamard's inequality. -/
theorem incidence_separator_bound {n r : ℕ} (positive : 0 < r) (width : n + 1 ≤ 2 * r)
    (rows : Fin (n + 1) ↪ E) (B : Finset E) (hB : B.card = r)
    (T : Fin n → Finset E) (hT : ∀ j, (T j).card = r) {F : Set (E → ℤ)}
    (cleared : ∀ x ∈ F, ∃ d : ℤ, d ≠ 0 ∧ ∃ coeff : Fin n → ℤ,
      d • x = ∑ j, coeff j • incidence (T j))
    (nonzero : (bordered rows (fun j => incidence (T j)) (incidence B)).det ≠ 0)
    (hadamard : ((bordered rows (fun j => incidence (T j)) (incidence B)).det.natAbs : ℝ) ≤
      ∏ j, Real.sqrt (∑ i, (incidence (Fin.cases B T j) (rows i) : ℝ) ^ 2)) :
    ∃ k : ℕ, 0 < k ∧ 2 ^ k ≤ 2 * r ^ r ∧
      ∃ φ : (E → ℤ) →+ ZMod (2 ^ k),
        (∀ x ∈ Submodule.span ℤ F, φ x = 0) ∧ φ (incidence B) ≠ 0 := by
  apply separator_from_nonzero_minor rows (fun j => incidence (T j)) cleared nonzero (r ^ r)
  apply incidence_minor_bound positive width rows (Fin.cases B T)
  · intro j
    cases j using Fin.cases
    · exact hB
    · exact hT _
  · exact hadamard

end BasisExchange.P2
