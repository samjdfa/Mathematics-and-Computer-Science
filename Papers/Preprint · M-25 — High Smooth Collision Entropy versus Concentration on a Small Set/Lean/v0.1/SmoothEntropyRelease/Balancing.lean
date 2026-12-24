import SmoothEntropyRelease.Overlap

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

variable {X : Type*} [Fintype X]

structure DoublyStochastic (M : X → X → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ M i j
  row : ∀ i, ∑ j, M i j = 1
  column : ∀ j, ∑ i, M i j = 1

def transport (M : X → X → ℝ) (p : X → ℝ) : X → ℝ :=
  fun i => ∑ j, M i j * p j

theorem transport_probability [DecidableEq X] {M : X → X → ℝ} (hM : DoublyStochastic M)
    {p : X → ℝ} (hp : probability p) : probability (transport M p) := by
  refine ⟨fun i => sum_nonneg fun j _ => mul_nonneg (hM.nonneg i j) (hp.1 j), ?_⟩
  unfold transport
  rw [sum_comm]
  simp only [← sum_mul, hM.column, one_mul]
  exact hp.2

theorem variation_transport_le {M : X → X → ℝ} (hM : DoublyStochastic M)
    (p q : X → ℝ) :
    totalVariationMass (transport M p) (transport M q) ≤ totalVariationMass p q := by
  unfold totalVariationMass
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ i, ∑ j, M i j * |q j - p j| := by
      apply sum_le_sum
      intro i _
      unfold transport
      rw [← sum_sub_distrib]
      simp_rw [← mul_sub]
      calc
        _ ≤ ∑ j, |M i j * (q j - p j)| := abs_sum_le_sum_abs _ _
        _ = _ := sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hM.nonneg i j)]
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_mul, hM.column, one_mul]

private theorem row_variance {M : X → X → ℝ} (hM : DoublyStochastic M)
    (q : X → ℝ) (i : X) :
    transport M q i ^ 2 ≤ ∑ j, M i j * q j ^ 2 := by
  let mean := transport M q i
  have hpos : 0 ≤ ∑ j, M i j * (q j - mean) ^ 2 :=
    sum_nonneg fun j _ => mul_nonneg (hM.nonneg i j) (sq_nonneg _)
  have splitTerm (j : X) :
      M i j * (q j - mean) ^ 2 =
        M i j * q j ^ 2 - (M i j * q j) * (2 * mean) + M i j * mean ^ 2 := by ring
  simp_rw [splitTerm, sum_add_distrib, sum_sub_distrib, ← sum_mul, hM.row, one_mul] at hpos
  change 0 ≤ (∑ j, M i j * q j ^ 2) - mean * (2 * mean) + mean ^ 2 at hpos
  change mean ^ 2 ≤ _
  nlinarith only [hpos]

theorem collision_transport_le {M : X → X → ℝ} (hM : DoublyStochastic M)
    (q : X → ℝ) : collisionMass (transport M q) ≤ collisionMass q := by
  unfold collisionMass
  calc
    _ ≤ ∑ i, ∑ j, M i j * q j ^ 2 :=
      sum_le_sum fun i _ => row_variance hM q i
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_mul, hM.column, one_mul]

/-- The high condition is preserved by any doubly stochastic map. -/
theorem transport_high [DecidableEq X] {M : X → X → ℝ} (hM : DoublyStochastic M)
    (p : X → ℝ) {R c : ℝ}
    (high : ∃ q, probability q ∧ totalVariationMass p q ≤ R ∧ collisionMass q ≤ c) :
    ∃ q, probability q ∧ totalVariationMass (transport M p) q ≤ R ∧ collisionMass q ≤ c := by
  obtain ⟨q, hq, hd, hc⟩ := high
  exact ⟨transport M q, transport_probability hM hq,
    (variation_transport_le hM p q).trans hd, (collision_transport_le hM q).trans hc⟩

section Move

variable [DecidableEq X]

def mixPermutation (θ : ℝ) (e : Equiv.Perm X) (i j : X) : ℝ :=
  (if i = j then 1 - θ else 0) + (if e i = j then θ else 0)

theorem mixPermutation_doublyStochastic {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (e : Equiv.Perm X) : DoublyStochastic (mixPermutation θ e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    apply add_nonneg
    · split <;> linarith
    · split <;> linarith
  · intro i
    simp [mixPermutation, sum_add_distrib]
  · intro j
    have he (i : X) : e i = j ↔ i = e.symm j := by
      constructor
      · intro h
        rw [← h, e.symm_apply_apply]
      · intro h
        subst i
        simp
    simp [mixPermutation, sum_add_distrib, he]

theorem transport_mixPermutation (θ : ℝ) (e : Equiv.Perm X) (p : X → ℝ) (i : X) :
    transport (mixPermutation θ e) p i = (1 - θ) * p i + θ * p (e i) := by
  unfold transport mixPermutation
  simp only [add_mul, sum_add_distrib]
  have hterm (u : X) (a : ℝ) :
      (∑ j, (if u = j then a else 0) * p j) = a * p u := by
    rw [sum_eq_single_of_mem u (mem_univ u)]
    · simp
    · intro j _ h
      simp [Ne.symm h]
  rw [hterm, hterm]

def transferred (h : X → ℕ) (i j : X) : X → ℕ :=
  fun k => if k = i then h k - 1 else if k = j then h k + 1 else h k

/-- A balancing move is precisely the mixture of the identity and the
two-coordinate swap with weight (1/(h_i-h_j)) on the swap. -/
theorem transferred_is_transport (h : X → ℕ) {i j : X} (hne : i ≠ j)
    (hgap : h j + 2 ≤ h i) :
    let θ := 1 / ((h i : ℝ) - (h j : ℝ))
    DoublyStochastic (mixPermutation θ (Equiv.swap i j)) ∧
      transport (mixPermutation θ (Equiv.swap i j)) (fun k => (h k : ℝ)) =
        fun k => (transferred h i j k : ℝ) := by
  dsimp only
  let d := (h i : ℝ) - (h j : ℝ)
  have hgap' : (h j : ℝ) + 2 ≤ (h i : ℝ) := by exact_mod_cast hgap
  have hd : 0 < d := by dsimp [d]; linarith
  have hθ : 0 ≤ 1 / d := by positivity
  have hθ' : 1 / d ≤ 1 := (div_le_iff₀ hd).2 (by dsimp [d]; linarith)
  refine ⟨mixPermutation_doublyStochastic hθ hθ' _, ?_⟩
  funext k
  change transport (mixPermutation (1 / d) (Equiv.swap i j)) (fun k => (h k : ℝ)) k = _
  rw [transport_mixPermutation]
  by_cases hki : k = i
  · subst k
    simp only [Equiv.swap_apply_left, transferred, if_pos rfl, if_pos True.intro]
    rw [Nat.cast_sub (by omega : 1 ≤ h i), Nat.cast_one]
    dsimp [d]
    field_simp [show (h i : ℝ) - h j ≠ 0 by exact hd.ne'] <;> ring
  · by_cases hkj : k = j
    · subst k
      simp only [Equiv.swap_apply_right, transferred, if_neg hki, if_pos rfl,
        if_pos True.intro, Nat.cast_add, Nat.cast_one]
      dsimp [d]
      field_simp [show (h i : ℝ) - h j ≠ 0 by exact hd.ne'] <;> ring
    · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
      simp only [transferred, if_neg hki, if_neg hkj]
      ring

/-- The integer sum of squares strictly descends by at least two in
each balancing step. -/
theorem transferred_squares_decrease (h : X → ℕ) {i j : X} (hne : i ≠ j)
    (hgap : h j + 2 ≤ h i) :
    (∑ k, transferred h i j k ^ 2) < ∑ k, h k ^ 2 := by
  classical
  have hpoint (k : X) :
      (transferred h i j k : ℤ) ^ 2 =
      (h k : ℤ) ^ 2 + (if k = i then 1 - 2 * (h i : ℤ) else 0) +
        (if k = j then 1 + 2 * (h j : ℤ) else 0) := by
    by_cases hi : k = i
    · subst k
      simp only [transferred, if_pos rfl, if_pos True.intro, if_neg hne, add_zero]
      rw [Nat.cast_sub (by omega : 1 ≤ h i), Nat.cast_one]
      ring
    · by_cases hj : k = j
      · subst k
        simp only [transferred, if_neg hi, if_pos rfl, if_pos True.intro, Nat.cast_add,
          Nat.cast_one, add_zero]
        ring
      · simp [transferred, hi, hj]
  have hs :
      (∑ k, (transferred h i j k : ℤ) ^ 2) =
        (∑ k, (h k : ℤ) ^ 2) + (1 - 2 * (h i : ℤ)) + (1 + 2 * (h j : ℤ)) := by
    simp_rw [hpoint, sum_add_distrib]
    simp
  have hg : (h j : ℤ) + 2 ≤ (h i : ℤ) := by exact_mod_cast hgap
  have ht : (∑ k, (transferred h i j k : ℤ) ^ 2) < ∑ k, (h k : ℤ) ^ 2 := by linarith
  exact_mod_cast ht

end Move

end
end SmoothEntropyRelease
