import QuantumPath.CensoredInformation

namespace QuantumPath

open Set
open scoped BigOperators

private noncomputable def entropySlope (x : ℝ) : ℝ :=
  (Real.log (1-x) - Real.log x) / Real.log 2

private theorem entropySlope_antitone : AntitoneOn entropySlope (Ioo 0 1) := by
  intro x hx y hy xy
  unfold entropySlope
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  exact sub_le_sub (Real.log_le_log (sub_pos.mpr hy.2) (by linarith))
    (Real.log_le_log hx.1 xy)

/-- The tangent bound including both endpoints, where the entropy
itself is continuous but the derivative need not be finite. -/
theorem binaryEntropy_tangent {x p : ℝ} (hx : x ∈ Icc 0 1) (hp : p ∈ Ioo 0 1) :
    binaryEntropy x ≤ binaryEntropy p + entropySlope p * (x-p) := by
  let f (t : ℝ) := binaryEntropy t - entropySlope p * (t-p)
  have cont : Continuous f := continuous_binaryEntropy.sub
    (continuous_const.mul (continuous_id.sub continuous_const))
  have derivative (t : ℝ) (ht : t ∈ Ioo 0 1) :
      HasDerivAt f (entropySlope t - entropySlope p) t := by
    have linear := ((hasDerivAt_id t).sub_const p).const_mul (entropySlope p)
    simpa [f, entropySlope] using (binaryEntropy_derivative ht.1 ht.2).sub linear
  by_cases order : x ≤ p
  · have mono : MonotoneOn f (Icc x p) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cont.continuousOn
      intro t ht
      rw [interior_Icc] at ht
      have mid : t ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans_lt ht.1, ht.2.trans hp.2⟩
      rw [(derivative t mid).deriv]
      exact sub_nonneg.mpr (entropySlope_antitone mid hp ht.2.le)
    have h := mono (show x ∈ Icc x p from ⟨le_rfl, order⟩)
      (show p ∈ Icc x p from ⟨order, le_rfl⟩) order
    dsimp [f] at h
    linarith
  · have order' := le_of_lt (lt_of_not_ge order)
    have anti : AntitoneOn f (Icc p x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) cont.continuousOn
      intro t ht
      rw [interior_Icc] at ht
      have mid : t ∈ Ioo (0 : ℝ) 1 := ⟨hp.1.trans ht.1, ht.2.trans_le hx.2⟩
      rw [(derivative t mid).deriv]
      exact sub_nonpos.mpr (entropySlope_antitone hp mid ht.1.le)
    have h := anti (show p ∈ Icc p x from ⟨le_rfl, order'⟩)
      (show x ∈ Icc p x from ⟨order', le_rfl⟩) order'
    dsimp [f] at h
    linarith

theorem binaryEntropy_symmetry (x : ℝ) : binaryEntropy (1-x) = binaryEntropy x := by
  unfold binaryEntropy
  rw [show 1 - (1 - x) = x by ring, add_comm]

private theorem mean_zero_forces_zero {A : Type} [Fintype A]
    (w x : A → ℝ) (w0 : ∀ i, 0 ≤ w i) (x0 : ∀ i, 0 ≤ x i)
    (zero : ∑ i, w i * x i = 0) (i : A) (wi : 0 < w i) : x i = 0 := by
  have h := Finset.single_le_sum (fun j _ => mul_nonneg (w0 j) (x0 j)) (Finset.mem_univ i)
  rw [zero] at h
  exact le_antisymm (nonpos_of_mul_nonpos_right h wi) (x0 i)

/-- Jensen for binary entropy with arbitrary finite side information.
Weights of zero cause no restrictions on the conditional posterior. -/
theorem binaryEntropy_weighted {A : Type} [Fintype A] (w x : A → ℝ)
    (w0 : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (domain : ∀ i, x i ∈ Icc 0 1) :
    (∑ i, w i * binaryEntropy (x i)) ≤ binaryEntropy (∑ i, w i * x i) := by
  let p := ∑ i, w i * x i
  have p0 : 0 ≤ p := Finset.sum_nonneg fun i _ => mul_nonneg (w0 i) (domain i).1
  have p1 : p ≤ 1 := by
    simpa only [p, mul_one, total] using
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (domain i).2 (w0 i))
  by_cases left : p = 0
  · have eq (i : A) : w i * binaryEntropy (x i) = 0 := by
      by_cases wi : w i = 0
      · simp [wi]
      · rw [mean_zero_forces_zero w x w0 (fun i => (domain i).1) left i
          (lt_of_le_of_ne (w0 i) (Ne.symm wi)), binaryEntropy_zero, mul_zero]
    simp only [eq, Finset.sum_const_zero]
    change 0 ≤ binaryEntropy p
    rw [left, binaryEntropy_zero]
  · by_cases right : p = 1
    · have zero : ∑ i, w i * (1-x i) = 0 := by
        simpa only [mul_sub, mul_one, Finset.sum_sub_distrib, total, ← p, right, sub_self]
      have eq (i : A) : w i * binaryEntropy (x i) = 0 := by
        by_cases wi : w i = 0
        · simp [wi]
        · have xone : x i = 1 := by
            have eq := mean_zero_forces_zero w (fun j => 1-x j) w0
              (fun j => sub_nonneg.mpr (domain j).2) zero i
              (lt_of_le_of_ne (w0 i) (Ne.symm wi))
            linarith
          simpa [xone, binaryEntropy]
      simp only [eq, Finset.sum_const_zero]
      change 0 ≤ binaryEntropy p
      simp [right, binaryEntropy]
    · have inner : p ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne p0 (Ne.symm left), lt_of_le_of_ne p1 right⟩
      calc
        _ ≤ ∑ i, w i * (binaryEntropy p + entropySlope p * (x i-p)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (binaryEntropy_tangent (domain i) inner) (w0 i)
        _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib]
          rw [← Finset.sum_mul, total, one_mul]
          have eq : (∑ i, w i * (entropySlope p * (x i-p))) = 0 := by
            simp only [mul_left_comm (w _) (entropySlope p), ← Finset.mul_sum,
              mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, total, one_mul]
            change entropySlope p * (p-p) = 0
            ring
          rw [eq, add_zero]

/-- The conditional entropy of the true bit given the comparison
transcript is at most the entropy of the *unconditional* decoding
error. Swapping the two labels for an outcome simply complements the
posterior and does not change its entropy. -/
theorem binary_fano {A : Type} [Fintype A] (w posterior : A → ℝ) (answer : A → Bool)
    (w0 : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (domain : ∀ i, posterior i ∈ Icc 0 1) :
    (∑ i, w i * binaryEntropy (posterior i)) ≤
      binaryEntropy (∑ i, w i * if answer i then 1-posterior i else posterior i) := by
  let e (i : A) := if answer i then 1-posterior i else posterior i
  have ed (i : A) : e i ∈ Icc 0 1 := by
    have h := domain i
    cases turn : answer i
    · simpa [e, turn] using h
    · simp only [e, turn, if_true, mem_Icc]
      constructor <;> linarith [h.1, h.2]
  have eq (i : A) : binaryEntropy (e i) = binaryEntropy (posterior i) := by
    cases turn : answer i <;> simp [e, turn, binaryEntropy_symmetry]
  simpa only [eq] using binaryEntropy_weighted w e w0 total ed

theorem conditional_information_from_fano {A : Type} [Fintype A]
    (w posterior : A → ℝ) (answer : A → Bool)
    (w0 : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (domain : ∀ i, posterior i ∈ Icc 0 1) {e : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 1/2)
    (error : (∑ i, w i * if answer i then 1-posterior i else posterior i) ≤ e) :
    1 - binaryEntropy e ≤ 1 - ∑ i, w i * binaryEntropy (posterior i) := by
  have nonnegative : 0 ≤ ∑ i, w i * if answer i then 1-posterior i else posterior i := by
    apply Finset.sum_nonneg
    intro i _
    cases turn : answer i
    · simpa [turn] using mul_nonneg (w0 i) (domain i).1
    · simpa [turn] using mul_nonneg (w0 i) (sub_nonneg.mpr (domain i).2)
  have mono := binaryEntropy_strictMono.monotoneOn
    ⟨nonnegative, error.trans e1⟩ ⟨e0,e1⟩ error
  linarith only [binary_fano w posterior answer w0 total domain, mono]

end QuantumPath
