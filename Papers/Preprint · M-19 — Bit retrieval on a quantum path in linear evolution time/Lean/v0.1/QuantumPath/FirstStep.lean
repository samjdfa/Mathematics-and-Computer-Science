import Mathlib

namespace QuantumPath

open scoped BigOperators

variable {S : Type} [Fintype S]

def costIterate (P : Matrix S S ℝ) (c : S → ℝ) : Nat → S → ℝ
  | 0 => c
  | n + 1 => P.mulVec (costIterate P c n)

/-- A positive weight with one-step contraction controls all iterated
non-target costs, including signed costs for the uniqueness proof. -/
theorem costIterate_bound (P : Matrix S S ℝ) (nonnegative : ∀ i j, 0 ≤ P i j)
    (φ : S → ℝ) {rho M : ℝ} (hρ : 0 ≤ rho) (hM : 0 ≤ M)
    (contraction : ∀ i, P.mulVec φ i ≤ rho * φ i)
    (c : S → ℝ) (bound : ∀ i, |c i| ≤ M * φ i) (n : Nat) (i : S) :
    |costIterate P c n i| ≤ (M * rho ^ n) * φ i := by
  induction n generalizing i with
  | zero => simpa [costIterate] using bound i
  | succ n ih =>
    calc
      _ ≤ ∑ j, P i j * |costIterate P c n j| := by
        simp only [costIterate, Matrix.mulVec, dotProduct]
        simpa only [abs_mul, abs_of_nonneg (nonnegative i _)] using
          abs_sum_le_sum_abs (fun j => P i j * costIterate P c n j) Finset.univ
      _ ≤ ∑ j, P i j * ((M * rho ^ n) * φ j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (nonnegative i j)
      _ = (M * rho ^ n) * P.mulVec φ i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ (M * rho ^ n) * (rho * φ i) :=
        mul_le_mul_of_nonneg_left (contraction i) (mul_nonneg hM (pow_nonneg hρ _))
      _ = _ := by rw [pow_succ]; ring

noncomputable def totalCost (P : Matrix S S ℝ) (c : S → ℝ) (i : S) : ℝ :=
  ∑' n, costIterate P c n i

private theorem costSummable (P : Matrix S S ℝ) (nonnegative : ∀ i j, 0 ≤ P i j)
    (φ : S → ℝ) {rho M : ℝ} (hρ : 0 ≤ rho) (strict : rho < 1) (hM : 0 ≤ M)
    (contraction : ∀ i, P.mulVec φ i ≤ rho * φ i)
    (c : S → ℝ) (bound : ∀ i, |c i| ≤ M * φ i) (i : S) :
    Summable (fun n => costIterate P c n i) := by
  have geom : Summable (fun n : Nat => rho ^ n) := by
    first | exact summable_geometric_of_lt_one hρ strict | exact?
  have major : Summable (fun n : Nat => (M * rho ^ n) * φ i) :=
    (geom.mul_left M).mul_right (φ i)
  exact Summable.of_norm_bounded major (fun n => by
    simpa only [Real.norm_eq_abs] using
      costIterate_bound P nonnegative φ hρ hM contraction c bound n i)

/-- First-step conditioning for the two finite systems in the supplement.
Choose the time charges or the constant-one measurement charges for c. -/
theorem totalCost_first_step (P : Matrix S S ℝ) (nonnegative : ∀ i j, 0 ≤ P i j)
    (φ : S → ℝ) {rho M : ℝ} (hρ : 0 ≤ rho) (strict : rho < 1) (hM : 0 ≤ M)
    (contraction : ∀ i, P.mulVec φ i ≤ rho * φ i)
    (c : S → ℝ) (bound : ∀ i, |c i| ≤ M * φ i) (i : S) :
    totalCost P c i = c i + P.mulVec (totalCost P c) i := by
  have sum (j : S) := costSummable P nonnegative φ hρ strict hM contraction c bound j
  have split :
      (∑' n : Nat, costIterate P c n i) = costIterate P c 0 i +
        ∑' n : Nat, costIterate P c (n + 1) i := by
    first | exact (sum i).tsum_eq_zero_add | exact?
  have interchange :
      (∑' n : Nat, ∑ j, P i j * costIterate P c n j) =
        ∑ j, ∑' n : Nat, P i j * costIterate P c n j := by
    first | exact tsum_finset_sum (fun j _ => (sum j).mul_left _) | exact?
  unfold totalCost
  rw [split]
  simp only [costIterate, Matrix.mulVec, dotProduct, interchange, tsum_mul_left]

/-- A positive contracting weight also gives uniqueness of any first-step
solution, without a separate matrix inversion assumption. -/
theorem first_step_unique (P : Matrix S S ℝ) (nonnegative : ∀ i j, 0 ≤ P i j)
    (φ : S → ℝ) (positive : ∀ i, 0 < φ i) {rho : ℝ}
    (hρ : 0 ≤ rho) (strict : rho < 1) (contraction : ∀ i, P.mulVec φ i ≤ rho * φ i)
    (c x y : S → ℝ)
    (hx : ∀ i, x i = c i + P.mulVec x i) (hy : ∀ i, y i = c i + P.mulVec y i) :
    x = y := by
  classical
  let d := fun i => x i - y i
  let M := ∑ i, |d i| / φ i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (positive i).le
  have bound (i : S) : |d i| ≤ M * φ i := (div_le_iff₀ (positive i)).mp
    (Finset.single_le_sum (fun j _ => div_nonneg (abs_nonneg _) (positive j).le)
      (Finset.mem_univ i))
  have fixed : P.mulVec d = d := by
    funext i
    have diff : P.mulVec d i = P.mulVec x i - P.mulVec y i := by
      simp [Matrix.mulVec, dotProduct, d, mul_sub, Finset.sum_sub_distrib]
    rw [diff]
    dsimp [d]
    linarith only [hx i, hy i]
  have iterate (n : Nat) : costIterate P d n = d := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext i
      rw [costIterate, ih, fixed]
  funext i
  have small (n : Nat) : |d i| ≤ (M * rho ^ n) * φ i := by
    have h := costIterate_bound P nonnegative φ hρ hM contraction d bound n i
    rwa [iterate] at h
  have powers : Filter.Tendsto (fun n : Nat => rho ^ n) Filter.atTop (nhds 0) := by
    first | exact tendsto_pow_atTop_nhds_zero_of_lt_one hρ strict | exact?
  have zeroLimit : Filter.Tendsto (fun n => (M * rho ^ n) * φ i) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds.mul powers).mul_const (φ i) :
      Filter.Tendsto (fun n => (M * rho ^ n) * φ i) Filter.atTop (nhds ((M * 0) * φ i)))
  have absZero : |d i| ≤ 0 := le_of_tendsto zeroLimit (Filter.Eventually.of_forall small)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm absZero (abs_nonneg _)))

end QuantumPath
