import QuantumPath.SummaryRetrievalLower
import QuantumPath.BudgetGuards

namespace QuantumPath

open Filter Set
open scoped Topology

noncomputable def protectedLength (s N : ℕ) : ℕ := ⌈Real.sqrt ((N : ℝ)*((s : ℝ)+1))⌉₊

theorem beta_tendsto_half (s m : ℕ → ℝ) (s0 : ∀ n, 0 ≤ s n) (m0 : ∀ n, 0 < m n)
    (ratio : Tendsto (fun n => s n/m n) atTop (𝓝 0)) :
    Tendsto (fun n => beta (s n) (m n) (s0 n) (m0 n)) atTop (𝓝 (1/2)) := by
  let B := fun n => beta (s n) (m n) (s0 n) (m0 n)
  have range (n : ℕ) : B n ∈ Icc (0 : ℝ) (1/2) := (beta_spec (s0 n) (m0 n)).1
  have h := (tendsto_const_nhds.sub ratio : Tendsto (fun n => 1-s n/m n) atTop (𝓝 (1-0)))
  have entropyLimit : Tendsto (fun n => binaryEntropy (B n)) atTop (𝓝 1) := by
    simpa only [B, (beta_spec _ _).2, sub_zero, max_eq_right zero_le_one] using tendsto_const_nhds.max h
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  by_cases lower : (0 : ℝ) ≤ 1/2-ε
  · have inside : (1/2-ε : ℝ) ∈ Icc 0 (1/2) := ⟨lower, by linarith⟩
    have lt : binaryEntropy (1/2-ε) < 1 := calc
      _ < binaryEntropy (1/2) := binaryEntropy_strictMono inside (by constructor <;> norm_num)
        (by linarith)
      _ = _ := binaryEntropy_half
    filter_upwards [entropyLimit.eventually (Ioi_mem_nhds lt)] with n hn
    have transfer : 1/2-ε < B n := by
      by_contra! bad
      exact (not_lt_of_ge (binaryEntropy_strictMono.monotoneOn (range n) inside bad)) hn
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (range n).2)]
    linarith
  · filter_upwards [] with n
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (range n).2)]
    linarith [(range n).1]

theorem protected_fraction (s : ℕ → ℕ)
    (little : Tendsto (fun N => (s N : ℝ)/N) atTop (𝓝 0)) :
    Tendsto (fun N => (protectedLength (s N) N : ℝ)/N) atTop (𝓝 0) := by
  have small : Tendsto (fun N => ((s N : ℝ)+1)/N) atTop (𝓝 0) := by
    simp only [add_div, one_div]
    simpa using little.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have goal : Tendsto (fun N => Real.sqrt (((s N : ℝ)+1)/N)+(1/(N : ℝ))) atTop (𝓝 0) := by
    simpa [one_div] using (Real.continuous_sqrt.continuousAt.tendsto.comp small).add
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have upper : ∀ᶠ N : ℕ in atTop,
      (protectedLength (s N) N : ℝ)/N ≤ Real.sqrt (((s N : ℝ)+1)/N)+1/(N : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have pos : (0 : ℝ)<N := by exact_mod_cast hN
    let M := Real.sqrt ((N : ℝ)*((s N : ℝ)+1))
    have ceil : (protectedLength (s N) N : ℝ) ≤ M+1 := (Nat.ceil_lt_add_one (by unfold M; positivity)).le
    have eq : M/(N : ℝ) = Real.sqrt (((s N : ℝ)+1)/N) := by
      unfold M
      rw [Real.sqrt_mul pos.le, Real.sqrt_div (by positivity)]
      have root := Real.mul_self_sqrt pos.le
      have nonzero : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.2 pos).ne'
      field_simp [pos.ne', nonzero] <;> nlinarith
    refine (div_le_div_of_nonneg_right ceil pos.le).trans_eq ?_
    rw [add_div, eq]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds goal
    (Eventually.of_forall fun _ => by positivity) upper

theorem summary_to_protected_fraction (s : ℕ → ℕ)
    (little : Tendsto (fun N => (s N : ℝ)/N) atTop (𝓝 0)) :
    Tendsto (fun N => (s N : ℝ)/protectedLength (s N) N) atTop (𝓝 0) := by
  have small : Tendsto (fun N => ((s N : ℝ)+1)/N) atTop (𝓝 0) := by
    simp only [add_div, one_div]
    simpa using little.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have root : Tendsto (fun N => Real.sqrt (((s N : ℝ)+1)/N)) atTop (𝓝 0) := by
    simpa using Real.continuous_sqrt.continuousAt.tendsto.comp small
  have upper : ∀ᶠ N : ℕ in atTop,
      (s N : ℝ)/protectedLength (s N) N ≤ Real.sqrt (((s N : ℝ)+1)/N) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have pos : (0 : ℝ)<N := by exact_mod_cast hN
    let M := Real.sqrt ((N : ℝ)*((s N : ℝ)+1))
    have mp : 0 < M := Real.sqrt_pos.2 (by unfold M; positivity)
    have ceil : M ≤ (protectedLength (s N) N : ℝ) := Nat.le_ceil _
    calc
      _ ≤ ((s N : ℝ)+1)/M :=
        div_le_div_of_nonneg_of_le (by positivity) (by linarith) mp ceil
      _ = _ := by
        unfold M
        rw [Real.sqrt_mul pos.le, Real.sqrt_div (by positivity)]
        have one := Real.mul_self_sqrt (show (0 : ℝ) ≤ (s N : ℝ)+1 by positivity)
        have rn : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.2 pos).ne'
        have rs : Real.sqrt ((s N : ℝ)+1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
        field_simp [rn,rs] <;> nlinarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds root
    (Eventually.of_forall fun _ => by positivity) upper

/-- The asymptotic lower coefficient is 1-2δ for sublinear memory.
The finite input is the threshold bound at m=ceil sqrt(N(s+1)). -/
theorem asymptotic_time_lower (a δ : ℝ) (a0 : 0 < a) (δsmall : δ ≤ 1/2)
    (s : ℕ → ℕ) (sublinear : Tendsto (fun N => (s N : ℝ)/N) atTop (𝓝 0))
    (T : ℕ → ℝ)
    (finiteBound : ∀ᶠ N in atTop, ∃ mpos : (0 : ℝ) < protectedLength (s N) N,
      2*((N : ℝ)-protectedLength (s N) N)/a *
        max 0 (beta (s N) (protectedLength (s N) N) (by positivity) mpos-δ) ≤ T N) :
    ∀ ε > (0 : ℝ), ∀ᶠ N in atTop, (1-2*δ-ε)*(N : ℝ)/a ≤ T N := by
  let m (N : ℕ) := max 1 (protectedLength (s N) N)
  have mp (N : ℕ) : (0 : ℝ)<m N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have mEq : ∀ᶠ N : ℕ in atTop, m N = protectedLength (s N) N := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N pos
    have hp : (0 : ℝ)<N := by exact_mod_cast pos
    have ceil : Real.sqrt ((N : ℝ)*((s N : ℝ)+1)) ≤ protectedLength (s N) N := Nat.le_ceil _
    have positive : 0 < Real.sqrt ((N : ℝ)*((s N : ℝ)+1)) := Real.sqrt_pos.2 (by positivity)
    exact max_eq_right (by exact_mod_cast (positive.trans_le ceil : (0 : ℝ)<protectedLength (s N) N))
  have ratio : Tendsto (fun N => (s N : ℝ)/m N) atTop (𝓝 0) :=
    (summary_to_protected_fraction s sublinear).congr' (mEq.mono fun N eq => by rw [eq])
  have B := beta_tendsto_half (fun N => (s N : ℝ)) (fun N => (m N : ℝ))
    (fun _ => by positivity) mp ratio
  have fraction := protected_fraction s sublinear
  have coeff := ((tendsto_const_nhds.sub fraction).const_mul (2 : ℝ)).mul
    ((tendsto_const_nhds.max (B.sub_const δ)))
  have limit : Tendsto (fun N => 2*(1-(protectedLength (s N) N : ℝ)/N) *
      max 0 (beta (s N) (m N) (by positivity) (mp N)-δ)) atTop (𝓝 (1-2*δ)) := by
    rw [show 1-2*δ = 2*(1-0)*max 0 (1/2-δ) by rw [max_eq_right (by linarith)]; ring]
    exact coeff
  intro ε ep
  have eventual := limit.eventually (Ioi_mem_nhds (show 1-2*δ-ε < 1-2*δ by linarith))
  filter_upwards [eventual, finiteBound, mEq, eventually_gt_atTop (0 : ℕ)] with N h ⟨p,fin⟩ eq npos
  have N0 : (0 : ℝ)<N := by exact_mod_cast npos
  have compare := mul_le_mul_of_nonneg_right h.le (div_nonneg N0.le a0.le)
  have algebra :
      (2*(1-(protectedLength (s N) N : ℝ)/N) *
        max 0 (beta (s N) (m N) (by positivity) (mp N)-δ))*(N/a) =
      2*((N : ℝ)-protectedLength (s N) N)/a *
        max 0 (beta (s N) (protectedLength (s N) N) (by positivity) p-δ) := by
    simp_rw [eq]
    field_simp [N0.ne', a0.ne'] <;> ring
  rw [algebra] at compare
  exact (by simpa only [mul_div_assoc] using compare.trans fin)

end QuantumPath
