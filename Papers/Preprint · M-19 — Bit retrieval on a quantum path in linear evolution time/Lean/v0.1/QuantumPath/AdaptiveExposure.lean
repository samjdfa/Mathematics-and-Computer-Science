import QuantumPath.PublicInformation
import QuantumPath.Exposure

namespace QuantumPath

open scoped BigOperators

variable {Ω C : Type} [Fintype Ω] [Fintype C]

noncomputable def bornPosition (N : ℕ) (b j : Site N) (z : ℝ) : ℝ :=
  ‖spectralFlow N z j b‖^2

theorem bornPosition_total (N : ℕ) (b : Site N) (z : ℝ) :
    ∑ j, bornPosition N b j z = 1 := by
  simpa only [bornPosition, ← amplitudeSeries_spectral] using amplitudeSeries_mass N z b

/-- At the start of a wait, the history fixes its site and duration.
The joint law with the next site uses precisely the Born position
row. This expresses adaptive choice *before* the next measurement. -/
structure RoundHistory (Ω C : Type) [Fintype Ω] [Fintype C] (N : ℕ) (p : Ω → ℝ) where
  before : Ω → C
  from : C → Site N
  wait : C → ℝ
  wait_nonneg : ∀ c, 0 ≤ wait c
  next : Ω → Site N
  mass : C → ℝ
  mass_nonneg : ∀ c, 0 ≤ mass c
  joint : ∀ c j, (∑ ω, if before ω = c ∧ next ω = j then p ω else 0) =
    mass c * bornPosition N (from c) j (wait c)

namespace RoundHistory

variable {N : ℕ} {p : Ω → ℝ} (R : RoundHistory Ω C N p)

theorem sum_factor (f : C → Site N → ℝ) :
    ∑ ω, p ω*f (R.before ω) (R.next ω) =
      ∑ c, ∑ j, R.mass c*bornPosition N (R.from c) j (R.wait c)*f c j := by
  classical
  simp only [← R.joint, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Site N)))]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.sum_eq_single (R.before ω)]
  · simp only [true_and]
    rw [Finset.sum_eq_single (R.next ω)]
    · simp
    · intro j _ ne
      simp [Ne.symm ne]
    · simp
  · intro c _ ne
    simp [Ne.symm ne]
  · simp

theorem conditional_displacement :
    ∑ ω, p ω*|(R.next ω).val - ((R.from (R.before ω)).val : ℝ)| ≤
      ∑ ω, p ω*R.wait (R.before ω) := by
  classical
  rw [R.sum_factor (fun c j => |(j.val : ℝ)-(R.from c).val|),
    R.sum_factor (fun c _ => R.wait c)]
  apply Finset.sum_le_sum
  intro c _
  have h := (finite_path_displacement N (R.from c) (R.wait_nonneg c)).2
  simp only [← amplitudeSeries_spectral, bornPosition] at *
  rw [show (∑ j, R.mass c*‖amplitudeSeries N (generator N) (R.wait c) j (R.from c)‖^2 *
      |(j.val : ℝ)-(R.from c).val|) =
      R.mass c * (∑ j, ‖amplitudeSeries N (generator N) (R.wait c) j (R.from c)‖^2 *
        |(j.val : ℝ)-(R.from c).val|) by simp only [Finset.mul_sum, mul_assoc],
    show (∑ j, R.mass c*‖amplitudeSeries N (generator N) (R.wait c) j (R.from c)‖^2 * R.wait c) =
      R.mass c*R.wait c by simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
        amplitudeSeries_mass, one_mul]]
  exact mul_le_mul_of_nonneg_left h (R.mass_nonneg c)

end RoundHistory

/-- The adaptive exposure bound instantiated with the conditional
quantum position laws. The per-round histories and chosen waits may
depend on the preceding measurements, reads, and workspace outcomes. -/
theorem adaptive_quantum_exposure {N K : ℕ} (p : Ω → ℝ)
    (p0 : ∀ ω, 0 ≤ p ω) (total : ∑ ω, p ω = 1)
    (position : Ω → ℕ → Site N) (wait : Ω → ℕ → ℝ)
    (a r : ℝ) (a0 : 0 < a) (r0 : 0 < r)
    (rounds : ∀ j < K, ∃ R : RoundHistory Ω C N p,
      (∀ ω, R.from (R.before ω) = position ω j) ∧
      (∀ ω, R.next ω = position ω (j+1)) ∧
      (∀ ω, R.wait (R.before ω) = a*wait ω j)) :
    (∑ ω, if ∃ k ≤ K, r ≤ |((position ω k).val : ℝ)-(position ω 0).val|
      then p ω else 0) ≤
      min 1 (a*(∑ ω, p ω*∑ j ∈ Finset.range K, wait ω j)/r) := by
  apply exposure_le_cost p (fun ω n => (position ω n).val) wait K a r r0 p0 total
  intro j hj
  obtain ⟨R, source, destination, charge⟩ := rounds j hj
  have le := R.conditional_displacement
  simp only [source, destination, charge] at le
  calc
    _ ≤ ∑ ω, p ω*(a*wait ω j) := le
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _; ring

end QuantumPath
