import QuantumPath.DilatedHolevo

namespace QuantumPath

open scoped BigOperators ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H]

/-- A finite experiment records observations and local reads as
separate actions. The instrument can depend on all earlier branches.
There is no access to the bits except through the read constructor. -/
inductive QueryTree (H : Type) [Fintype H] [DecidableEq H]
  | answer (bit : Bool)
  | observe (site : ℕ) (next : QueryTree H)
  | read (site : ℕ) (next : Bool → QueryTree H)
  | instrument (n : ℕ) (K : Fin n → Matrix H H ℂ)
      (closed : ∑ i, (K i).conjTranspose*K i = 1)
      (branch : Fin n → QueryTree H)

namespace QueryTree

/-- Local reads are only at the observed site. An instrument edge may
change which observation will be reported next, but cannot perform
a read at another site. -/
def Local : QueryTree H → ℕ → Prop
  | .answer _, _ => True
  | .observe j t, _ => t.Local j
  | .read j t, site => j = site ∧ ∀ b, (t b).Local site
  | .instrument _ _ _ t, site => ∀ i, (t i).Local site

def execute (bits : ℕ → Bool) : QueryTree H → Decoder H
  | .answer b => .answer b
  | .observe _ t => t.execute bits
  | .read i t => (t (bits i)).execute bits
  | .instrument n K h t => .instrument n K h (fun i => (t i).execute bits)

def censored (m : ℕ) (suffix : ℕ → Bool) : QueryTree H → Decoder H
  | .answer b => .answer b
  | .observe i t => if i ≤ m then .censor else t.censored m suffix
  | .read i t => (t (suffix i)).censored m suffix
  | .instrument n K h t => .instrument n K h (fun i => (t i).censored m suffix)

noncomputable def massUntil (m : ℕ) (bits : ℕ → Bool) (accept : Bool) :
    QueryTree H → Matrix H H ℂ → ℂ × ℂ
  | .answer b, ρ => (if b = accept then ρ.trace else 0, 0)
  | .observe j t, ρ => if j ≤ m then (0, ρ.trace) else t.massUntil m bits accept ρ
  | .read i t, ρ => (t (bits i)).massUntil m bits accept ρ
  | .instrument _ K _ t, ρ =>
    (∑ i, ((t i).massUntil m bits accept (K i*ρ*(K i).conjTranspose)).1,
     ∑ i, ((t i).massUntil m bits accept (K i*ρ*(K i).conjTranspose)).2)

/-- The suffix-only replay has the same uncensored branch probabilities
until first exposure, plus half of the unconditional exposure mass.
The initial site is assumed outside the protected prefix. -/
theorem replay_censored (m : ℕ) (bits suffix : ℕ → Bool)
    (agree : ∀ i, m < i → bits i = suffix i) (accept : Bool)
    (T : QueryTree H) (site : ℕ) (outside : m < site) (local : T.Local site) (ρ : Matrix H H ℂ) :
    (T.censored m suffix).probability accept ρ =
      (T.massUntil m bits accept ρ).1 + (1/2 : ℂ)*(T.massUntil m bits accept ρ).2 := by
  induction T generalizing site ρ with
  | answer b => simp [censored, massUntil, Decoder.probability]
  | observe i t ih =>
    change t.Local i at local
    by_cases hit : i ≤ m
    · simp [censored, massUntil, hit, Decoder.probability]
    · simp only [censored, massUntil, if_neg hit]
      exact ih i (lt_of_not_ge hit) local ρ
  | read i t ih =>
    obtain ⟨eq, loc⟩ := local
    subst i
    simp only [censored, massUntil, agree site outside]
    exact ih _ site outside (loc _) ρ
  | instrument n K h t ih =>
    change ∀ i, (t i).Local site at local
    simp only [censored, massUntil, Decoder.probability, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => ih i site outside (local i) _)

def Positive (ρ : Matrix H H ℂ) : Prop :=
  ∀ v : H → ℂ, 0 ≤ (energyPair v (ρ.mulVec v)).re

theorem positive_branch {ρ : Matrix H H ℂ} (h : Positive ρ) (K : Matrix H H ℂ) :
    Positive (K*ρ*K.conjTranspose) := by
  intro v
  have adjoint (A : Matrix H H ℂ) (u v : H → ℂ) :
      energyPair u (A.mulVec v) = energyPair (A.conjTranspose.mulVec u) v := by
    simp only [energyPair, Matrix.mulVec, dotProduct, Finset.mul_sum, map_sum,
      map_mul, Matrix.conjTranspose_apply, star_star, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [starRingEnd_apply]
    ring
  rwa [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, adjoint]

theorem trace_nonnegative {ρ : Matrix H H ℂ} (h : Positive ρ) : 0 ≤ ρ.trace.re := by
  unfold Matrix.trace
  simp only [Complex.re_sum, Matrix.diag_apply]
  apply Finset.sum_nonneg
  intro i _
  let unit (j : H) : ℂ := if j = i then 1 else 0
  have eq : energyPair unit (ρ.mulVec unit) = ρ i i := by
    unfold energyPair Matrix.mulVec dotProduct
    rw [Finset.sum_eq_single i]
    · simp only [unit, if_pos rfl, map_one, one_mul]
      rw [Finset.sum_eq_single i]
      · simp [unit]
      · intro j _ ne; simp [unit, ne]
      · simp
    · intro j _ ne; simp [unit, ne]
    · simp
  simpa only [eq] using h unit

theorem execute_probability_nonneg (bits : ℕ → Bool) (accept : Bool)
    (T : QueryTree H) (ρ : Matrix H H ℂ) (positive : Positive ρ) :
    0 ≤ ((T.execute bits).probability accept ρ).re := by
  induction T generalizing ρ with
  | answer b =>
    by_cases yes : b = accept
    · simpa [execute, Decoder.probability, yes] using trace_nonnegative positive
    · simp [execute, Decoder.probability, yes]
  | observe j t ih => exact ih ρ positive
  | read j t ih => exact ih (bits j) ρ positive
  | instrument n K h t ih =>
    simp only [execute, Decoder.probability, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => ih i _ (positive_branch positive (K i))

theorem censor_success_le_actual (m : ℕ) (bits : ℕ → Bool) (accept : Bool)
    (T : QueryTree H) (ρ : Matrix H H ℂ) (positive : Positive ρ) :
    ((T.massUntil m bits accept ρ).1).re ≤ ((T.execute bits).probability accept ρ).re := by
  induction T generalizing ρ with
  | answer b => simp [massUntil, execute, Decoder.probability]
  | observe j t ih =>
    by_cases hit : j ≤ m
    · simpa [massUntil, hit, execute] using execute_probability_nonneg bits accept t ρ positive
    · simpa [massUntil, hit, execute] using ih ρ positive
  | read j t ih => exact ih (bits j) ρ positive
  | instrument n K h t ih =>
    simp only [massUntil, execute, Decoder.probability, Complex.re_sum]
    exact Finset.sum_le_sum fun i _ => ih i _ (positive_branch positive (K i))

theorem success_split_at_exposure (m : ℕ) (bits : ℕ → Bool) (accept : Bool)
    (T : QueryTree H) (ρ : Matrix H H ℂ) (positive : Positive ρ) :
    ((T.execute bits).probability accept ρ).re ≤
      ((T.massUntil m bits accept ρ).1).re + ((T.massUntil m bits accept ρ).2).re := by
  have cap (T : QueryTree H) (ρ : Matrix H H ℂ) (pos : Positive ρ) :
      ((T.execute bits).probability accept ρ).re ≤ ρ.trace.re := by
    induction T generalizing ρ with
    | answer b =>
      by_cases eq : b = accept
      · simp [execute, Decoder.probability, eq]
      · simpa [execute, Decoder.probability, eq] using trace_nonnegative pos
    | observe i t ih => exact ih ρ pos
    | read i t ih => exact ih (bits i) ρ pos
    | instrument n K closed t ih =>
      simp only [execute, Decoder.probability, Complex.re_sum]
      calc
        _ ≤ ∑ i, (K i*ρ*(K i).conjTranspose).trace.re :=
          Finset.sum_le_sum fun i _ => ih i _ (positive_branch pos _)
        _ = _ := by
          have trace_sum : (∑ i, (K i*ρ*(K i).conjTranspose).trace) = ρ.trace := by
            have eq (i : Fin n) : (K i*ρ*(K i).conjTranspose).trace =
                (((K i).conjTranspose*K i)*ρ).trace := by
              unfold Matrix.trace
              rw [Matrix.mul_assoc]
              calc
                _ = ((K i).conjTranspose*(K i*ρ)).trace := by
                  rw [← Matrix.mul_assoc]
                  unfold Matrix.trace
                  simp only [Matrix.diag_apply, Matrix.mul_apply]
                  rw [Finset.sum_comm]
                  simp_rw [mul_comm]
                _ = _ := by rw [Matrix.mul_assoc]
            simp only [eq, ← Matrix.trace_sum, ← Finset.sum_mul, closed, one_mul]
          simpa only [Complex.re_sum] using congrArg Complex.re trace_sum
  induction T generalizing ρ with
  | answer b => simp [massUntil, execute, Decoder.probability]
  | observe j t ih =>
    by_cases hit : j ≤ m
    · simpa [massUntil, hit, execute] using cap t ρ positive
    · simpa [massUntil, hit, execute] using ih ρ positive
  | read j t ih => exact ih (bits j) ρ positive
  | instrument n K closed t ih =>
    simp only [massUntil, execute, Decoder.probability, Complex.re_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => ih i _ (positive_branch positive _)

/-- Relative to the exact query's error, censoring incurs at most
half the unconditional exposure probability. -/
theorem censored_replay_error (m : ℕ) (bits suffix : ℕ → Bool)
    (agree : ∀ i, m < i → bits i = suffix i) (accept : Bool)
    (T : QueryTree H) (site : ℕ) (outside : m < site) (local : T.Local site)
    (ρ : Matrix H H ℂ) (positive : Positive ρ) :
    1-((T.censored m suffix).probability accept ρ).re ≤
      1-((T.execute bits).probability accept ρ).re +
        ((T.massUntil m bits accept ρ).2).re/2 := by
  have eq := congrArg Complex.re (replay_censored m bits suffix agree accept T site outside local ρ)
  simp only [Complex.add_re, show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at eq
  linarith only [eq, success_split_at_exposure m bits accept T ρ positive]

end QueryTree
end QuantumPath
