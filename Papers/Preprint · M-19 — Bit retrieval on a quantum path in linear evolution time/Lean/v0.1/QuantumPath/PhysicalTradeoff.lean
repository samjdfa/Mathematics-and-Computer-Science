import QuantumPath.WorstCaseRetrieval

namespace QuantumPath

open MeasureTheory Filter
open scoped Topology

variable {Ω H Q : Type} [MeasurableSpace Ω] [Fintype H] [DecidableEq H]
  [Fintype Q] [DecidableEq Q] [Nonempty Q]

/-- The finite tradeoff for a worst-input and worst-query promise,
on the physical protected prefix with sites indexed from one. -/
theorem worst_input_protocol_time_tradeoff (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Ω → WorkspacePreparation Q H) (leaf : Ω → List Bool → SummaryDensity Q)
    (N m s : ℕ) (mp : 0 < m) (inside : m < N)
    (dimension : Fintype.card Q ≤ 2^s)
    (protocol : Ω → ℕ → PathQuery N H) (suffix : Ω → ℕ → Bool)
    (δ a T : ℝ) (δ0 : 0 ≤ δ) (a0 : 0 < a) (T0 : 0 ≤ T)
    (actualError : ∀ j < m, ∀ y : List Bool, y.length=m →
      (∫ w, 1-((((protocol w (j+1)).toQueryTree (Fin.last N)).execute
        (prefixInput m (suffix w) y)).probability (prefixInput m (suffix w) y (j+1))
        (originalState J leaf w y)).re ∂μ) ≤ δ)
    (time : ∀ j < m, ∀ y : List Bool, y.length=m →
      (∫ w, (protocol w (j+1)).expectedTime a (prefixInput m (suffix w) y) (Fin.last N)
        (originalState J leaf w y) ∂μ) ≤ T)
    (actualInt : ∀ j < m, ∀ y b, Integrable (fun w =>
      1-((((protocol w (j+1)).toQueryTree (Fin.last N)).execute
        (prefixInput m (suffix w) y)).probability b (originalState J leaf w y)).re) μ)
    (timeInt : ∀ j < m, ∀ y, Integrable (fun w =>
      (protocol w (j+1)).expectedTime a (prefixInput m (suffix w) y) (Fin.last N)
        (originalState J leaf w y)) μ)
    (censoredInt : ∀ j < m, Integrable (fun w => twoBranchMean (fun b y =>
      1-((((protocol w (j+1)).toQueryTree (Fin.last N)).censored m (suffix w)).probability b
        (originalState J leaf w y)).re) m j []) μ)
    (entropyInt : ∀ j < m, Integrable (fun w => binaryEntropy (twoBranchMean (fun b y =>
      1-((((protocol w (j+1)).toQueryTree (Fin.last N)).censored m (suffix w)).probability b
        (originalState J leaf w y)).re) m j [])) μ) :
    2*((N : ℝ)-m)/a*max 0 (beta s m (by positivity) (by exact_mod_cast mp)-δ)≤T := by
  let bits (w : Ω) (y : List Bool) := prefixInput m (suffix w) y
  let query (w : Ω) (j : ℕ) := protocol w (j+1)
  let err (j : ℕ) (w : Ω) (b : Bool) (y : List Bool) :=
    1-((((query w j).toQueryTree (Fin.last N)).execute (bits w y)).probability b
      (originalState J leaf w y)).re
  let cost (j : ℕ) (w : Ω) (_ : Bool) (y : List Bool) :=
    (query w j).expectedTime a (bits w y) (Fin.last N) (originalState J leaf w y)
  have errInt (j : ℕ) (hj : j<m) (b : Bool) (y : List Bool) :=
    actualInt j hj y b
  have costInt (j : ℕ) (hj : j<m) (b : Bool) (y : List Bool) :
      Integrable (fun w => cost j w b y) μ := timeInt j hj y
  refine finite_protocol_time_tradeoff μ J leaf N m s mp inside dimension query bits suffix
    (fun w y i hi => prefixInput_suffix m (suffix w) y i hi) δ a T δ0 a0 T0 ?_ ?_ ?_ ?_
    censoredInt entropyInt
  · intro j hj
    apply per_input_to_fair_bound μ m j hj (err j) δ (errInt j hj)
    intro y hy
    have eq (w : Ω) : bits w y (j+1) = y[m-(j+1)]?.getD false := by
      exact if_pos ⟨by omega,by omega⟩
    simpa only [err,query,bits,prefixInput,if_pos (show 0<j+1 ∧ j+1≤m by omega)]
      using actualError j hj y hy
  · intro j hj
    exact per_input_to_fair_bound μ m j hj (cost j) T (costInt j hj) (time j hj)
  · exact fun j hj => (twoBranchMean_integral μ (err j) (errInt j hj) m j []).1
  · exact fun j hj => (twoBranchMean_integral μ (cost j) (costInt j hj) m j []).1

/-- To use the asymptotic conclusion it is enough to supply the
finite tradeoff for admissible protected prefixes. The chosen
prefix eventually satisfies both finite-size constraints. -/
theorem asymptotic_from_admissible_tradeoffs (a δ : ℝ) (a0 : 0 < a) (δsmall : δ≤1/2)
    (s : ℕ → ℕ) (sublinear : Tendsto (fun N => (s N : ℝ)/N) atTop (𝓝 0))
    (T : ℕ → ℝ)
    (each : ∀ N m : ℕ, ∀ mp : 0<m, m<N →
      2*((N : ℝ)-m)/a*max 0 (beta (s N) m (by positivity) (by exact_mod_cast mp)-δ)≤T N) :
    ∀ ε>0, ∀ᶠ N in atTop, (1-2*δ-ε)*(N : ℝ)/a≤T N := by
  apply asymptotic_time_lower a δ a0 δsmall s sublinear T
  filter_upwards [protected_length_eventually_valid s sublinear] with N bound
  exact ⟨by exact_mod_cast bound.1,each N (protectedLength (s N) N) bound.1 bound.2⟩

end QuantumPath
