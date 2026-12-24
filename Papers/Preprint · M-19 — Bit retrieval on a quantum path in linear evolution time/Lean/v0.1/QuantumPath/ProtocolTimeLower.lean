import QuantumPath.PullbackDecoder
import QuantumPath.PathQueryModel
import QuantumPath.PathExposureCost

namespace QuantumPath

open MeasureTheory Set
open scoped BigOperators

variable {Ω H Q : Type} [MeasurableSpace Ω]
  [Fintype H] [DecidableEq H] [Fintype Q] [DecidableEq Q] [Nonempty Q]

/-- The finite protocol's quantum workspace is fixed by the public
side information. The protected fair prefix is encoded only into the
summary, even when the controller later uses a larger workspace. -/
noncomputable def originalState (J : Ω → WorkspacePreparation Q H)
    (leaf : Ω → List Bool → SummaryDensity Q) (w : Ω) (y : List Bool) :=
  (J w).embed (leaf w y).state

theorem originalState_positive (J : Ω → WorkspacePreparation Q H)
    (leaf : Ω → List Bool → SummaryDensity Q) (w : Ω) (y : List Bool) :
    QueryTree.Positive (originalState J leaf w y) := by
  intro v
  let K := (J w).init
  have adj (u : Q → ℂ) :
      energyPair v (K.mulVec u) = energyPair (K.conjTranspose.mulVec v) u := by
    simp only [energyPair, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [starRingEnd_apply, star_star]
    ring
  unfold originalState WorkspacePreparation.embed
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, adj]
  exact (leaf w y).positive _

/-- Lower bound for finite adaptive bit retrieval with arbitrary
public randomness. Its hypotheses are the actual input-averaged
query error and evolution time. No separate probability bound for
the protected-prefix exposure event is assumed. -/
theorem finite_protocol_time_tradeoff (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Ω → WorkspacePreparation Q H) (leaf : Ω → List Bool → SummaryDensity Q)
    (N m s : ℕ) (mp : 0 < m) (inside : m < N)
    (dimension : Fintype.card Q ≤ 2^s)
    (protocol : Ω → ℕ → PathQuery N H)
    (bits : Ω → List Bool → ℕ → Bool) (suffix : Ω → ℕ → Bool)
    (sameSuffix : ∀ w y i, m < i → bits w y i=suffix w i)
    (δ a T : ℝ) (δ0 : 0 ≤ δ) (a0 : 0 < a) (T0 : 0 ≤ T)
    (actualError : ∀ j < m, (∫ w, twoBranchMean (fun b y =>
      1-((((protocol w j).toQueryTree (Fin.last N)).execute (bits w y)).probability b
        (originalState J leaf w y)).re) m j [] ∂μ) ≤ δ)
    (time : ∀ j < m, (∫ w, twoBranchMean (fun _ y =>
      (protocol w j).expectedTime a (bits w y) (Fin.last N) (originalState J leaf w y)) m j [] ∂μ) ≤ T)
    (actualInt : ∀ j < m, Integrable (fun w => twoBranchMean (fun b y =>
      1-((((protocol w j).toQueryTree (Fin.last N)).execute (bits w y)).probability b
        (originalState J leaf w y)).re) m j []) μ)
    (timeInt : ∀ j < m, Integrable (fun w => twoBranchMean (fun _ y =>
      (protocol w j).expectedTime a (bits w y) (Fin.last N) (originalState J leaf w y)) m j []) μ)
    (censoredInt : ∀ j < m, Integrable (fun w => twoBranchMean (fun b y =>
      1-((((protocol w j).toQueryTree (Fin.last N)).censored m (suffix w)).probability b
        (originalState J leaf w y)).re) m j []) μ)
    (entropyInt : ∀ j < m, Integrable (fun w => binaryEntropy (twoBranchMean (fun b y =>
      1-((((protocol w j).toQueryTree (Fin.last N)).censored m (suffix w)).probability b
        (originalState J leaf w y)).re) m j [])) μ) :
    2*((N : ℝ)-m)/a * max 0 (beta s m (by positivity) (by exact_mod_cast mp)-δ) ≤ T := by
  classical
  let r := (N : ℝ)-m
  have rpos : 0 < r := by dsimp [r]; exact sub_pos.mpr (by exact_mod_cast inside)
  let origin := Fin.last N
  let D₀ (w : Ω) (j : ℕ) := ((protocol w j).toQueryTree origin).censored m (suffix w)
  have reduce (w : Ω) (j : ℕ) := (J w).workspace_eliminate (D₀ w j)
  choose D probEq using reduce
  let actual (w : Ω) (j : ℕ) (b : Bool) (y : List Bool) :=
    1-((((protocol w j).toQueryTree origin).execute (bits w y)).probability b (originalState J leaf w y)).re
  let cost (w : Ω) (j : ℕ) (_ : Bool) (y : List Bool) :=
    (protocol w j).expectedTime a (bits w y) origin (originalState J leaf w y)
  let readError (w : Ω) (j : ℕ) (b : Bool) (y : List Bool) :=
    1-((D₀ w j).probability b (originalState J leaf w y)).re
  have eq (j : ℕ) (w : Ω) :
      fairMean (summaryQueryError (leaf w) (D w) m j) j [] = twoBranchMean (readError w j) m j [] := by
    rw [fair_error_average]
    congr 1
    funext b y
    rw [probEq w j]
    rfl
  have perLeaf (w : Ω) (j : ℕ) (b : Bool) (y : List Bool) :
      readError w j b y ≤ actual w j b y + (a/r)*(cost w j b y)/2 := by
    have censor := (protocol w j).censored_path_error origin m
      (by simpa [origin] using inside) (bits w y) (suffix w) (sameSuffix w y) _
      (originalState_positive J leaf w y) b
    have sameEvent := (protocol w j).exposure_equals_censor_mass m inside (bits w y) b origin
      (originalState J leaf w y)
    simp only [origin, Fin.val_last] at sameEvent
    rw [if_neg (Nat.not_le_of_gt inside)] at sameEvent
    have exp := (protocol w j).actual_protocol_exposure origin rpos a0 (bits w y)
      (originalState J leaf w y) (originalState_positive J leaf w y)
    rw [sameEvent] at exp
    change readError w j b y ≤ _
    change readError w j b y ≤ actual w j b y + _ at censor
    exact censor.trans (add_le_add_left ((div_le_div_of_nonneg_right exp (by norm_num)).trans_eq
      (by unfold cost; ring)) _)
  have perPublic (j : ℕ) (w : Ω) : twoBranchMean (readError w j) m j [] ≤
      twoBranchMean (actual w j) m j [] + (a/r)*twoBranchMean (cost w j) m j []/2 := by
    refine (twoBranchMean_mono _ _ m j [] (perLeaf w j)).trans_eq ?_
    rw [twoBranchMean_add_half]
    unfold twoBranchMean
    simp only [fairMean_scale]
    have step (prefix : List Bool) :
        ((a/r)*fairMean (cost w j false) (m-(j+1)) (false::prefix) +
          (a/r)*fairMean (cost w j true) (m-(j+1)) (true::prefix))/2 =
          (a/r)*((fairMean (cost w j false) (m-(j+1)) (false::prefix) +
            fairMean (cost w j true) (m-(j+1)) (true::prefix))/2) := by ring
    simp only [step, fairMean_scale]
  have averaged (j : ℕ) (hj : j < m) :
      (∫ w, fairMean (summaryQueryError (leaf w) (D w) m j) j [] ∂μ) ≤ δ+(a*T/r)/2 := by
    simp only [eq]
    have hi := integral_mono (censoredInt j hj)
      ((actualInt j hj).add (((timeInt j hj).const_mul (a/r)).div_const 2)) (perPublic j)
    rw [integral_add (actualInt j hj) (((timeInt j hj).const_mul (a/r)).div_const 2),
      integral_div, integral_const_mul] at hi
    exact hi.trans (add_le_add (actualError j hj)
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (time j hj)
        (div_nonneg a0.le rpos.le)) (by norm_num)).trans_eq (by ring)))
  apply threshold_tradeoff a0 rpos (by exact_mod_cast mp) (by positivity) δ0 T0
  intro small
  exact public_summary_bound μ leaf D m s [] dimension
    (fun j hj => by simpa only [eq] using censoredInt j hj)
    (fun j hj => by simpa only [eq] using entropyInt j hj) (by positivity) small.le averaged

end QuantumPath
