import QuantumPath.AdaptiveExposure

namespace QuantumPath

open scoped BigOperators ComplexConjugate

variable {H Q : Type} [Fintype H] [DecidableEq H] [Fintype Q] [DecidableEq Q]

/-- An adaptive protocol with a finite operation cap. At a position
measurement the duration is selected by the preceding branch.
A local read obtains only the bit at the current observed site. -/
inductive PathQuery (N : ℕ) (H : Type) [Fintype H] [DecidableEq H]
  | answer (bit : Bool)
  | read (branch : Bool → PathQuery N H)
  | wait (duration : ℝ) (nonneg : 0 ≤ duration) (branch : Site N → PathQuery N H)
  | operation (n : ℕ) (K : Fin n → Matrix H H ℂ)
      (closed : ∑ i, (K i).conjTranspose*K i=1)
      (branch : Fin n → PathQuery N H)

namespace PathQuery

variable {N : ℕ}

noncomputable def positionOperation (from next : Site N) (z : ℝ) : Matrix H H ℂ :=
  (↑(Real.sqrt (bornPosition N from next z)) : ℂ) • 1

theorem positionOperation_closed (from : Site N) (z : ℝ) :
    ∑ next : Site N, (positionOperation (H := H) from next z).conjTranspose *
      positionOperation from next z = 1 := by
  have part (j : Site N) :
      (positionOperation (H := H) from j z).conjTranspose * positionOperation from j z =
        ((bornPosition N from j z : ℝ) : ℂ) • 1 := by
    simp only [positionOperation, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, smul_smul,
      ← Complex.ofReal_mul, ← pow_two]
    rw [Real.sq_sqrt (sq_nonneg _)]
  simp only [part, ← Finset.sum_smul, ← Complex.ofReal_sum, bornPosition_total,
    Complex.ofReal_one, one_smul]

theorem positionOperation_update (from next : Site N) (z : ℝ) (ρ : Matrix H H ℂ) :
    positionOperation from next z * ρ * (positionOperation from next z).conjTranspose =
      (↑(bornPosition N from next z) : ℂ) • ρ := by
  simp only [positionOperation, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, smul_smul,
    ← Complex.ofReal_mul, ← pow_two]
  rw [Real.sq_sqrt (sq_nonneg _)]

theorem position_probability (from next : Site N) (z : ℝ) (ρ : Matrix H H ℂ) :
    (positionOperation from next z * ρ * (positionOperation from next z).conjTranspose).trace =
      (↑(bornPosition N from next z) : ℂ) * ρ.trace := by
  rw [positionOperation_update, Matrix.trace_smul, smul_eq_mul]

noncomputable def toQueryTree : PathQuery N H → Site N → QueryTree H
  | .answer b, _ => .answer b
  | .read next, pos => .read pos.val (fun bit => (next bit).toQueryTree pos)
  | .wait z _ next, pos =>
    .instrument (N+1) (positionOperation pos · z) (positionOperation_closed pos z)
      (fun j => .observe j.val ((next j).toQueryTree j))
  | .operation n K closed next, pos => .instrument n K closed (fun i => (next i).toQueryTree pos)

theorem local_query (T : PathQuery N H) (site : Site N) : (T.toQueryTree site).Local site.val := by
  induction T generalizing site with
  | answer => exact trivial
  | read next ih => exact ⟨rfl, fun b => ih b site⟩
  | wait z h next ih => exact fun j => ih j j
  | operation n K closed next ih => exact fun j => ih j site

theorem censored_path_error (T : PathQuery N H) (start : Site N) (m : ℕ)
    (protected : m < start.val) (bits suffix : ℕ → Bool)
    (same : ∀ j, m < j → bits j=suffix j) (ρ : Matrix H H ℂ) (pos : QueryTree.Positive ρ)
    (accept : Bool) :
    1-(((T.toQueryTree start).censored m suffix).probability accept ρ).re ≤
      1-(((T.toQueryTree start).execute bits).probability accept ρ).re +
        (((T.toQueryTree start).massUntil m bits accept ρ).2).re/2 :=
  QueryTree.censored_replay_error m bits suffix same accept _ start.val protected (local_query T start) ρ pos

end PathQuery

/-- The decoder's fixed workspace preparation is an isometry J on the
summary. Pulling its final effect back along J preserves probabilities
and the two positivity constraints. Thus the information bound uses
the summary dimension even if the workspace dimension is larger. -/
structure WorkspacePreparation (Q H : Type) [Fintype Q] [DecidableEq Q]
    [Fintype H] [DecidableEq H] where
  init : Matrix H Q ℂ
  isometry : init.conjTranspose*init = 1

namespace WorkspacePreparation

variable (J : WorkspacePreparation Q H)

noncomputable def embed (ρ : Matrix Q Q ℂ) : Matrix H H ℂ :=
  J.init*ρ*J.init.conjTranspose

noncomputable def pull (E : Matrix H H ℂ) : Matrix Q Q ℂ :=
  J.init.conjTranspose*E*J.init

theorem pull_one : J.pull 1 = 1 := by
  simp [pull, J.isometry]

theorem pull_sub (A B : Matrix H H ℂ) : J.pull (A-B) = J.pull A-J.pull B := by
  simp [pull, mul_sub, sub_mul]

theorem pull_hermitian (E : Matrix H H ℂ) (h : E.conjTranspose = E) :
    (J.pull E).conjTranspose = J.pull E := by
  simp [pull, Matrix.conjTranspose_mul, h, mul_assoc]

theorem pull_positive (E : Matrix H H ℂ) (h : QueryTree.Positive E) : QueryTree.Positive (J.pull E) := by
  intro v
  have adj (u : H → ℂ) : energyPair v (J.init.conjTranspose.mulVec u) =
      energyPair (J.init.mulVec v) u := by
    simp only [energyPair, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [starRingEnd_apply]
    ring
  unfold pull
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, adj]
  exact h _

theorem pull_born (E : Matrix H H ℂ) (ρ : Matrix Q Q ℂ) :
    (J.pull E*ρ).trace = (E*J.embed ρ).trace := by
  have rotate (A : Matrix Q H ℂ) (B : Matrix H Q ℂ) : (A*B).trace = (B*A).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [mul_comm]
  calc
    _ = (J.init.conjTranspose*(E*J.init*ρ)).trace := by simp [pull, mul_assoc]
    _ = _ := by rw [rotate]; simp [embed, mul_assoc]

theorem workspace_decoder_effect (D : Decoder H) :
    ∃ E : Matrix Q Q ℂ, E.conjTranspose = E ∧ QueryTree.Positive E ∧ QueryTree.Positive (1-E) ∧
      ∀ ρ, (E*ρ).trace = D.probability true (J.embed ρ) := by
  refine ⟨J.pull (D.effect true), J.pull_hermitian _ (D.effect_hermitian true),
    J.pull_positive _ (D.effect_positive true), ?_, ?_⟩
  · rw [← J.pull_one, ← J.pull_sub]
    exact J.pull_positive _ D.effect_bounded_above
  · intro ρ
    rw [J.pull_born, D.effect_born]

end WorkspacePreparation
end QuantumPath
