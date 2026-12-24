import QuantumPath.AsymptoticMemory

namespace QuantumPath

open scoped BigOperators Topology
open Filter Set

variable {H W : Type} [Fintype H] [DecidableEq H] [Nonempty H] [Fintype W]

theorem individual_query_costs (leaf : List Bool → SummaryDensity H)
    (D : ℕ → Decoder H) (m s : ℕ) (history : List Bool) (dim : Fintype.card H ≤ 2^s) :
    (∑ i ∈ Finset.range m,
      (1-binaryEntropy (fairMean (summaryQueryError leaf D m i) i history))) ≤ (s : ℝ) := by
  let mix := SummaryDensity.fairMix (H := H)
  let ent := SummaryDensity.entropy (H := H)
  have byLevel (j : ℕ) (hj : j < m) :
      1-binaryEntropy (fairMean (summaryQueryError leaf D m j) j history) ≤
        levelGap mix ent leaf m j history := by
    let f := summaryQueryError leaf D m j
    have Jensen := fairMean_entropy f (fun _ => fairDecodingError_range _ _ _) j history
    have each := fairMean_mono (fun y => 1-binaryEntropy (f y))
      (fun y => nodeGap mix ent (averageState mix leaf (m-(j+1)) (false::y))
        (averageState mix leaf (m-(j+1)) (true::y)))
      (fun y => fair_summary_information _ _ (D j)) j history
    rw [fairMean_one_sub] at each
    exact (sub_le_sub_left Jensen 1).trans each
  have sum := Finset.sum_le_sum (s := Finset.range m) (fun j hj => byLevel j (Finset.mem_range.mp hj))
  rw [← gapTotal_levels, ← holevo_tree_chain] at sum
  exact sum.trans (holevo_tree_upper mix ent leaf m history s SummaryDensity.entropy_nonnegative
    ((averageState mix leaf m history).entropy_memory s dim))

/-- Conditioning on any finite side information independent of the
protected fair prefix does not change the memory bound. The error
constraint is on the unconditional, not the worst conditional, error. -/
theorem finite_side_information_bound
    (mass : W → ℝ) (nonneg : ∀ w, 0 ≤ mass w) (total : ∑ w, mass w = 1)
    (leaf : W → List Bool → SummaryDensity H) (D : W → ℕ → Decoder H)
    (m s : ℕ) (history : List Bool) (dim : Fintype.card H ≤ 2^s) (ε : ℝ)
    (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1/2)
    (error : ∀ j < m, (∑ w, mass w*fairMean (summaryQueryError (leaf w) (D w) m j) j history) ≤ ε) :
    (m : ℝ)*(1-binaryEntropy ε) ≤ s := by
  let e (j : ℕ) (w : W) := fairMean (summaryQueryError (leaf w) (D w) m j) j history
  have ed (j : ℕ) (w : W) : e j w ∈ Set.Icc 0 1 :=
    fairMean_domain _ (fun _ => fairDecodingError_range _ _ _) j history
  have level (j : ℕ) (hj : j < m) :
      1-binaryEntropy ε ≤ ∑ w, mass w*(1-binaryEntropy (e j w)) := by
    have min : 0 ≤ ∑ w, mass w*e j w :=
      Finset.sum_nonneg (fun w _ => mul_nonneg (nonneg w) (ed j w).1)
    have le : ∑ w, mass w*e j w ≤ ε := error j hj
    have Jensen := binaryEntropy_weighted mass (e j) nonneg total (ed j)
    have inc := binaryEntropy_strictMono.monotoneOn ⟨min,le.trans ε1⟩ ⟨ε0,ε1⟩ le
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib,total]
    linarith
  calc
    _ = ∑ _j ∈ Finset.range m, (1-binaryEntropy ε) := by simp
    _ ≤ ∑ j ∈ Finset.range m, ∑ w, mass w*(1-binaryEntropy (e j w)) :=
      Finset.sum_le_sum fun j hj => level j (Finset.mem_range.mp hj)
    _ = ∑ w, mass w*∑ j ∈ Finset.range m, (1-binaryEntropy (e j w)) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ w, mass w*(s : ℝ) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (individual_query_costs (leaf w) (D w) m s history dim) (nonneg w)
    _ = _ := by rw [← Finset.sum_mul,total,one_mul]

/-- A finite family of input/query pairs admits one uniform
truncation horizon. This is the cutoff used before entropy continuity
removes the finite operation cap. -/
theorem uniform_truncation {P : Type} [Fintype P] (success : ℕ → P → ℝ) (actual : P → ℝ)
    (point : ∀ p, Tendsto (fun n => success n p) atTop (𝓝 (actual p))) (δ ε : ℝ)
    (error : ∀ p, 1-actual p ≤ δ) (positive : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p, 1-success n p ≤ δ+ε := by
  classical
  have pointwise (p : P) : ∀ᶠ n in atTop, 1-success n p ≤ δ+ε := by
    have eventually := (point p).eventually (Ioi_mem_nhds
      (show actual p-ε < actual p by linarith))
    exact eventually.mono fun _ h => by change actual p-ε < _ at h; linarith [error p]
  exact Filter.eventually_all.mpr pointwise

theorem remove_operation_error (m s : ℝ) (e : ℝ) (extra : ℕ → ℝ)
    (vanish : Tendsto extra atTop (𝓝 0))
    (finite : ∀ᶠ n in atTop, m*(1-binaryEntropy (e+extra n)) ≤ s) :
    m*(1-binaryEntropy e) ≤ s := by
  have arg : Tendsto (fun n => e+extra n) atTop (𝓝 e) := by
    simpa only [add_zero] using tendsto_const_nhds.add vanish
  have limit : Tendsto (fun n => m*(1-binaryEntropy (e+extra n)))
      atTop (𝓝 (m*(1-binaryEntropy e))) :=
    (tendsto_const_nhds.sub (continuous_binaryEntropy.continuousAt.tendsto.comp arg)).const_mul m
  exact le_of_tendsto limit finite

end QuantumPath
