import SmoothEntropyRelease.DecisionGrid

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

def rankCDF {M k : ℕ} (draw : Fin k → Fin M) (j : ℕ) : ℝ :=
  (∑ i, if (draw i).val < j then (1 : ℝ) else 0) / k

def rankCDFError {M k : ℕ} (draw : Fin k → Fin M) (j : ℕ) : ℝ :=
  |rankCDF draw j - (j : ℝ) / M|

theorem monotone_sublevel_prefix {M : ℕ} (value : Fin M → ℝ)
    (hv : Monotone value) (z : ℝ) :
    ∃ j ≤ M, ∀ i : Fin M, value i ≤ z ↔ i.val < j := by
  classical
  let S := (univ : Finset (Fin M)).filter fun i => z < value i
  by_cases h : S.Nonempty
  · let j := S.min' h
    have hj := (mem_filter.mp (min'_mem S h)).2
    refine ⟨j.val,j.isLt.le,fun i => ⟨?_,?_⟩⟩
    · intro hi
      by_contra! hn
      exact (not_lt_of_ge hi) (hj.trans_le (hv hn))
    · intro hi
      by_contra! hn
      have hm : j ≤ i := min'_le S _ (mem_filter.mpr ⟨mem_univ _,hn⟩)
      exact (not_le_of_gt hi) hm
  · refine ⟨M,le_rfl,fun i => ⟨fun _ => i.isLt, fun _ => ?_⟩⟩
    by_contra! hn
    exact h ⟨i,mem_filter.mpr ⟨mem_univ _,hn⟩⟩

theorem prefix_rank_card {M j : ℕ} (hj : j ≤ M) :
    ((univ : Finset (Fin M)).filter fun i => i.val < j).card = j := by
  let f : Fin j ↪ Fin M := Fin.castLEEmb hj
  have he : (univ : Finset (Fin j)).map f =
      ((univ : Finset (Fin M)).filter fun i => i.val < j) := by
    ext i
    simp only [mem_map, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨a,rfl⟩
      exact a.isLt
    · intro hi
      exact ⟨⟨i.val,hi⟩,rfl⟩
  rw [← he, card_map]
  simp

/-- An arbitrary monotone enumeration of the atomic masses inherits the
uniform rank CDF bound. Equal adjacent values cause one jump of the
combined mass and require no continuity assumption. -/
theorem atomic_cdf_of_rank_cdf {M k : ℕ} (draw : Fin k → Fin M)
    (value : Fin M → ℝ) (hv : Monotone value) {ε : ℝ}
    (h : ∀ j ≤ M, rankCDFError draw j ≤ ε) :
    ∀ z, |(∑ i, if value (draw i) ≤ z then (1 : ℝ) else 0) / k -
          (∑ i : Fin M, if value i ≤ z then (1 : ℝ) else 0) / M| ≤ ε := by
  classical
  intro z
  obtain ⟨j,hj,hcut⟩ := monotone_sublevel_prefix value hv z
  simp_rw [hcut]
  have he : (∑ i : Fin M, if i.val < j then (1 : ℝ) else 0) = j := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, prefix_rank_card hj, mul_one]
  rw [he]
  exact h j hj

/-- Strictly ordered observations include every rank threshold. This
recovers the uniform-grid CDF event without a factor depending on M. -/
theorem rank_cdf_of_strict_atomic_cdf {M k : ℕ} (hM : 0 < M) (hk : 0 < k)
    (draw : Fin k → Fin M) (value : Fin M → ℝ) (hv : StrictMono value) {ε : ℝ}
    (h : ∀ z, |(∑ i, if value (draw i) ≤ z then (1 : ℝ) else 0) / k -
      (∑ i : Fin M, if value i ≤ z then (1 : ℝ) else 0) / M| ≤ ε) :
    ∀ j ≤ M, rankCDFError draw j ≤ ε := by
  classical
  intro j hj
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h 0)
  by_cases h0 : j = 0
  · simpa [h0,rankCDFError,rankCDF] using hε
  let t : Fin M := ⟨j-1,by omega⟩
  have hcut (i : Fin M) : value i ≤ value t ↔ i.val < j := by
    rw [hv.le_iff_le]
    change i.val ≤ j-1 ↔ i.val < j
    omega
  have h' := h (value t)
  simp_rw [hcut] at h'
  have he : (∑ i : Fin M, if i.val < j then (1 : ℝ) else 0) = j := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, prefix_rank_card hj,mul_one]
  rw [he] at h'
  exact h'

variable {S X : Type*} [Fintype S] [Fintype X]

def seedMass (circuit : S → X) (x : X) : ℝ :=
  (((univ : Finset S).filter fun s => circuit s = x).card : ℝ) / Fintype.card S

/-- The atomic law of the true output mass is obtained by sampling a
uniform seed and evaluating the mass at its output. In particular,
different labels with the same mass are combined automatically. -/
theorem seed_mass_cdf (circuit : S → X) (z : ℝ) :
    (∑ s : S, if seedMass circuit (circuit s) ≤ z then (1 : ℝ) else 0) / Fintype.card S =
      ∑ x, seedMass circuit x * (if seedMass circuit x ≤ z then 1 else 0) := by
  classical
  have he : (∑ s : S, if seedMass circuit (circuit s) ≤ z then (1 : ℝ) else 0) =
      ∑ x : X, ∑ s : S, if circuit s = x then
        (if seedMass circuit x ≤ z then (1 : ℝ) else 0) else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    rw [sum_ite_eq, if_pos (mem_univ _)]
  rw [he, sum_div]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter, sum_const, nsmul_eq_mul, seedMass]
  ring

/-- The same rank draw provides the empirical CDF required by the
sampled dual, for any nondecreasing enumeration of the seed masses. -/
theorem empirical_mass_cdf_of_rank {M k : ℕ}
    (e : Fin M ≃ S) (circuit : S → X) (draw : Fin k → Fin M) {ε : ℝ}
    (hmono : Monotone (fun i => seedMass circuit (circuit (e i))))
    (h : ∀ j ≤ M, rankCDFError draw j ≤ ε) :
    ∀ z, |(∑ i, if seedMass circuit (circuit (e (draw i))) ≤ z then (1 : ℝ) else 0) / k -
      ∑ x, seedMass circuit x * (if seedMass circuit x ≤ z then 1 else 0)| ≤ ε := by
  classical
  intro z
  rw [← seed_mass_cdf]
  have hcard : Fintype.card S = M := by simpa using (Fintype.card_congr e).symm
  rw [← Equiv.sum_comp e (fun s => if seedMass circuit (circuit s) ≤ z then (1 : ℝ) else 0), hcard]
  exact atomic_cdf_of_rank_cdf draw _ hmono h z

end
end SmoothEntropyRelease
