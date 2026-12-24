import SmoothEntropyRelease.UniformCDFReduction

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

/-- A positive empirical deviation is maximized immediately after
some observed rank. This includes ties: the whole jump is counted
at the same endpoint. -/
theorem rankCDF_positive_extremum {M k : ℕ} (draw : Fin k → Fin M) {j : ℕ}
    (h : 0 < rankCDF draw j - (j : ℝ)/M) :
    ∃ i, rankCDF draw j - (j : ℝ)/M ≤
      rankCDF draw ((draw i).val+1) - (((draw i).val+1 : ℕ) : ℝ)/M := by
  classical
  let A := ((univ : Finset (Fin k)).filter fun i => (draw i).val < j).image fun i => (draw i).val
  have hn : A.Nonempty := by
    by_contra! ha
    have hnone (i : Fin k) : ¬ (draw i).val < j := by
      intro hi
      exact ha ⟨_,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩⟩
    have hz : rankCDF draw j = 0 := by simp [rankCDF,hnone]
    rw [hz] at h
    exact (not_lt_of_ge (sub_nonpos.mpr (by positivity))) h
  let ℓ := A.max' hn
  obtain ⟨i,hi,hei⟩ := mem_image.mp (max'_mem A hn)
  have hi' : ℓ < j := hei ▸ (mem_filter.mp hi).2
  have hcut (a : Fin k) : (draw a).val < j ↔ (draw a).val < ℓ+1 := by
    constructor
    · intro ha
      have hle := le_max' A _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩)
      omega
    · intro ha
      omega
  have hc : rankCDF draw j = rankCDF draw (ℓ+1) := by
    unfold rankCDF
    simp_rw [hcut]
  refine ⟨i,?_⟩
  rw [hei,hc]
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (by exact_mod_cast (Nat.succ_le_of_lt hi')) (by positivity)) _

/-- A negative empirical deviation is maximized immediately before
some observed rank. A point strictly above all samples has no
negative deviation for j at most M. -/
theorem rankCDF_negative_extremum {M k : ℕ} (hM : 0 < M) (hk : 0 < k)
    (draw : Fin k → Fin M) {j : ℕ} (hj : j ≤ M)
    (h : 0 < (j : ℝ)/M - rankCDF draw j) :
    ∃ i, (j : ℝ)/M - rankCDF draw j ≤
      ((draw i).val : ℝ)/M - rankCDF draw (draw i).val := by
  classical
  let A := ((univ : Finset (Fin k)).filter fun i => j ≤ (draw i).val).image fun i => (draw i).val
  have hA : A.Nonempty := by
    by_contra! ha
    have hnone (i : Fin k) : (draw i).val < j := by
      by_contra! hi
      exact ha ⟨_,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩⟩
    have hone : rankCDF draw j = 1 := by
      simp [rankCDF,hnone,show (k : ℝ) ≠ 0 by exact_mod_cast hk.ne']
    rw [hone] at h
    have hle : (j : ℝ)/(M : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hM)).mpr (by exact_mod_cast hj)
    linarith
  let ℓ := A.min' hA
  obtain ⟨i,hi,hei⟩ := mem_image.mp (min'_mem A hA)
  have hj' : j ≤ ℓ := hei ▸ (mem_filter.mp hi).2
  have hcut (a : Fin k) : (draw a).val < j ↔ (draw a).val < ℓ := by
    constructor
    · exact fun h => h.trans_le hj'
    · intro ha
      by_contra! hn
      have hm := min'_le A _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩)
      omega
  have hc : rankCDF draw j = rankCDF draw ℓ := by
    unfold rankCDF
    simp_rw [hcut]
  refine ⟨i,?_⟩
  rw [hei,hc]
  apply sub_le_sub_right
  exact div_le_div_of_nonneg_right (by exact_mod_cast hj') (by positivity)

/-- The entire empirical CDF event is equivalent to two one-sided
tests at every sampled rank, with no dependence on the alphabet size
in the number of points examined. -/
theorem rankCDF_band_iff {M k : ℕ} (hM : 0 < M) (hk : 0 < k)
    (draw : Fin k → Fin M) {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ j ≤ M, rankCDFError draw j ≤ ε) ↔
      ∀ i, rankCDF draw ((draw i).val+1) - (((draw i).val+1 : ℕ) : ℝ)/M ≤ ε ∧
        ((draw i).val : ℝ)/M - rankCDF draw (draw i).val ≤ ε := by
  constructor
  · intro h i
    refine ⟨(le_abs_self _).trans (h _ (draw i).isLt),?_⟩
    exact (neg_le_abs _).trans (h _ (draw i).isLt.le)
  · intro h j hj
    unfold rankCDFError
    apply abs_le.mpr
    constructor
    · by_contra! hb
      have hpos : 0 < (j : ℝ)/M - rankCDF draw j := by linarith
      obtain ⟨i,hi⟩ := rankCDF_negative_extremum hM hk draw hj hpos
      linarith only [hb,hi,(h i).2]
    · by_contra! hb
      have hpos : 0 < rankCDF draw j-(j : ℝ)/M := hε.trans_lt hb
      obtain ⟨i,hi⟩ := rankCDF_positive_extremum draw hpos
      exact (not_le_of_lt hb) (hi.trans (h i).1)

end
end SmoothEntropyRelease
