import SmoothEntropyRelease.AffineFiberEstimate

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

def votesAtMost {n : ℕ} (f : Fin n → ℕ) (x : ℕ) : Finset (Fin n) :=
  univ.filter fun i => f i ≤ x

private theorem vote_mono {n : ℕ} (f : Fin n → ℕ) {a b : ℕ} (h : a ≤ b) :
    votesAtMost f a ⊆ votesAtMost f b := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans h⟩

private theorem median_exists {n : ℕ} (hn : 0 < n) (f : Fin n → ℕ) :
    ∃ x : ℕ, n / 2 < (votesAtMost f x).card := by
  let x := ∑ i, f i
  have hx : votesAtMost f x = univ := by
    ext i
    simp only [votesAtMost, mem_filter, mem_univ, true_and, iff_true]
    exact single_le_sum (fun i _ => Nat.zero_le (f i)) (mem_univ i)
  exact ⟨x, by rw [hx, card_univ, Fintype.card_fin]; omega⟩

def fiberMedian {n : ℕ} (hn : 0 < n) (f : Fin n → ℕ) : ℕ :=
  Nat.find (median_exists hn f)

theorem median_le_iff {n : ℕ} (hn : 0 < n) (f : Fin n → ℕ) (x : ℕ) :
    fiberMedian hn f ≤ x ↔ n / 2 < (votesAtMost f x).card := by
  constructor
  · intro h
    exact (Nat.find_spec (median_exists hn f)).trans_le (card_le_card (vote_mono f h))
  · exact Nat.find_min' (median_exists hn f)

/-- Truncating individual counts before taking the median gives the
same capped value as truncating afterward. -/
theorem median_truncate {n : ℕ} (hn : 0 < n) (f : Fin n → ℕ) (cap : ℕ) :
    fiberMedian hn (fun i => min (f i) cap) = min (fiberMedian hn f) cap := by
  apply Nat.le_antisymm
  · apply le_min
    · rw [median_le_iff]
      apply (Nat.find_spec (median_exists hn f)).trans_le
      apply card_le_card
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (min_le_left _ _).trans (mem_filter.mp hi).2⟩
    · rw [median_le_iff]
      have he : votesAtMost (fun i => min (f i) cap) cap = univ := by
        ext i
        simp [votesAtMost, min_le_right]
      rw [he, card_univ, Fintype.card_fin]
      omega
  · let m := fiberMedian hn (fun i => min (f i) cap)
    by_cases h : cap ≤ m
    · exact (min_le_right _ _).trans h
    · have he : votesAtMost (fun i => min (f i) cap) m = votesAtMost f m := by
        ext i
        simp [votesAtMost, min_le_iff, h]
      exact (min_le_left _ _).trans ((median_le_iff hn f m).2 (by
        rw [← he]
        exact Nat.find_spec (median_exists hn _)))

theorem median_in_real_interval {n : ℕ} (hn : 0 < n) (f : Fin n → ℕ) {a b : ℝ}
    (majority : n / 2 < ((univ : Finset (Fin n)).filter fun i => a ≤ (f i : ℝ) ∧ (f i : ℝ) ≤ b).card) :
    a ≤ (fiberMedian hn f : ℝ) ∧ (fiberMedian hn f : ℝ) ≤ b := by
  let m := fiberMedian hn f
  let good := (univ : Finset (Fin n)).filter fun i => a ≤ (f i : ℝ) ∧ (f i : ℝ) ≤ b
  have hv := Nat.find_spec (median_exists hn f)
  constructor
  · by_contra! h
    have dis : Disjoint good (votesAtMost f m) := disjoint_left.mpr fun i hi hj => by
      have h₁ := (mem_filter.mp hi).2.1
      have h₂ : (f i : ℝ) ≤ m := by exact_mod_cast (mem_filter.mp hj).2
      linarith
    have hct := card_le_univ (good ∪ votesAtMost f m)
    rw [card_union_of_disjoint dis, Fintype.card_fin] at hct
    change n / 2 < good.card at majority
    change n / 2 < (votesAtMost f m).card at hv
    omega
  · by_contra! h
    have hsub : good ⊆ votesAtMost f (m - 1) := by
      intro i hi
      have h₁ := (mem_filter.mp hi).2.2
      have hh : (f i : ℝ) < m := h₁.trans_lt h
      have hh' : f i < m := by exact_mod_cast hh
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    have hle := (median_le_iff hn f (m - 1)).2 (majority.trans_le (card_le_card hsub))
    have hp : 0 < m := by
      obtain ⟨i, hi⟩ := card_pos.mp (Nat.zero_le (n / 2) |>.trans_lt majority)
      have h₁ := (mem_filter.mp hi).2.2
      exact_mod_cast (show (0 : ℝ) < m by linarith [show (0 : ℝ) ≤ f i by positivity])
    change m ≤ m - 1 at hle
    omega

def fiberMean (h i : ℕ) : ℝ := (h : ℝ) / (2 : ℝ) ^ i

theorem qualifying_fiber_level {h N B : ℕ} (hB : 0 < B) (hh : 8 * B ≤ h) (hN : h ≤ 2 ^ N) :
    ∃ i : ℕ, 0 < i ∧ i ≤ N ∧ 2 * (B : ℝ) ≤ fiberMean h i ∧ fiberMean h i ≤ 4 * B := by
  have hbn : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hmax : fiberMean h N ≤ 4 * B := by
    unfold fiberMean
    apply (div_le_iff₀ (by positivity)).2
    have hc : (h : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hN
    exact hc.trans (by simpa using mul_le_mul_of_nonneg_right (show 1 ≤ 4 * (B : ℝ) by linarith) (by positivity : 0 ≤ (2 : ℝ) ^ N))
  let pred := fun i => fiberMean h i ≤ 4 * (B : ℝ)
  have ex : ∃ i, pred i := ⟨N, hmax⟩
  let i := Nat.find ex
  have hi : pred i := Nat.find_spec ex
  have hiN : i ≤ N := Nat.find_min' ex hmax
  have hi0 : 0 < i := by
    by_contra! h
    have hz : i = 0 := by omega
    have hh' : 8 * (B : ℝ) ≤ h := by exact_mod_cast hh
    simp [pred, hz, fiberMean] at hi
    linarith
  have hp : 4 * (B : ℝ) < fiberMean h (i - 1) := by
    by_contra! h
    exact (by omega : ¬ i ≤ i - 1) (Nat.find_min' ex h)
  have he : fiberMean h (i - 1) = 2 * fiberMean h i := by
    have e : i = (i - 1) + 1 := by omega
    unfold fiberMean
    conv_rhs => rw [e, pow_succ]
    field_simp
  rw [he] at hp
  exact ⟨i, hi0, hiN, by linarith, hi⟩

/-- On the simultaneous median good event, the estimator always finds
a qualifying level and every qualifying truncated median gives the
stated multiplicative approximation. -/
theorem fiber_median_estimate {h N B : ℕ} (hB : 0 < B) (hh : 8 * B ≤ h) (hN : h ≤ 2 ^ N)
    {λ : ℝ} (hλ : 0 < λ) (hλ' : λ ≤ 1) (med : ℕ → ℕ)
    (good : ∀ i, 0 < i → i ≤ N →
      (fiberMean h i < (B : ℝ) / 4 → med i < B) ∧
      ((B : ℝ) / 4 ≤ fiberMean h i →
        |(med i : ℝ) - fiberMean h i| ≤ λ * fiberMean h i / 2)) :
    let observed := fun i => min (8 * B) (med i)
    (∃ i, 0 < i ∧ i ≤ N ∧ B ≤ observed i ∧ observed i ≤ 6 * B) ∧
    (∀ i, 0 < i → i ≤ N → B ≤ observed i → observed i ≤ 6 * B →
      (h : ℝ) / (1 + λ) ≤ (observed i : ℝ) * (2 : ℝ) ^ i ∧
      (observed i : ℝ) * (2 : ℝ) ^ i ≤ (1 + λ) * h) := by
  intro observed
  constructor
  · obtain ⟨i, hi, hiN, hlo, hhi⟩ := qualifying_fiber_level hB hh hN
    have hB' : 0 < (B : ℝ) := by exact_mod_cast hB
    have ha := abs_le.mp ((good i hi hiN).2 (by linarith))
    have hx : (B : ℝ) ≤ med i := by
      have q : λ * fiberMean h i ≤ fiberMean h i :=
        mul_le_of_le_one_left (by unfold fiberMean; positivity) hλ'
      linarith only [hlo, ha.1, q]
    have hy : (med i : ℝ) ≤ 6 * B := by
      have q : λ * fiberMean h i ≤ fiberMean h i :=
        mul_le_of_le_one_left (by unfold fiberMean; positivity) hλ'
      linarith only [hhi, ha.2, q]
    have hy' : med i ≤ 6 * B := by exact_mod_cast hy
    have he : observed i = med i := min_eq_right (by omega)
    rw [he]
    exact ⟨i, hi, hiN, by exact_mod_cast hx, hy'⟩
  · intro i hi hiN hlo hhi
    have hmed : med i = observed i := by
      dsimp [observed] at hhi ⊢
      by_cases hu : med i ≤ 8 * B
      · exact (min_eq_right hu).symm
      · rw [min_eq_left (le_of_not_ge hu)] at hhi
        omega
    have hm : (B : ℝ) / 4 ≤ fiberMean h i := by
      by_contra! h
      have hf := (good i hi hiN).1 h
      omega
    have ha := abs_le.mp ((good i hi hiN).2 hm)
    have he : fiberMean h i * (2 : ℝ) ^ i = h := by unfold fiberMean; field_simp
    have hl : (1 - λ / 2) * fiberMean h i ≤ (med i : ℝ) := by linarith only [ha.1]
    have hu : (med i : ℝ) ≤ (1 + λ / 2) * fiberMean h i := by linarith only [ha.2]
    have h₂ : 1 / (1 + λ) ≤ 1 - λ / 2 := by
      apply (div_le_iff₀ (by positivity : 0 < 1 + λ)).2
      nlinarith only [mul_nonneg hλ.le (sub_nonneg.mpr hλ')]
    have hμ : 0 ≤ fiberMean h i := by unfold fiberMean; positivity
    rw [← hmed]
    constructor
    · calc
        _ = (1 / (1 + λ) * fiberMean h i) * (2 : ℝ) ^ i := by rw [mul_assoc, he]; ring
        _ ≤ ((1 - λ / 2) * fiberMean h i) * (2 : ℝ) ^ i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hμ) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)
    · calc
        _ ≤ ((1 + λ / 2) * fiberMean h i) * (2 : ℝ) ^ i := mul_le_mul_of_nonneg_right hu (by positivity)
        _ = (1 + λ / 2) * h := by rw [mul_assoc, he]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end
end SmoothEntropyRelease
