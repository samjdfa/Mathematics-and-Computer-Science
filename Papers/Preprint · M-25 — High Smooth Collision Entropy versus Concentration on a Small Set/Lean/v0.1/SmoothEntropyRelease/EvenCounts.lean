import SmoothEntropyRelease.IntegerAllocation

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem quotient_remainder_unique {d q r s : ℕ} (hr : r < d) (hs : s = d * q + r) :
    s / d = q ∧ s % d = r := by
  have hmod := Nat.mod_lt s (by omega : 0 < d)
  have hsum := Nat.div_add_mod s d
  have hq : s / d = q := by
    rcases lt_trichotomy (s / d) q with h | h | h
    · have hle := Nat.mul_le_mul_left d (show s / d + 1 ≤ q by omega)
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
    · exact h
    · have hle := Nat.mul_le_mul_left d (show q + 1 ≤ s / d by omega)
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
  exact ⟨hq, by rw [hq] at hsum; omega⟩

/-- In a nonempty even group, the smaller count is the quotient and
the number of larger counts is the remainder. -/
theorem even_quotient_remainder (A : Finset X) (h : X → ℕ)
    (hA : A.Nonempty) (he : evenOn A h) :
    (∀ i ∈ A, h i = countTotal A h / A.card ∨ h i = countTotal A h / A.card + 1) ∧
    (A.filter fun i => h i = countTotal A h / A.card + 1).card =
      countTotal A h % A.card := by
  classical
  let base := (A.image h).min' (hA.image h)
  have hbmem : base ∈ A.image h := min'_mem _ _
  obtain ⟨j, hj, hbase⟩ := mem_image.mp hbmem
  have bounds (i : X) (hi : i ∈ A) : base ≤ h i ∧ h i ≤ base + 1 := by
    refine ⟨min'_le _ _ (mem_image_of_mem h hi), ?_⟩
    rw [← hbase]
    exact he i hi j hj
  let high := A.filter fun i => h i = base + 1
  have hn : high.card < A.card := by
    apply card_lt_card
    apply ssubset_iff_subset_ne.mpr
    refine ⟨filter_subset _ _, ?_⟩
    intro hs
    have hmem : j ∈ high := hs.symm ▸ hj
    have heq := (mem_filter.mp hmem).2
    omega
  have hsum : countTotal A h = A.card * base + high.card := by
    have point (i : X) (hi : i ∈ A) : h i = base + (if h i = base + 1 then 1 else 0) := by
      have hh := bounds i hi
      split <;> omega
    calc
      _ = ∑ i ∈ A, base + (if h i = base + 1 then 1 else 0) := sum_congr rfl point
      _ = _ := by simp [high, sum_add_distrib, sum_boole]
  obtain ⟨hq, hr⟩ := quotient_remainder_unique hn hsum
  rw [hq, hr]
  refine ⟨?_, rfl⟩
  intro i hi
  have hh := bounds i hi
  omega

/-- The K largest counts of a globally even allocation have the total
used by the finite overlap theorem. The extremizing set includes all
large bins when fewer than K exist and only large bins otherwise. -/
theorem even_top_total (h : X → ℕ) (hX : (univ : Finset X).Nonempty)
    (even : evenOn univ h) {K : ℕ} (hK : K ≤ Fintype.card X) :
    ∃ A : Finset X, A.card = K ∧
      countTotal A h = K * ((∑ i, h i) / Fintype.card X) +
        min K ((∑ i, h i) % Fintype.card X) := by
  classical
  obtain ⟨hcounts, hnumber⟩ := even_quotient_remainder univ h hX even
  let base := (∑ i, h i) / Fintype.card X
  let high := (univ : Finset X).filter fun i => h i = base + 1
  have hnumber' : high.card = (∑ i, h i) % Fintype.card X := by
    simpa [high, base, countTotal] using hnumber
  have sumOn (A : Finset X) : countTotal A h = A.card * base + (A ∩ high).card := by
    have each (i : X) : h i = base + (if i ∈ high then 1 else 0) := by
      have h := hcounts i (mem_univ _)
      simp only [countTotal, card_univ] at h
      rcases h with h | h
      · simp [high, h, base]
      · simp [high, h, base]
    simp_rw [countTotal, each, sum_add_distrib]
    simp [sum_boole, filter_mem_eq_inter]
  by_cases hsmall : high.card ≤ K
  · have hspace : K - high.card ≤ highᶜ.card := by
      have h := card_compl high
      omega
    obtain ⟨L, hL, hc⟩ := exists_subset_card_eq hspace
    have disjoint : Disjoint high L := disjoint_left.mpr (fun x hx hxl => mem_compl.mp (hL hxl) hx)
    let A := high ∪ L
    have hAc : A.card = K := by
      dsimp [A]
      rw [card_union_of_disjoint disjoint, hc]
      omega
    have hI : A ∩ high = high := inter_eq_right.mpr subset_union_left
    exact ⟨A, hAc, by rw [sumOn, hAc, hI, ← hnumber', min_eq_right hsmall]⟩
  · have hlarge : K ≤ high.card := by omega
    obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq hlarge
    have hI : A ∩ high = A := inter_eq_left.mpr hA
    exact ⟨A, hAc, by rw [sumOn, hAc, hI, hAc, ← hnumber', min_eq_left hlarge]⟩

/-- Smoothing high witnesses survive every allowed integer transfer.
Normalization is by the same seed total throughout the chain. -/
theorem balance_reach_preserves_high {h q : X → ℕ} (steps : balanceReach h q)
    (S R c : ℝ)
    (high : ∃ p, probability p ∧
      totalVariationMass (fun i => (h i : ℝ) / S) p ≤ R ∧ collisionMass p ≤ c) :
    ∃ p, probability p ∧
      totalVariationMass (fun i => (q i : ℝ) / S) p ≤ R ∧ collisionMass p ≤ c := by
  induction steps with
  | refl => exact high
  | @tail a b _ step ih =>
      obtain ⟨i, j, hij, hgap, rfl⟩ := step
      obtain ⟨hs, he⟩ := transferred_is_transport a hij hgap
      let θ := 1 / ((a i : ℝ) - (a j : ℝ))
      let M := mixPermutation θ (Equiv.swap i j)
      have ht : transport M (fun k => (a k : ℝ) / S) =
          fun k => (transferred a i j k : ℝ) / S := by
        funext k
        unfold transport
        simp_rw [← mul_div_assoc]
        rw [← sum_div]
        change transport M (fun i => (a i : ℝ)) k / S = _
        rw [he]
      rw [← ht]
      exact transport_high hs _ ih

end
end SmoothEntropyRelease
