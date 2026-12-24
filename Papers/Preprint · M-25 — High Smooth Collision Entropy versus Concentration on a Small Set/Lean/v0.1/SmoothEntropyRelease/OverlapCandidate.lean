import SmoothEntropyRelease.FiniteOverlap

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

def evenGroupCounts (A highA highC : Finset X) (s t : ℕ) (i : X) : ℕ :=
  if i ∈ A then s / A.card + (if i ∈ highA then 1 else 0)
  else t / Aᶜ.card + (if i ∈ highC then 1 else 0)

theorem exists_even_group_counts (A : Finset X) (hA : 0 < A.card)
    (hC : 0 < Aᶜ.card) (s t : ℕ) :
    ∃ h : X → ℕ, countTotal A h = s ∧ countTotal Aᶜ h = t ∧
      evenOn A h ∧ evenOn Aᶜ h ∧
      (∀ i ∈ A, s / A.card ≤ h i) ∧
      (∀ j ∉ A, h j ≤ t / Aᶜ.card + (if t % Aᶜ.card = 0 then 0 else 1)) := by
  classical
  obtain ⟨B, hB, hcB⟩ := exists_subset_card_eq (Nat.mod_lt s hA).le
  obtain ⟨C, hCC, hcC⟩ := exists_subset_card_eq (Nat.mod_lt t hC).le
  let h := evenGroupCounts A B C s t
  have inA (i : X) (hi : i ∈ A) :
      h i = s / A.card + (if i ∈ B then 1 else 0) := by simp [h, evenGroupCounts, hi]
  have inC (i : X) (hi : i ∈ Aᶜ) :
      h i = t / Aᶜ.card + (if i ∈ C then 1 else 0) := by
    simp [h, evenGroupCounts, mem_compl.mp hi]
  have sum_const_indicator (P Q : Finset X) (hQP : Q ⊆ P) (n : ℕ) :
      (∑ i ∈ P, (n + if i ∈ Q then 1 else 0)) = P.card * n + Q.card := by
    rw [sum_add_distrib]
    simp [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hQP]
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      _ = ∑ i ∈ A, s / A.card + (if i ∈ B then 1 else 0) := sum_congr rfl inA
      _ = s := by rw [sum_const_indicator A B hB, hcB, Nat.div_add_mod]
  · calc
      _ = ∑ i ∈ Aᶜ, t / Aᶜ.card + (if i ∈ C then 1 else 0) := sum_congr rfl inC
      _ = t := by rw [sum_const_indicator Aᶜ C hCC, hcC, Nat.div_add_mod]
  · intro i hi j hj
    rw [inA i hi, inA j hj]
    split <;> split <;> omega
  · intro i hi j hj
    rw [inC i hi, inC j hj]
    split <;> split <;> omega
  · intro i hi
    rw [inA i hi]
    omega
  · intro i hi
    rw [inC i (mem_compl.mpr hi)]
    by_cases hzero : t % Aᶜ.card = 0
    · have he : C = ∅ := card_eq_zero.mp (hcC.trans hzero)
      simp [hzero, he]
    · simp only [if_neg hzero]
      split <;> omega

def flatGroupTotal (S K D : ℕ) : ℕ := K * (S / D) + min K (S % D)

def candidateGroupTotal (S K D threshold : ℕ) : ℕ := max (flatGroupTotal S K D) threshold

/-- At the globally flat top-K total there is a pivot count that bounds
every first-block count below and every other count above. Moving
additional seed mass to the first block preserves that ordering. -/
theorem flat_pivot {S K D : ℕ} (hK : 0 < K) (hKD : K < D) :
    ∃ p : ℕ, K * p ≤ flatGroupTotal S K D ∧
      S ≤ flatGroupTotal S K D + (D - K) * p ∧ flatGroupTotal S K D ≤ S := by
  let q := S / D
  let r := S % D
  have hr : r < D := Nat.mod_lt S (by omega)
  have hsum : D * q + r = S := Nat.div_add_mod S D
  have hx : D = K + (D - K) := by omega
  have hexpand : D * q = K * q + (D - K) * q := by rw [hx, add_mul]
  by_cases hsmall : r < K
  · have hflat : flatGroupTotal S K D = K * q + r := by
      simp [flatGroupTotal, q, r, min_eq_right hsmall.le]
    refine ⟨q, ?_, ?_, ?_⟩ <;> rw [hflat] <;> omega
  · have hlarge : K ≤ r := by omega
    have hflat : flatGroupTotal S K D = K * q + K := by
      simp [flatGroupTotal, q, r, min_eq_left hlarge]
    refine ⟨q + 1, ?_, ?_, ?_⟩ <;> rw [hflat] <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega

private theorem upper_even_count_le {t d p : ℕ} (hd : 0 < d) (ht : t ≤ d * p) :
    t / d + (if t % d = 0 then 0 else 1) ≤ p := by
  have hh := Nat.div_add_mod t d
  by_cases hz : t % d = 0
  · simp only [if_pos hz, add_zero]
    by_contra! h
    have hmul := Nat.mul_le_mul_left d (show p + 1 ≤ t / d by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  · simp only [if_neg hz]
    by_contra! h
    have hmul := Nat.mul_le_mul_left d (show p ≤ t / d by omega)
    omega

theorem designated_candidate_exists (A : Finset X) {S threshold : ℕ}
    (hA : 0 < A.card) (hC : 0 < Aᶜ.card) (hthreshold : threshold ≤ S) :
    let s := candidateGroupTotal S A.card (Fintype.card X) threshold
    ∃ h : X → ℕ, (∑ x, h x) = S ∧ countTotal A h = s ∧
      evenOn A h ∧ evenOn Aᶜ h ∧ (∀ i ∈ A, ∀ j ∉ A, h j ≤ h i) := by
  intro s
  have hD : Fintype.card X = A.card + Aᶜ.card := by rw [card_compl]; have := card_le_univ A; omega
  obtain ⟨p, hpA, hpC, hflat⟩ := flat_pivot (S := S) hA (by omega : A.card < Fintype.card X)
  have hs : s ≤ S := max_le hflat hthreshold
  obtain ⟨h, ha, hc, heA, heC, lower, upper⟩ := exists_even_group_counts A hA hC s (S - s)
  have hsum : (∑ x, h x) = S := by
    have h := sum_compl_add_sum A h
    change countTotal Aᶜ _ + countTotal A _ = _ at h
    omega
  have hp : p ≤ s / A.card := by
    apply (Nat.le_div_iff_mul_le hA).2
    rw [Nat.mul_comm]
    exact hpA.trans (le_max_left _ _)
  have htail : S - s ≤ Aᶜ.card * p := by
    have hflatS : flatGroupTotal S A.card (Fintype.card X) ≤ s := le_max_left _ _
    have he : Fintype.card X - A.card = Aᶜ.card := by omega
    rw [he] at hpC
    omega
  refine ⟨h, hsum, ha, heA, heC, ?_⟩
  intro i hi j hj
  exact (upper j hj).trans ((upper_even_count_le hC htail).trans (hp.trans (lower i hi)))

/-- The balanced candidate dominates every low witness whose designated
set consists of its top K counts. The count threshold is in seed units. -/
theorem designated_overlap_iff (A : Finset X) (candidate : X → ℕ)
    {S threshold : ℕ} {R c : ℝ}
    (hA : 0 < A.card) (hC : 0 < Aᶜ.card)
    (total : ∑ i, candidate i = S)
    (group : countTotal A candidate = candidateGroupTotal S A.card (Fintype.card X) threshold)
    (ordered : ∀ i ∈ A, ∀ j ∉ A, candidate j ≤ candidate i)
    (evenA : evenOn A candidate) (evenC : evenOn Aᶜ candidate) :
    (∃ h : X → ℕ, (∑ i, h i) = S ∧ threshold ≤ countTotal A h ∧
      topCountBound A.card (countTotal A h) h ∧
      ∃ q, probability q ∧ totalVariationMass (fun i => (h i : ℝ) / S) q ≤ R ∧
        collisionMass q ≤ c) ↔
      ∃ q, probability q ∧ totalVariationMass (fun i => (candidate i : ℝ) / S) q ≤ R ∧
        collisionMass q ≤ c := by
  constructor
  · rintro ⟨h, htotal, hlow, htop, hhigh⟩
    have hflat := flat_total_le_topBound (h := h) (show (univ : Finset X).Nonempty from
      ⟨(card_pos.mp hA).choose, mem_univ _⟩) (card_le_univ A) htop
    have hcomp : countTotal A candidate ≤ countTotal A h := by
      rw [group]
      exact max_le (by simpa [flatGroupTotal, htotal] using hflat) hlow
    exact balanced_candidate_high A (htotal.trans total.symm) hcomp ordered evenA evenC hhigh
  · intro hhigh
    refine ⟨candidate, total, ?_, ?_, hhigh⟩
    · rw [group]
      exact le_max_right _ _
    · intro B hB
      have diffCard : (B \ A).card = (A \ B).card := by
        have h₁ := card_sdiff_add_card_inter B A
        have h₂ := card_sdiff_add_card_inter A B
        rw [inter_comm B A] at h₁
        omega
      by_cases hEmpty : B \ A = ∅
      · have hsub := sdiff_eq_empty_iff_subset.mp hEmpty
        exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hEmpty
        let p := (B \ A).image candidate |>.max' ((nonempty_iff_ne_empty.mpr hEmpty).image candidate)
        have hp_mem : p ∈ (B \ A).image candidate := max'_mem _ _
        obtain ⟨j, hj, hjp⟩ := mem_image.mp hp_mem
        have hleft : (∑ k ∈ B \ A, candidate k) ≤ (B \ A).card * p := by
          simpa using (sum_le_sum (s := B \ A) (fun k hk =>
            le_max' _ _ (mem_image_of_mem candidate hk)))
        have hright : (A \ B).card * p ≤ ∑ k ∈ A \ B, candidate k := by
          have he (k : X) (hk : k ∈ A \ B) : p ≤ candidate k := by
            rw [← hjp]
            exact ordered k (mem_sdiff.mp hk).1 j (mem_sdiff.mp hj).2
          simpa using (sum_le_sum (s := A \ B) he)
        have hsumB := sum_sdiff (inter_subset_left : B ∩ A ⊆ B)
          (f := candidate)
        have hsumA := sum_sdiff (inter_subset_left : A ∩ B ⊆ A)
          (f := candidate)
        rw [show B \ (B ∩ A) = B \ A by ext k; simp; tauto, inter_comm B A] at hsumB
        rw [show A \ (A ∩ B) = A \ B by ext k; simp; tauto] at hsumA
        unfold countTotal
        omega

end
end SmoothEntropyRelease
