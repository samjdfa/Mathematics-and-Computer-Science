import SmoothEntropyRelease.EvenCounts

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

def topCountBound (K B : ℕ) (h : X → ℕ) : Prop :=
  ∀ A : Finset X, A.card = K → countTotal A h ≤ B

theorem balancing_preserves_topBound {K B : ℕ} {h q : X → ℕ}
    (step : balancingStep h q) (top : topCountBound K B h) : topCountBound K B q := by
  obtain ⟨i, j, hij, hgap, rfl⟩ := step
  obtain ⟨_, he⟩ := transferred_is_transport h hij hgap
  let θ := 1 / ((h i : ℝ) - (h j : ℝ))
  have hg : (h j : ℝ) + 2 ≤ (h i : ℝ) := by exact_mod_cast hgap
  have hd : 0 < (h i : ℝ) - (h j : ℝ) := by linarith
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ' : θ ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  intro A hA
  let e : Equiv.Perm X := Equiv.swap i j
  have c₁ : (∑ x ∈ A, (h x : ℝ)) ≤ B := by
    exact_mod_cast top A hA
  have c₂ : (∑ x ∈ A, (h (e x) : ℝ)) ≤ B := by
    rw [← sum_map]
    exact_mod_cast top (A.map e.toEmbedding) (by simpa)
  have hall : (∑ x ∈ A, (transferred h i j x : ℝ)) =
      (1 - θ) * (∑ x ∈ A, (h x : ℝ)) + θ * (∑ x ∈ A, (h (e x) : ℝ)) := by
    simp_rw [← he, transport_mixPermutation, sum_add_distrib, ← mul_sum]
  have hle : (∑ x ∈ A, (transferred h i j x : ℝ)) ≤ B := by
    rw [hall]
    have := add_le_add (mul_le_mul_of_nonneg_left c₁ (sub_nonneg.mpr hθ'))
      (mul_le_mul_of_nonneg_left c₂ hθ)
    linarith
  exact_mod_cast hle

theorem balance_reach_preserves_topBound {K B : ℕ} {h q : X → ℕ}
    (steps : balanceReach h q) (top : topCountBound K B h) : topCountBound K B q := by
  induction steps with
  | refl => exact top
  | tail _ step ih => exact balancing_preserves_topBound step ih

/-- The sum of the K largest counts cannot be below the total obtained
by taking K bins from a single globally even allocation. -/
theorem flat_total_le_topBound {h : X → ℕ} {K B : ℕ} (hX : (univ : Finset X).Nonempty)
    (hK : K ≤ Fintype.card X) (top : topCountBound K B h) :
    K * ((∑ i, h i) / Fintype.card X) + min K ((∑ i, h i) % Fintype.card X) ≤ B := by
  obtain ⟨q, hpath, _, heq, _, even⟩ := even_two_groups (∅ : Finset X) h
  have hsum : (∑ i, q i) = ∑ i, h i := by simpa [countTotal] using heq
  have even' : evenOn univ q := by simpa using even
  obtain ⟨A, hA, htot⟩ := even_top_total q hX even' hK
  have htop := balance_reach_preserves_topBound hpath top A hA
  rw [htot, hsum] at htop
  exact htop

/-- Within a fixed group, equal totals for even allocations determine
every fiber count, including value zero. -/
theorem equal_even_histogram (A : Finset X) {h q : X → ℕ}
    (he : evenOn A h) (qe : evenOn A q) (same : countTotal A h = countTotal A q)
    (k : ℕ) :
    (A.filter fun i => h i = k).card = (A.filter fun i => q i = k).card := by
  classical
  by_cases hempty : A = ∅
  · simp [hempty]
  have hA := nonempty_iff_ne_empty.mpr hempty
  obtain ⟨hvals, hnum⟩ := even_quotient_remainder A h hA he
  obtain ⟨qvals, qnum⟩ := even_quotient_remainder A q hA qe
  rw [← same] at qvals qnum
  let a := countTotal A h / A.card
  by_cases high : k = a + 1
  · subst k
    exact hnum.trans qnum.symm
  by_cases low : k = a
  · subst k
    have hpart (u : X → ℕ) (vals : ∀ i ∈ A, u i = a ∨ u i = a + 1) :
        (A.filter fun i => u i = a).card + (A.filter fun i => u i = a + 1).card = A.card := by
      have heq : (A.filter fun i => ¬ u i = a) = A.filter fun i => u i = a + 1 := by
        ext i
        simp only [mem_filter]
        constructor
        · rintro ⟨hi, hn⟩
          exact ⟨hi, (vals i hi).resolve_left hn⟩
        · rintro ⟨hi, he⟩
          exact ⟨hi, by omega⟩
      rw [← heq]
      exact filter_card_add_filter_neg_card_eq_card _ _
    have hh := hpart h hvals
    have hq := hpart q qvals
    change (A.filter fun i => h i = a + 1).card = _ at hnum
    change (A.filter fun i => q i = a + 1).card = _ at qnum
    omega
  · have erase (u : X → ℕ) (vals : ∀ i ∈ A, u i = a ∨ u i = a + 1) :
        (A.filter fun i => u i = k) = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro i hi
      obtain ⟨hA', hi'⟩ := mem_filter.mp hi
      rcases vals i hA' with h | h <;> omega
    rw [erase h hvals, erase q qvals]

private theorem whole_histogram (A : Finset X) (u : X → ℕ) (k : ℕ) :
    ((univ : Finset X).filter fun i => u i = k).card =
      (A.filter fun i => u i = k).card + (Aᶜ.filter fun i => u i = k).card := by
  have hdis : Disjoint (A.filter fun i => u i = k) (Aᶜ.filter fun i => u i = k) :=
    disjoint_left.mpr fun i hi hc => (mem_compl.mp (mem_filter.mp hc).1) (mem_filter.mp hi).1
  have he :
      (A.filter fun i => u i = k) ∪ (Aᶜ.filter fun i => u i = k) =
        (univ : Finset X).filter fun i => u i = k := by
    ext i
    by_cases hi : i ∈ A <;> simp [hi]
  rw [← he, card_union_of_disjoint hdis]

theorem permute_equal_histogram {h q : X → ℕ}
    (hs : ∀ k, ((univ : Finset X).filter fun i => h i = k).card =
      ((univ : Finset X).filter fun i => q i = k).card) :
    ∃ e : Equiv.Perm X, ∀ i, h (e i) = q i := by
  classical
  let fiber (k : ℕ) : {i // q i = k} ≃ {i // h i = k} :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using (hs k).symm)
  let fromQ : X ≃ Σ k, {i // q i = k} := (Equiv.sigmaFiberEquiv q).symm
  let toH : (Σ k, {i // h i = k}) ≃ X := Equiv.sigmaFiberEquiv h
  let changeFiber := Equiv.sigmaCongrRight fiber
  refine ⟨fromQ.trans (changeFiber.trans toH), ?_⟩
  intro i
  exact (fiber (q i) ⟨i, rfl⟩).2

/-- For already arranged low counts, the even allocation with the target
group total admits a high witness whenever the original law does. -/
theorem balanced_candidate_high (A : Finset X) {h target : X → ℕ} {S R c : ℝ}
    (total : (∑ x, h x) = ∑ x, target x)
    (first : countTotal A target ≤ countTotal A h)
    (ordered : ∀ i ∈ A, ∀ j ∉ A, target j ≤ target i)
    (evenA : evenOn A target) (evenAc : evenOn Aᶜ target)
    (high : ∃ p, probability p ∧ totalVariationMass (fun i => (h i : ℝ) / S) p ≤ R ∧
      collisionMass p ≤ c) :
    ∃ p, probability p ∧ totalVariationMass (fun i => (target i : ℝ) / S) p ≤ R ∧
      collisionMass p ≤ c := by
  obtain ⟨a, ha, haA, haTotal⟩ := align_group_totals A target ordered h total first
  obtain ⟨q, hq, hqA, hqAc, hqEven, hqEvenC⟩ := even_two_groups A a
  have hA : countTotal A q = countTotal A target := hqA.trans haA
  have hAc : countTotal Aᶜ q = countTotal Aᶜ target := by
    have h₁ := sum_compl_add_sum A a
    have h₂ := sum_compl_add_sum A target
    unfold countTotal at hqAc haA ⊢
    omega
  have hist (k : ℕ) :
      ((univ : Finset X).filter fun i => q i = k).card =
        ((univ : Finset X).filter fun i => target i = k).card := by
    rw [whole_histogram A q, whole_histogram A target,
      equal_even_histogram A hqEven evenA hA, equal_even_histogram Aᶜ hqEvenC evenAc hAc]
  obtain ⟨e, he⟩ := permute_equal_histogram hist
  have hhigh := balance_reach_preserves_high (ha.trans hq) S R c high
  have hperm : transport (mixPermutation 1 e) (fun i => (q i : ℝ) / S) =
      fun i => (target i : ℝ) / S := by
    funext i
    simp [transport_mixPermutation, he]
  rw [← hperm]
  exact transport_high (mixPermutation_doublyStochastic zero_le_one le_rfl e) _ hhigh

end
end SmoothEntropyRelease
