import SmoothEntropyRelease.OverlapCandidate

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem extend_finset_to_card {A : Finset X} {K : ℕ} (hA : A.card ≤ K)
    (hK : K ≤ Fintype.card X) :
    ∃ B : Finset X, A ⊆ B ∧ B.card = K := by
  classical
  have hspace : K - A.card ≤ Aᶜ.card := by rw [card_compl]; omega
  obtain ⟨C, hC, hc⟩ := exists_subset_card_eq hspace
  have hd : Disjoint A C := disjoint_left.mpr fun x ha hc' => mem_compl.mp (hC hc') ha
  refine ⟨A ∪ C, subset_union_left, ?_⟩
  rw [card_union_of_disjoint hd, hc]
  omega

private theorem choose_top_set (h : X → ℕ) (A : Finset X) :
    ∃ B : Finset X, B.card = A.card ∧ topCountBound A.card (countTotal B h) h := by
  classical
  let sets := (univ : Finset X).powersetCard A.card
  have hn : sets.Nonempty := ⟨A, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  let sums := sets.image fun B => countTotal B h
  let top := sums.max' (hn.image _)
  obtain ⟨B, hB, ht⟩ := mem_image.mp (max'_mem sums (hn.image _))
  have hBcard := (mem_powersetCard.mp hB).2
  refine ⟨B, hBcard, ?_⟩
  intro C hC
  rw [ht]
  exact le_max' _ _ (mem_image.mpr ⟨C, mem_powersetCard.mpr ⟨subset_univ _, hC⟩, rfl⟩)

private theorem relabel_equal_sets {A B : Finset X} (hAB : A.card = B.card) :
    ∃ e : Equiv.Perm X, ∀ i, e i ∈ B ↔ i ∈ A := by
  classical
  let source (x : X) : Bool := decide (x ∈ A)
  let target (x : X) : Bool := decide (x ∈ B)
  have hcards (b : Bool) : Fintype.card {x // source x = b} =
      Fintype.card {x // target x = b} := by
    cases b
    · have hcompl : Aᶜ.card = Bᶜ.card := by simp [card_compl, hAB]
      simpa [source, target, Fintype.card_subtype] using hcompl
    · simpa [source, target, Fintype.card_subtype] using hAB
  let f (b : Bool) : {x // source x = b} ≃ {x // target x = b} :=
    Fintype.equivOfCardEq (hcards b)
  let e := (Equiv.sigmaFiberEquiv source).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv target))
  refine ⟨e, ?_⟩
  intro i
  have hi : target (e i) = source i := (f (source i) ⟨i, rfl⟩).2
  change decide (e i ∈ B) = decide (i ∈ A) at hi
  exact decide_eq_decide_iff.mp hi

private theorem relabel_countTotal (h : X → ℕ) (e : Equiv.Perm X) (A : Finset X) :
    countTotal A (fun x => h (e x)) = countTotal (A.map e.toEmbedding) h := by
  exact (sum_map A e.toEmbedding h).symm

private theorem mapped_eq {A B : Finset X} {e : Equiv.Perm X}
    (he : ∀ i, e i ∈ B ↔ i ∈ A) : A.map e.toEmbedding = B := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    exact (he i).2 hi
  · intro hx
    refine mem_map.mpr ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    apply (he _).1
    simpa using hx

def integerOverlap (S K threshold : ℕ) (R c : ℝ) : Prop :=
  ∃ h : X → ℕ, (∑ i, h i) = S ∧
    (∃ B : Finset X, B.card ≤ K ∧ threshold ≤ countTotal B h) ∧
    ∃ q, probability q ∧ totalVariationMass (fun i => (h i : ℝ) / S) q ≤ R ∧
      collisionMass q ≤ c

/-- The finite overlap test for all integer samplers, with no assumption
that the original low set was designated or had exactly K labels. -/
theorem integer_overlap_candidate_iff (A : Finset X) (candidate : X → ℕ)
    {S threshold : ℕ} {R c : ℝ}
    (hA : 0 < A.card) (hC : 0 < Aᶜ.card)
    (total : ∑ x, candidate x = S)
    (group : countTotal A candidate = candidateGroupTotal S A.card (Fintype.card X) threshold)
    (ordered : ∀ i ∈ A, ∀ j ∉ A, candidate j ≤ candidate i)
    (evenA : evenOn A candidate) (evenC : evenOn Aᶜ candidate) :
    integerOverlap (X := X) S A.card threshold R c ↔
      ∃ q, probability q ∧ totalVariationMass (fun i => (candidate i : ℝ) / S) q ≤ R ∧
        collisionMass q ≤ c := by
  constructor
  · rintro ⟨h, hsum, ⟨C, hc, hlow⟩, hhigh⟩
    obtain ⟨T, ht, hT⟩ := choose_top_set h A
    obtain ⟨B, hCB, hb⟩ := extend_finset_to_card hc (card_le_univ A)
    have hTl : threshold ≤ countTotal T h := by
      calc
        _ ≤ countTotal C h := hlow
        _ ≤ countTotal B h := sum_le_sum_of_subset_of_nonneg hCB fun _ _ _ => Nat.zero_le _
        _ ≤ _ := hT B hb
    obtain ⟨e, he⟩ := relabel_equal_sets ht.symm
    let aligned (i : X) := h (e i)
    have hmap : A.map e.toEmbedding = T := mapped_eq he
    have hfirst : countTotal A aligned = countTotal T h := by
      rw [relabel_countTotal, hmap]
    have hall : (∑ i, aligned i) = S := by rw [Equiv.sum_comp e h, hsum]
    have alignedTop : topCountBound A.card (countTotal A aligned) aligned := by
      intro B hB
      rw [relabel_countTotal, hfirst]
      exact hT _ (by simpa)
    have transport_eq : transport (mixPermutation 1 e) (fun i => (h i : ℝ) / S) =
        fun i => (aligned i : ℝ) / S := by
      funext i
      simp [transport_mixPermutation, aligned]
    have high' := transport_high (mixPermutation_doublyStochastic zero_le_one le_rfl e) _ hhigh
    rw [transport_eq] at high'
    apply (designated_overlap_iff A candidate hA hC total group ordered evenA evenC).1
    exact ⟨aligned, hall, hTl.trans hfirst.symm.le, alignedTop, high'⟩
  · intro h
    refine ⟨candidate, total, ⟨A, le_rfl, ?_⟩, h⟩
    rw [group]
    exact le_max_right _ _

/-- Rounding the low concentration threshold is exact in seed units. -/
theorem concentration_count_iff (A : Finset X) (h : X → ℕ) {S : ℕ} {η : ℝ}
    (hS : 0 < S) (hη : η ≤ 1) :
    1 - η ≤ groupMass A (fun i => (h i : ℝ) / S) ↔
      (⌈(S : ℝ) * (1 - η)⌉ : ℤ).toNat ≤ countTotal A h := by
  have hs : 0 < (S : ℝ) := by exact_mod_cast hS
  have hceil : 0 ≤ ⌈(S : ℝ) * (1 - η)⌉ := by
    exact Int.ceil_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hη))
  unfold groupMass
  rw [← sum_div, le_div_iff₀ hs]
  have he : (∑ i ∈ A, (h i : ℝ)) = (countTotal A h : ℝ) := by
    simp [countTotal]
  rw [he, mul_comm (1 - η)]
  constructor
  · intro hh
    have hg : ⌈(S : ℝ) * (1 - η)⌉ ≤ (countTotal A h : ℤ) :=
      Int.ceil_le.mpr (by simpa using hh)
    exact Int.toNat_le.mpr (by exact_mod_cast hg)
  · intro hh
    have hg : ⌈(S : ℝ) * (1 - η)⌉ ≤ (countTotal A h : ℤ) := by
      have hcast : ((⌈(S : ℝ) * (1 - η)⌉ : ℤ).toNat : ℤ) ≤ (countTotal A h : ℤ) := by
        exact_mod_cast hh
      rwa [Int.toNat_of_nonneg hceil] at hcast
    simpa using (Int.ceil_le.mp hg)

end
end SmoothEntropyRelease
