import SmoothEntropyRelease.FiberMedian
import SmoothEntropyRelease.InformationTails

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

def finiteEventMass {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ x, if E x then p x else 0

private theorem finiteEventMass_mono {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) {E F : Ω → Prop} (h : ∀ x, E x → F x) :
    finiteEventMass p E ≤ finiteEventMass p F := by
  unfold finiteEventMass
  apply sum_le_sum
  intro x _
  by_cases he : E x
  · simp [he, h x he]
  · by_cases hf : F x <;> simp [he, hf, hp x]

def hashBad {N i : ℕ} (A : Finset (BitStrings N)) (B : ℕ) (λ : ℝ)
    (s : AffineSeed N i) : Prop :=
  if fiberMean A.card i < (B : ℝ) / 4 then B ≤ hashFiberCount A s
  else |(hashFiberCount A s : ℝ) - fiberMean A.card i| > λ * fiberMean A.card i / 2

/-- The single-hash failure bound at both small and large means,
with the exact B=128/lambda² numerical condition. -/
theorem hash_single_failure {N i B : ℕ} (A : Finset (BitStrings N))
    (hB : 0 < B) {λ : ℝ} (hλ : 0 < λ) (hb : 128 ≤ λ ^ 2 * (B : ℝ)) :
    finiteEventMass (uniformLaw (AffineSeed N i)) (hashBad A B λ) ≤ 1 / 4 := by
  let μ := fiberMean A.card i
  let w := uniformLaw (AffineSeed N i)
  let Z (s : AffineSeed N i) : ℝ := hashFiberCount A s
  obtain ⟨hμ, hv⟩ := hash_fiber_moments (i := i) A
  change (∑ s, w s * Z s) = μ at hμ
  change (∑ s, w s * (Z s - μ) ^ 2) = μ * (1 - 1 / (2 : ℝ) ^ i) at hv
  have hB' : 0 < (B : ℝ) := by exact_mod_cast hB
  have hw (s : AffineSeed N i) : 0 ≤ w s := (uniformLaw_probability _).1 s
  by_cases hsmall : μ < (B : ℝ) / 4
  · have hE : (finiteEventMass w (fun s => B ≤ hashFiberCount A s)) * (B : ℝ) ≤ μ := by
      unfold finiteEventMass
      rw [sum_mul, ← hμ]
      apply sum_le_sum
      intro s _
      by_cases hs : B ≤ hashFiberCount A s
      · simp only [if_pos hs]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (hw s)
      · simp [hs, mul_nonneg (hw s) (show 0 ≤ Z s by positivity)]
    have hh : finiteEventMass w (fun s => B ≤ hashFiberCount A s) ≤ μ / B :=
      (le_div_iff₀ hB').2 hE
    have h : μ / (B : ℝ) ≤ 1 / 4 := (div_le_iff₀ hB').2 (by linarith)
    simpa [hashBad, μ, hsmall] using hh.trans h
  · have hlarge : (B : ℝ) / 4 ≤ μ := le_of_not_gt hsmall
    let a := λ * μ / 2
    have hμpos : 0 < μ := (by positivity : 0 < (B : ℝ) / 4).trans_le hlarge
    have ha : 0 < a := by dsimp [a]; positivity
    have hbound : finiteEventMass w (fun s => a < |Z s - μ|) * a ^ 2 ≤ μ := by
      unfold finiteEventMass
      rw [sum_mul]
      calc
        _ ≤ ∑ s, w s * (Z s - μ) ^ 2 := by
          apply sum_le_sum
          intro s _
          by_cases hs : a < |Z s - μ|
          · rw [if_pos hs]
            have hh := pow_le_pow_left₀ ha.le hs.le 2
            rw [sq_abs] at hh
            exact mul_le_mul_of_nonneg_left hh (hw s)
          · simp [hs, mul_nonneg (hw s) (sq_nonneg _)]
        _ ≤ μ := by rw [hv]; exact mul_le_of_le_one_right hμpos.le (sub_le_self _ (by positivity))
    have hE := (le_div_iff₀ (sq_pos_of_pos ha)).2 hbound
    have hden : μ / a ^ 2 ≤ 1 / 8 := by
      have hh := mul_le_mul_of_nonneg_left hlarge (sq_nonneg λ)
      apply (div_le_iff₀ (sq_pos_of_pos ha)).2
      have hλμ : 32 ≤ λ ^ 2 * μ := by nlinarith only [hh, hb]
      have hm := mul_le_mul_of_nonneg_right hλμ hμpos.le
      dsimp [a]
      nlinarith only [hm]
    have hfinal : finiteEventMass w (fun s => a < |Z s - μ|) ≤ 1 / 4 :=
      hE.trans (hden.trans (by norm_num))
    simpa [hashBad, μ, Z, a, hsmall] using hfinal

/-- Failure of the median accuracy guarantee requires more than
half of an odd number of independently hashed counts to fail. -/
theorem hash_median_amplification {N i B n : ℕ} (A : Finset (BitStrings N))
    (hodd : n % 2 = 1) (hB : 0 < B) {λ : ℝ} (hλ : 0 < λ)
    (hb : 128 ≤ λ ^ 2 * (B : ℝ)) :
    let μ := fiberMean A.card i
    let med (tape : Fin n → AffineSeed N i) :=
      fiberMedian (show 0 < n by omega) (fun j => hashFiberCount A (tape j))
    finiteEventMass (tensorLaw (uniformLaw (AffineSeed N i)))
      (fun tape => ¬ ((μ < (B : ℝ) / 4 → med tape < B) ∧
        ((B : ℝ) / 4 ≤ μ → |(med tape : ℝ) - μ| ≤ λ * μ / 2))) ≤
      Real.exp (-(n : ℝ) / 8) := by
  intro μ med
  let w := uniformLaw (AffineSeed N i)
  let I (s : AffineSeed N i) : ℝ := if hashBad A B λ s then 1 else 0
  have hw : probability w := uniformLaw_probability _
  have hI (s : AffineSeed N i) : 0 ≤ I s ∧ I s ≤ 1 := by dsimp [I]; split <;> norm_num
  have hmean : (∑ s, w s * I s) ≤ 1 / 4 := by
    simpa [I, finiteEventMass, mul_ite] using hash_single_failure A hB hλ hb
  have hn : 0 < n := by omega
  have hInd (tape : Fin n → AffineSeed N i) :
      ¬ ((μ < (B : ℝ) / 4 → med tape < B) ∧
        ((B : ℝ) / 4 ≤ μ → |(med tape : ℝ) - μ| ≤ λ * μ / 2)) →
      (n : ℝ) * ((∑ s, w s * I s) + 1 / 4) < totalInformation I tape := by
    let f := fun j => hashFiberCount A (tape j)
    let bad := (univ : Finset (Fin n)).filter fun j => hashBad A B λ (tape j)
    have hcnt : totalInformation I tape = bad.card := by
      simp [totalInformation, I, bad, card_filter, Nat.cast_sum, Nat.cast_ite]
    intro fail
    suffices hbad : n / 2 < bad.card by
      have hc : (n : ℝ) / 2 < (bad.card : ℝ) := by
        have h' : n < 2 * bad.card := by omega
        have h'' : (n : ℝ) < 2 * (bad.card : ℝ) := by exact_mod_cast h'
        linarith
      rw [hcnt]
      exact (mul_le_mul_of_nonneg_left (show (∑ s, w s * I s) + 1 / 4 ≤ 1 / 2 by linarith)
        (by positivity : 0 ≤ (n : ℝ))).trans_lt (by linarith)
    by_contra! hbad
    have hgood : n / 2 < ((univ : Finset (Fin n)).filter (fun j => ¬ hashBad A B λ (tape j))).card := by
      have hsplit := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin n)))
        (p := fun j => hashBad A B λ (tape j))
      rw [card_univ, Fintype.card_fin] at hsplit
      change bad.card + _ = n at hsplit
      omega
    by_cases hc : μ < (B : ℝ) / 4
    · have hmajor : n / 2 < (votesAtMost f (B - 1)).card := by
        apply hgood.trans_le
        apply card_le_card
        intro j hj
        have hj' := (mem_filter.mp hj).2
        have hf : f j < B := by simpa [hashBad, μ, hc, f] using hj'
        exact mem_filter.mpr ⟨mem_univ _, by omega⟩
      have hm := (median_le_iff hn f _).2 hmajor
      exact fail ⟨fun _ => by change fiberMedian hn f < B; omega,
        fun h => (not_le_of_gt hc h).elim⟩
    · let a := λ * μ / 2
      have hmajor : n / 2 < ((univ : Finset (Fin n)).filter fun j =>
          μ - a ≤ (f j : ℝ) ∧ (f j : ℝ) ≤ μ + a).card := by
        apply hgood.trans_le
        apply card_le_card
        intro j hj
        have hh : |(f j : ℝ) - μ| ≤ a := by simpa [hashBad, μ, a, hc, f] using (mem_filter.mp hj).2
        have hi := abs_le.mp hh
        exact mem_filter.mpr ⟨mem_univ _, by constructor <;> linarith [hi.1, hi.2]⟩
      have hh := median_in_real_interval hn f hmajor
      exact fail ⟨fun h => (hc h).elim, fun _ => abs_le.mpr
        ⟨by change -a ≤ (fiberMedian hn f : ℝ) - μ; linarith [hh.1],
          by change (fiberMedian hn f : ℝ) - μ ≤ a; linarith [hh.2]⟩⟩
  apply (finiteEventMass_mono (tensor_probability hw n).1 hInd).trans
  have hh := product_upper_information_tail w I hw n (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 4) hI
  unfold finiteEventMass
  convert hh using 1
  congr 1
  ring

/-- A threshold SAT query can use j pairwise-distinct witnesses.
This is the exact decision predicate used for truncated counting. -/
theorem distinct_witness_count_iff {U : Type*} [Fintype U] [DecidableEq U]
    (S : Finset U) (j : ℕ) :
    j ≤ S.card ↔ ∃ f : Fin j → U, Function.Injective f ∧ ∀ i, f i ∈ S := by
  constructor
  · intro h
    let e := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
    let f (i : Fin j) := e.symm (i.castLE h)
    refine ⟨fun i => (f i).val, ?_, fun i => (f i).property⟩
    intro i k hi
    have he := e.symm.injective (show f i = f k from Subtype.ext hi)
    exact Fin.ext (congrArg Fin.val he)
  · rintro ⟨f, hin, hm⟩
    let g (i : Fin j) : S := ⟨f i, hm i⟩
    have hi : Function.Injective g := fun _ _ h => hin (congrArg Subtype.val h)
    simpa using Fintype.card_le_of_injective g hi

end
end SmoothEntropyRelease
