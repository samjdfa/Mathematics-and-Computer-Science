import SmoothEntropyRelease.FiberConfidence
import SmoothEntropyRelease.ThresholdSearch

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

private theorem sum_dependent_product {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] (f : ∀ i, A i → ℝ) :
    (∑ x : ∀ i, A i, ∏ i, f i (x i)) = ∏ i, ∑ x, f i x := by
  induction n with
  | zero => simp
  | succ n ih =>
      let e : (∀ i : Fin (n+1), A i) ≃ A 0 × (∀ i : Fin n, A i.succ) :=
        { toFun := fun x => (x 0, fun i => x i.succ)
          invFun := fun x => Fin.cases x.1 x.2
          left_inv := by intro x; funext i; exact Fin.cases rfl (fun _ => rfl) i
          right_inv := by intro x; rfl }
      have h :
          (∑ x : ∀ i : Fin (n+1), A i, ∏ i, f i (x i)) =
            ∑ y : A 0 × (∀ i : Fin n, A i.succ), f 0 y.1 * ∏ i, f i.succ (y.2 i) := by
        apply Fintype.sum_equiv e
        intro x
        rw [Fin.prod_univ_succ]
        rfl
      rw [h,Fintype.sum_prod_type,Fin.prod_univ_succ]
      simp_rw [← mul_sum,ih,← sum_mul]

theorem level_marginal {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    (p : ∀ i, A i → ℝ) (hp : ∀ i, ∑ a, p i a = 1) (i : Fin n) (E : A i → Prop) :
    finiteEventMass (fun a => ∏ j, p j (a j)) (fun a => E (a i)) =
      finiteEventMass (p i) E := by
  let q (j : Fin n) (a : A j) : ℝ :=
    if h : j = i then if E (h ▸ a) then p j a else 0 else p j a
  have hprod (a : ∀ i, A i) :
      (if E (a i) then ∏ j, p j (a j) else 0) = ∏ j, q j (a j) := by
    by_cases he : E (a i)
    · rw [if_pos he]
      apply prod_congr rfl
      intro j _
      by_cases hji : j = i
      · subst j
        simp [q,he]
      · simp [q,hji]
    · rw [if_neg he]
      symm
      apply prod_eq_zero (mem_univ i)
      simp [q,he]
  unfold finiteEventMass
  simp_rw [hprod]
  rw [sum_dependent_product]
  rw [← prod_erase_mul _ _ (mem_univ i)]
  have hrest : (∏ j ∈ (univ : Finset (Fin n)).erase i, ∑ a, q j a) = 1 := by
    apply prod_eq_one
    intro j hj
    simpa [q,(mem_erase.mp hj).1] using hp j
  rw [hrest,one_mul]
  simp [q]

abbrev FiberTapes (N n : ℕ) := ∀ i : Fin N, Fin n → AffineSeed N (i.val+1)

def fiberTapeLaw {N n : ℕ} (a : FiberTapes N n) : ℝ :=
  ∏ i, tensorLaw (uniformLaw (AffineSeed N (i.val+1))) (a i)

def levelMedian {N n : ℕ} (A : Finset (BitStrings N)) (hn : 0 < n)
    (tape : FiberTapes N n) (i : Fin N) : ℕ :=
  fiberMedian hn fun j => hashFiberCount A (tape i j)

def levelAccurate {N n : ℕ} (A : Finset (BitStrings N)) (B : ℕ) (λ : ℝ) (hn : 0 < n)
    (tape : FiberTapes N n) (i : Fin N) : Prop :=
  (fiberMean A.card (i.val+1) < (B : ℝ)/4 → levelMedian A hn tape i < B) ∧
  ((B : ℝ)/4 ≤ fiberMean A.card (i.val+1) →
    |(levelMedian A hn tape i : ℝ) - fiberMean A.card (i.val+1)| ≤
      λ * fiberMean A.card (i.val+1) / 2)

theorem fiberTape_probability (N n : ℕ) : probability (fiberTapeLaw (N := N) (n := n)) := by
  have h (i : Fin N) := tensor_probability (uniformLaw_probability (AffineSeed N (i.val+1))) n
  refine ⟨fun a => prod_nonneg fun i _ => (h i).1 (a i),?_⟩
  unfold fiberTapeLaw
  simp_rw [sum_dependent_product, (h _).2,prod_const_one]

theorem all_level_medians {N n B : ℕ} (A : Finset (BitStrings N)) (hodd : n % 2 = 1)
    (hB : 0 < B) {λ : ℝ} (hλ : 0 < λ) (hnum : 128 ≤ λ^2 * (B : ℝ)) :
    let hn : 0 < n := by omega
    finiteEventMass fiberTapeLaw
      (fun tape : FiberTapes N n => ∃ i, ¬ levelAccurate A B λ hn tape i) ≤
      (N : ℝ) * Real.exp (-(n : ℝ) / 8) := by
  intro hn
  let event (tape : FiberTapes N n) (i : Fin N) : Prop := ¬ levelAccurate A B λ hn tape i
  have hlevel (i : Fin N) :
      finiteEventMass fiberTapeLaw (fun tape => event tape i) ≤ Real.exp (-(n : ℝ)/8) := by
    let E (t : Fin n → AffineSeed N (i.val+1)) : Prop :=
      ¬ ((fiberMean A.card (i.val+1) < (B : ℝ)/4 →
            fiberMedian hn (fun j => hashFiberCount A (t j)) < B) ∧
          ((B : ℝ)/4 ≤ fiberMean A.card (i.val+1) →
            |(fiberMedian hn (fun j => hashFiberCount A (t j)) : ℝ) -
              fiberMean A.card (i.val+1)| ≤ λ * fiberMean A.card (i.val+1)/2))
    change finiteEventMass fiberTapeLaw (fun tape => E (tape i)) ≤ _
    unfold fiberTapeLaw
    rw [level_marginal _ (fun j => (tensor_probability
      (uniformLaw_probability (AffineSeed N (j.val+1))) n).2)]
    exact hash_median_amplification (i := i.val+1) A hodd hB hλ hnum
  calc
    _ ≤ ∑ i : Fin N, finiteEventMass fiberTapeLaw (fun tape => event tape i) := by
      unfold finiteEventMass
      rw [sum_comm]
      apply sum_le_sum
      intro tape _
      by_cases hf : ∃ i, event tape i
      · obtain ⟨i,hi⟩ := hf
        rw [if_pos ⟨i,hi⟩]
        calc
          _ = (if event tape i then fiberTapeLaw tape else 0) := by simp [hi]
          _ ≤ _ := single_le_sum (fun j _ => by
            split <;> simp [(fiberTape_probability N n).1 tape]) (mem_univ i)
      · simp only [if_neg hf]
        apply sum_nonneg
        intro i _
        split <;> simp [(fiberTape_probability N n).1 tape]
    _ ≤ _ := by
      simpa [nsmul_eq_mul] using sum_le_sum (s := (univ : Finset (Fin N))) (fun i _ => hlevel i)

def truncatedFiberEstimate {N n B : ℕ} (A : Finset (BitStrings N)) (hn : 0 < n)
    (tape : FiberTapes N n) : ℕ :=
  if A.card < 8*B then A.card else
    let observed (i : Fin N) := min (8*B) (levelMedian A hn tape i)
    let candidates := (univ : Finset (Fin N)).filter fun i => B ≤ observed i ∧ observed i ≤ 6*B
    if hc : candidates.Nonempty then
      let j := candidates.min' hc
      observed j * 2^(j.val+1)
    else 0

theorem truncatedFiberEstimate_good {N n B : ℕ} (A : Finset (BitStrings N))
    (hB : 0 < B) (hn : 0 < n) {λ : ℝ} (hλ : 0 < λ) (hλ' : λ ≤ 1) (tape : FiberTapes N n)
    (hgood : ∀ i, levelAccurate A B λ hn tape i) :
    (A.card : ℝ)/(1+λ) ≤ (truncatedFiberEstimate (B := B) A hn tape : ℝ) ∧
      (truncatedFiberEstimate (B := B) A hn tape : ℝ) ≤ (1+λ) * A.card := by
  unfold truncatedFiberEstimate
  by_cases hsmall : A.card < 8*B
  · rw [if_pos hsmall]
    constructor
    · exact div_le_self (by positivity) (by linarith)
    · exact le_mul_of_one_le_left (by positivity) (by linarith)
  · rw [if_neg hsmall]
    have hN : A.card ≤ 2^N := by
      simpa [BitStrings,Fintype.card_pi] using (card_le_univ A)
    let med (i : ℕ) := if h : 0 < i ∧ i ≤ N then levelMedian A hn tape ⟨i-1,by omega⟩ else 0
    have hmed (i : Fin N) : med (i.val+1) = levelMedian A hn tape i := by simp [med,i.isLt]
    obtain ⟨⟨i,hi,hiN,hlo,hhi⟩,hest⟩ :=
      fiber_median_estimate hB (le_of_not_gt hsmall) hN hλ hλ' med (by
        intro i hi hiN
        have e : i-1+1 = i := by omega
        simpa [levelAccurate, med,hi,hiN,e] using hgood ⟨i-1,by omega⟩)
    let C := (univ : Finset (Fin N)).filter fun i =>
      B ≤ min (8*B) (levelMedian A hn tape i) ∧ min (8*B) (levelMedian A hn tape i) ≤ 6*B
    have e : (i-1)+1 = i := by omega
    have hc : C.Nonempty := ⟨⟨i-1,by omega⟩, mem_filter.mpr ⟨mem_univ _,by
      simpa [med,hi,hiN] using And.intro hlo hhi⟩⟩
    change (A.card : ℝ) / (1+λ) ≤
      (if h : C.Nonempty then min (8*B) (levelMedian A hn tape (C.min' h)) * 2 ^ ((C.min' h).val+1)
        else 0 : ℕ) ∧ _
    rw [dif_pos hc]
    let j := C.min' hc
    have hj := (mem_filter.mp (min'_mem C hc)).2
    have := hest (j.val+1) (by omega) j.isLt (by simpa [hmed] using hj.1)
      (by simpa [hmed] using hj.2)
    simpa [hmed,Nat.cast_mul,Nat.cast_pow] using this

/-- The strict threshold predicate is padded by a sentinel at cap+1.
Its first true point determines the capped count, including zero. -/
def cappedThreshold (A : Finset (BitStrings N)) (cap j : ℕ) : Bool :=
  decide (cap < j ∨ A.card < j)

theorem capped_count_search {N cap budget : ℕ} (A : Finset (BitStrings N))
    (hbudget : cap+1 ≤ 2^budget) :
    (firstTrueSearch (cappedThreshold A cap) budget 0 (cap+1)).1 = min cap A.card := by
  let P := cappedThreshold A cap
  obtain ⟨_,_,ha,hfalse,htrue⟩ := firstTrueSearch_spec P budget 0 (cap+1)
    (by simp [P,cappedThreshold]) (by simp [P,cappedThreshold]) (by omega) (by simpa using hbudget)
  simp only [P,cappedThreshold,decide_eq_false_iff_not,decide_eq_true_eq,not_or,not_lt] at hfalse htrue
  omega

end
end SmoothEntropyRelease
