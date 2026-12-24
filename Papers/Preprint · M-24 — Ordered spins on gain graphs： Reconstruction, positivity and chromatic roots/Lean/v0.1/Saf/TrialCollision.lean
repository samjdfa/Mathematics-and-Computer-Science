import Saf.TrialDifference

open scoped BigOperators
open Polynomial

namespace Saf.Scalar

variable {I R : Type*} [CommRing R]

noncomputable def earlierDifference (j : ℕ) (term : I → ℕ → R[X]) (L M : List I) : R[X] :=
  (L.map (trialSeries j term)).sum - (M.map (trialSeries j term)).sum

noncomputable def currentSum (m : ℕ) (degree : I → ℕ) (row : I → R[X])
    (L : List I) : R[X] := by
  classical
  exact (L.map (fun i => if degree i=m then row i else 0)).sum

/-- Translate the coefficients in one window to start at degree zero. -/
noncomputable def retractWindow (lo len : ℕ) (Q : R[X]) : R[X] :=
  ∑ k ∈ Finset.range len, Polynomial.monomial k (Q.coeff (lo+k))

theorem coeff_retractWindow (Q : R[X]) (lo len k : ℕ) :
    (retractWindow lo len Q).coeff k = if k<len then Q.coeff (lo+k) else 0 := by
  classical
  unfold retractWindow
  rw [finset_sum_coeff]
  by_cases h : k<len
  · rw [if_pos h,Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr h)]
    · simp
    · intro j _ hj
      simp [coeff_monomial,hj,Ne.symm hj]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j hj
    have he : j ≠ k := fun he => h (he ▸ Finset.mem_range.mp hj)
    simp [coeff_monomial,he,Ne.symm he]

private theorem coeff_shift_at (Q : R[X]) (s k : ℕ) :
    ((Polynomial.X:R[X])^s*Q).coeff (s+k) = Q.coeff k := by
  classical
  rw [coeff_mul, Finset.sum_eq_single_of_mem (s,k) (Nat.mem_antidiagonal.mpr rfl)]
  · simp
  · intro a ha hne
    have h := Nat.mem_antidiagonal.mp ha
    have he : a.1 ≠ s := by
      intro he
      apply hne
      exact Prod.ext he (by omega)
    simp [coeff_X_pow,he,Ne.symm he]

private theorem coeff_list_polynomial_sum (L : List I) (P : I → R[X]) (k : ℕ) :
    ((L.map P).sum).coeff k = (L.map (fun i => (P i).coeff k)).sum := by
  induction L with
  | nil => simp
  | cons i L ih => simp [List.sum_cons,coeff_add,ih]

private theorem currentSum_coeff_congr (L : List I) (degree : I → ℕ) (m : ℕ)
    (P Q : I → R[X]) (k l : ℕ)
    (h : ∀ i ∈ L, degree i=m → (P i).coeff k=(Q i).coeff l) :
    (currentSum m degree P L).coeff k = (currentSum m degree Q L).coeff l := by
  classical
  unfold currentSum
  rw [coeff_list_polynomial_sum,coeff_list_polynomial_sum]
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons]
    have hTail := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    rw [hTail]
    by_cases hd : degree i=m
    · simpa [hd] using congrArg (fun a => a + (L.map
        (fun i => (if degree i=m then Q i else 0).coeff l)).sum)
        (h i List.mem_cons_self hd)
    · simp [hd]

private theorem trial_window_parts
    (r j m S k : ℕ) (hj : j<r) (hm : 0<m) (hmr : m≤r) (hS : 0<S)
    (hL : m*(r+j)*S≤k) (hU : k<m*(r+j+1)*S)
    (L : List I) (degree : I → ℕ) (hd : ∀ i ∈ L, m≤degree i)
    (term : I → ℕ → R[X])
    (hStart : ∀ i ∈ L, ∀ l<r, StartsAt (degree i*(r+l)*S) (term i l)) :
    (trialProduct r term L).coeff k =
      ((L.map (trialSeries j term)).sum).coeff k +
        (currentSum m degree (fun i => term i j) L).coeff k := by
  classical
  rw [coeff_list_polynomial_sum]
  unfold currentSum
  rw [coeff_list_polynomial_sum]
  simpa only [apply_ite Polynomial.coeff,coeff_zero] using
    trial_window_coefficient r j m S k hj hm hmr hS hL hU L degree hd term hStart

/-- Product equality forces the current unshifted signed row sum
plus the earlier-window offset to vanish as a full polynomial. -/
theorem normalized_product_window_collision
    (r j m S : ℕ) (hj : j<r) (hm : 0<m) (hmr : m≤r) (hS : 0<S)
    (L M : List I) (degree : I → ℕ) (hd : ∀ i, i ∈ L ∨ i ∈ M → m≤degree i)
    (term : I → ℕ → R[X]) (row : I → R[X])
    (hStart : ∀ i, i ∈ L ∨ i ∈ M → ∀ l<r, StartsAt (degree i*(r+l)*S) (term i l))
    (hShift : ∀ i, i ∈ L ∨ i ∈ M → degree i=m →
      term i j = Polynomial.X^(m*(r+j)*S)*row i)
    (hEnd : ∀ i, i ∈ L ∨ i ∈ M → degree i=m →
      ∀ k, m*S≤k → (row i).coeff k=0)
    (hEq : trialProduct r term L = trialProduct r term M) :
    currentSum m degree row L - currentSum m degree row M +
      retractWindow (m*(r+j)*S) (m*S) (earlierDifference j term L M) = 0 := by
  classical
  let lo := m*(r+j)*S
  let len := m*S
  have hHi : lo+len=m*(r+j+1)*S := by dsimp [lo,len]; ring
  have hCurrent (A : List I) (hA : ∀ i ∈ A, i ∈ L ∨ i ∈ M) (k : ℕ) :
      (currentSum m degree (fun i => term i j) A).coeff (lo+k) =
        (currentSum m degree row A).coeff k :=
    currentSum_coeff_congr A degree m _ _ _ _ (fun i hi he => by
      rw [hShift i (hA i hi) he]
      exact coeff_shift_at (row i) lo k)
  have hVan (A : List I) (hA : ∀ i ∈ A, i ∈ L ∨ i ∈ M) (k : ℕ) (hk : len≤k) :
      (currentSum m degree row A).coeff k=0 := by
    have hg := currentSum_coeff_congr A degree m row (fun _ => 0) k k
      (fun i hi he => by simpa using hEnd i (hA i hi) he k hk)
    rw [hg]
    induction A with
    | nil => simp [currentSum]
    | cons i A ih =>
      have ht := ih (fun l hl => hA l (List.mem_cons_of_mem i hl))
      by_cases he : degree i=m <;> simpa [currentSum,he] using ht
  apply Polynomial.ext
  intro k
  rw [coeff_add,coeff_sub,coeff_zero,coeff_retractWindow]
  by_cases hk : k<len
  · rw [if_pos hk]
    have hK : lo+k < m*(r+j+1)*S := hHi ▸ Nat.add_lt_add_left hk lo
    have hL := trial_window_parts r j m S (lo+k) hj hm hmr hS (by omega) hK L degree
      (fun i hi => hd i (Or.inl hi)) term (fun i hi => hStart i (Or.inl hi))
    have hM := trial_window_parts r j m S (lo+k) hj hm hmr hS (by omega) hK M degree
      (fun i hi => hd i (Or.inr hi)) term (fun i hi => hStart i (Or.inr hi))
    rw [hCurrent L (fun _ => Or.inl) k] at hL
    rw [hCurrent M (fun _ => Or.inr) k] at hM
    have hC := congrArg (fun P : R[X] => P.coeff (lo+k)) hEq
    rw [hL,hM] at hC
    rw [earlierDifference,coeff_sub]
    linear_combination hC
  · rw [if_neg hk,hVan L (fun _ => Or.inl) k (by omega),
      hVan M (fun _ => Or.inr) k (by omega),sub_zero,add_zero]

/-- The offset uses only rows from trials strictly earlier than j. -/
theorem earlierDifference_congr (j : ℕ) (term term' : I → ℕ → R[X]) (L M : List I)
    (h : ∀ i l, l<j → term i l = term' i l) :
    earlierDifference j term L M = earlierDifference j term' L M := by
  have hSeries : trialSeries j term = trialSeries j term' := by
    funext i
    exact Finset.sum_congr rfl (fun l hl => h i l (Finset.mem_range.mp hl))
  simp only [earlierDifference,hSeries]

end Saf.Scalar
