import Saf.ConditionalTrials

open scoped BigOperators
open Polynomial

namespace Saf.Scalar

variable {R I : Type*} [CommRing R]

def StartsAt (m : ℕ) (P : Polynomial R) : Prop := ∀ i < m, P.coeff i = 0

theorem StartsAt.mono {m n : ℕ} {P : Polynomial R} (h : StartsAt m P) (hle : n ≤ m) : StartsAt n P :=
  fun i hi => h i (hi.trans_le hle)

theorem StartsAt.add {m : ℕ} {P Q : Polynomial R} (hp : StartsAt m P)
    (hq : StartsAt m Q) : StartsAt m (P+Q) := by
  intro i hi
  rw [coeff_add,hp i hi,hq i hi,add_zero]

theorem StartsAt.mul_of_bounds {m n : ℕ} {P Q : Polynomial R} (hp : StartsAt m P)
    (hq : StartsAt n Q) : StartsAt (m+n) (P*Q) := by
  intro i hi
  rw [coeff_mul]
  refine Finset.sum_eq_zero (fun a ha => ?_)
  have hsum := Nat.mem_antidiagonal.mp ha
  by_cases h : a.1 < m
  · rw [hp _ h,zero_mul]
  · rw [hq _ (by omega),mul_zero]

theorem StartsAt.finset_sum {J : Type*} (S : Finset J) (f : J → Polynomial R) (m : ℕ)
    (h : ∀ i ∈ S, StartsAt m (f i)) :
    StartsAt m (∑ i ∈ S, f i) := by
  intro k hk
  rw [finset_sum_coeff]
  exact Finset.sum_eq_zero (fun i hi => h i hi _ hk)

private theorem StartsAt.list_sum (L : List (Polynomial R)) (m : ℕ)
    (h : ∀ P ∈ L, StartsAt m P) : StartsAt m L.sum := by
  induction L with
  | nil => intro k hk; simp
  | cons P L ih =>
    exact (h P (by simp)).add (ih (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)))

/-- Below twice the least positive degree, every product coefficient
has at most one nonconstant contributing factor. -/
theorem product_linear_window (L : List (Polynomial R)) (m : ℕ)
    (h : ∀ P ∈ L, StartsAt m P) :
    ∃ Q : Polynomial R, StartsAt (2*m) Q ∧
      (L.map (fun P => 1+P)).prod = 1+L.sum+Q := by
  induction L with
  | nil =>
    exact ⟨0,fun _ _ => coeff_zero _,by simp⟩
  | cons P L ih =>
    have hP := h P (by simp)
    have hL : ∀ P ∈ L, StartsAt m P := fun _ hP => h _ (List.mem_cons_of_mem _ hP)
    obtain ⟨Q,hQ,hProd⟩ := ih hL
    have hCross := hP.mul_of_bounds (StartsAt.list_sum L m hL)
    have hPQ : StartsAt (2*m) (P*Q) := (hP.mul_of_bounds hQ).mono (by omega)
    refine ⟨Q+P*L.sum+P*Q,(hQ.add (by simpa [two_mul] using hCross)).add hPQ,?_⟩
    simp only [List.map_cons,List.prod_cons,List.sum_cons,hProd]
    ring

theorem coefficient_below_two_terms (L : List (Polynomial R)) (m k : ℕ)
    (h : ∀ P ∈ L, StartsAt m P) (hk : k < 2*m) :
    ((L.map (fun P => 1+P)).prod).coeff k = (1:Polynomial R).coeff k+L.sum.coeff k := by
  obtain ⟨Q,hQ,hProd⟩ := product_linear_window L m h
  rw [hProd,coeff_add,coeff_add,hQ k hk,add_zero]

noncomputable def trialSeries (r : ℕ) (term : I → ℕ → Polynomial R) (i : I) : Polynomial R :=
  ∑ j ∈ Finset.range r, term i j

noncomputable def trialProduct (r : ℕ) (term : I → ℕ → Polynomial R) (L : List I) : Polynomial R :=
  (L.map (fun i => 1+trialSeries r term i)).prod

/-- A current window of the least remaining arc degree contains
only its current-trial summands and an explicitly earlier-trial
offset. It can include overlapping terms from larger components in
earlier trials. -/
theorem trial_window_coefficient (r j m S k : ℕ) (hj : j < r) (hm : 0 < m) (hmr : m ≤ r)
    (hS : 0 < S) (hlo : m*(r+j)*S ≤ k) (hhi : k < m*(r+j+1)*S)
    (L : List I) (degree : I → ℕ) (hdegree : ∀ i ∈ L, m ≤ degree i)
    (term : I → ℕ → Polynomial R)
    (hStart : ∀ i ∈ L, ∀ l < r, StartsAt (degree i*(r+l)*S) (term i l)) :
    (trialProduct r term L).coeff k =
      (L.map (fun i => (trialSeries j term i).coeff k)).sum +
        (L.map (fun i => if degree i=m then (term i j).coeff k else 0)).sum := by
  classical
  obtain ⟨hLater,hLarger,hDouble⟩ := excluded_trial_contributions m r j S hj hmr
  have hFirst (i : I) (hi : i ∈ L) : StartsAt (m*r*S) (trialSeries r term i) :=
    StartsAt.finset_sum _ _ _ (fun l hl =>
      (hStart i hi l (Finset.mem_range.mp hl)).mono
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul (hdegree i hi) (by omega))))
  have hPL := coefficient_below_two_terms (L.map (trialSeries r term)) (m*r*S) k
    (by intro P hP; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hP; exact hFirst i hi)
    (hhi.trans_le hDouble)
  have hk : k ≠ 0 := by
    have h : 0 < m*(r+j)*S := by positivity
    omega
  simp only [List.map_map,Function.comp_def] at hPL
  rw [trialProduct,hPL,coeff_one,if_neg hk,zero_add]
  have hTerm (i : I) (hi : i ∈ L) :
      (trialSeries r term i).coeff k = (trialSeries j term i).coeff k +
        (if degree i=m then (term i j).coeff k else 0) := by
    rw [trialSeries,trialSeries,finset_sum_coeff,finset_sum_coeff]
    have hSet : Finset.range r = (Finset.range j ∪ {j}) ∪ (Finset.range r \ Finset.range (j+1)) := by
      ext l
      simp only [Finset.mem_range,Finset.mem_union,Finset.mem_singleton,Finset.mem_sdiff]
      omega
    conv_lhs => rw [hSet]
    rw [Finset.sum_union,Finset.sum_union,Finset.sum_singleton]
    · have hTail : (∑ l ∈ Finset.range r \ Finset.range (j+1), (term i l).coeff k) = 0 := by
        refine Finset.sum_eq_zero (fun l hl => ?_)
        obtain ⟨hl,he⟩ := Finset.mem_sdiff.mp hl
        exact hStart i hi l (Finset.mem_range.mp hl) k
          (hhi.trans_le (hLater l (by simpa using he) (degree i) (hdegree i hi)))
      rw [hTail,add_zero]
      by_cases h : degree i=m
      · simp [h]
      · rw [if_neg h,hStart i hi j hj k (hhi.trans_le (hLarger (degree i) (by have := hdegree i hi; omega)))]
    · exact Finset.disjoint_left.mpr (by simp)
    · apply Finset.disjoint_left.mpr
      intro l hl ht
      have he := (Finset.mem_sdiff.mp ht).2
      simp only [Finset.mem_union,Finset.mem_range,Finset.mem_singleton] at hl
      exact he (Finset.mem_range.mpr (by omega))
  have hAux (S' : List I) (hs : ∀ i ∈ S', i ∈ L) :
      ((S'.map (trialSeries r term)).sum).coeff k =
        (S'.map (fun i => (trialSeries j term i).coeff k)).sum +
        (S'.map (fun i => if degree i=m then (term i j).coeff k else 0)).sum := by
    induction S' with
    | nil => simp
    | cons i rest ih =>
      simp only [List.map_cons,List.sum_cons,coeff_add]
      rw [hTerm i (hs i (by simp)),ih (fun i hi => hs i (List.mem_cons_of_mem _ hi))]
      abel
  exact hAux L (fun _ h => h)

end Saf.Scalar
