import PmrLogGap.SweepSuffixComponents

open scoped BigOperators

namespace PmrLogGap.Boundary

theorem harmonic_mono {a b : ℕ} (h : a≤b) : harmonic a≤harmonic b := by
  unfold harmonic
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun j _ _ => by positivity)

private theorem harmonic_double (a : ℕ) (ha : 0<a) : harmonic (2*a)≤harmonic a+1 := by
  have hTail : (∑ j ∈ Finset.range a, (1:ℚ)/((a:ℚ)+j+1))≤1 := calc
    _ ≤ ∑ _j ∈ Finset.range a, (1:ℚ)/a := Finset.sum_le_sum (fun j _ => by
      apply one_div_le_one_div_of_le
      · exact_mod_cast ha
      · have hj : (0:ℚ)≤j := by positivity
        linarith)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      exact mul_one_div_cancel₀ (by exact_mod_cast ha.ne')
  have he : harmonic (2*a)=harmonic a+∑ j ∈ Finset.range a, (1:ℚ)/((a:ℚ)+j+1) := by
    unfold harmonic
    rw [two_mul,Finset.sum_range_add]
    push_cast
    rfl
  exact he.trans_le (add_le_add_left hTail _)

theorem harmonic_dyadic (k : ℕ) : harmonic (2^k)≤1+(k:ℚ) := by
  induction k with
  | zero => norm_num [harmonic,Finset.sum_range_succ]
  | succ k ih =>
    rw [pow_succ,mul_comm]
    have h := harmonic_double (2^k) (by positivity)
    push_cast
    linarith

/-- The branch budget decreases by at least one unit of work
index per selected level scale. Taking the integer part does
not lose a unit because the scale is itself an integer. -/
theorem integer_accuracy_budget (z z' H : ℚ) (t : ℕ) (hz : 0≤z') (hH : 0<H)
    (h : z-z'>(t:ℚ)/(4*H)) :
    ⌊4*z'*H⌋₊+t≤⌊4*z*H⌋₊ := by
  have hA : 0≤4*z'*H := by positivity
  have ht := (div_lt_iff₀ (by positivity : 0<4*H)).mp h
  apply Nat.le_floor.mpr
  push_cast
  have hFloor : (⌊4*z'*H⌋₊ : ℚ)≤4*z'*H := Nat.floor_le hA
  linarith

/-- A uniform recurrence budget for tree-shaped search. Both
enumeration and the number of recursive calls at a node are
bounded by its own scale, while each child consumes that scale
from the remaining integer budget. -/
theorem sweep_search_work_bound (n a : ℕ) (hn : 2≤n) (time : ℕ → ℕ)
    (hStep : ∀ b, time b≤n^a ∨ ∃ t, 0<t ∧ t≤b ∧
      time b≤n^(a*t)+n^(a*t)*time (b-t)) :
    ∀ b, time b≤n^((a+1)*(b+1)) := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    have hn₀ : 0<n := by omega
    rcases hStep b with hLeaf|⟨t,ht,hb,hCall⟩
    · exact hLeaf.trans (Nat.pow_le_pow_right hn₀ (by nlinarith))
    · have hChild := ih (b-t) (by omega)
      let k := a*t+(a+1)*(b-t+1)
      have h₁ : n^(a*t)≤n^k := Nat.pow_le_pow_right hn₀ (by dsimp [k]; omega)
      have h₂ : n^(a*t)*time (b-t)≤n^k := by
        exact (Nat.mul_le_mul_left _ hChild).trans_eq (pow_add _ _ _).symm
      have h₃ : k+1≤(a+1)*(b+1) := by
        have he : (b-t)+t=b := Nat.sub_add_cancel hb
        have he' := congrArg (fun x : ℕ => (a+1)*x) he
        rw [Nat.mul_add] at he'
        dsimp [k]
        nlinarith
      calc
        _ ≤ n^(a*t)+n^(a*t)*time (b-t) := hCall
        _ ≤ n^k+n^k := Nat.add_le_add h₁ h₂
        _ = 2*n^k := by ring
        _ ≤ n^(k+1) := by rw [pow_succ,mul_comm]; exact Nat.mul_le_mul_right _ hn
        _ ≤ _ := Nat.pow_le_pow_right hn₀ h₃

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A subset of at most k labels has an injective encoding by
k optional labels. This counts cut states and bounded edge
guesses without introducing an extra exponential factor. -/
theorem bounded_subsets_card (k : ℕ) :
    Nat.card {S : Finset A // S.card≤k}≤(Fintype.card A+1)^k := by
  classical
  let encode (S : {S : Finset A // S.card≤k}) (i : Fin k) : Option A := S.val.toList[i.val]?
  have hCode (S : {S : Finset A // S.card≤k}) (a : A) :
      a∈S.val ↔ ∃ i : Fin k, encode S i=some a := by
    constructor
    · intro ha
      obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr ha)
      have hj' : j<k := hj.trans_le (by simpa using S.property)
      exact ⟨⟨j,hj'⟩,by simp [encode,List.getElem?_eq_getElem hj,he]⟩
    · rintro ⟨i,hi⟩
      apply Finset.mem_toList.mp
      exact List.mem_of_getElem? hi
  have hInj : Function.Injective encode := by
    intro S T h
    apply Subtype.ext
    ext a
    rw [hCode S,hCode T,h]
  have h := Nat.card_le_card_of_injective encode hInj
  simpa [Nat.card_fun,Nat.card_option,Nat.card_fin,Nat.card_eq_fintype_card] using h

theorem crossing_state_card (C : ℕ) :
    Nat.card ({S : Finset A // S.card≤C} × {S : Finset A // S.card≤C})≤
      (Fintype.card A+1)^(2*C) := by
  rw [Nat.card_prod,two_mul,pow_add]
  exact Nat.mul_le_mul (bounded_subsets_card C) (bounded_subsets_card C)

end PmrLogGap.Boundary
