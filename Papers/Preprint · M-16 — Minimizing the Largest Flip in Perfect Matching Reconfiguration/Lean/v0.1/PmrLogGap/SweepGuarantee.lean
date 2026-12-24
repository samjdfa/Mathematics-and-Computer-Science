import PmrLogGap.OccurrenceWires
import PmrLogGap.SweepSuffix

open scoped BigOperators

namespace PmrLogGap.Boundary

/-- Redistributing the accuracy parameter across the blocks
retains exactly the initial allowance. When every charged vertex
is handled at a cut, all recursive charges are empty. -/
theorem sweep_error_budget {I : Type*} (blocks : Finset I)
    (m S : ℕ) (z : ℚ) (hm : 0 < m) (hz : 0 < z) (hS : S ≤ m)
    (size : I → ℕ) (hSize : (∑ i ∈ blocks, size i) = m-S) :
    let z' : ℚ := z*((m-S:ℕ):ℚ)/m
    if S=m then ∀ i ∈ blocks, size i = 0
    else 0 < z' ∧ (∑ i ∈ blocks, (size i:ℚ)/z') = (m:ℚ)/z := by
  dsimp only
  by_cases h : S=m
  · rw [if_pos h] at *
    intro i hi
    have hs := Finset.single_le_sum (fun j _ => Nat.zero_le (size j)) hi
    omega
  · rw [if_neg h]
    have hms : 0 < m-S := by omega
    have hm' : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    have hms' : (((m-S:ℕ):ℚ)) ≠ 0 := by exact_mod_cast hms.ne'
    have hSum : (∑ i ∈ blocks, (size i:ℚ)) = ((m-S:ℕ):ℚ) := by exact_mod_cast hSize
    refine ⟨by positivity,?_⟩
    rw [← Finset.sum_div,hSum]
    field_simp

/-- Replacing a generated prefix by the cheapest record in the
same state cannot raise the total completed cost. Costs at all
unprocessed charged vertices agree. -/
theorem replace_record_cost {A : Type*} (charged : Finset A)
    (prefix : Finset A) (old new : A → ℕ)
    (hPrefix : (∑ a ∈ charged.filter (fun a => a ∈ prefix), new a) ≤
      ∑ a ∈ charged.filter (fun a => a ∈ prefix), old a)
    (hSuffix : ∀ a ∈ charged, a ∉ prefix → new a = old a) :
    (∑ a ∈ charged, new a) ≤ ∑ a ∈ charged, old a := by
  classical
  let P := charged.filter (fun a => a ∈ prefix)
  let Q := charged.filter (fun a => a ∉ prefix)
  have hu : P ∪ Q = charged := by ext a; simp [P,Q]; tauto
  have hd : Disjoint P Q := Finset.disjoint_left.mpr (by
    intro a ha hb
    exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2)
  rw [← hu,Finset.sum_union hd,Finset.sum_union hd]
  exact add_le_add hPrefix (le_of_eq (Finset.sum_congr rfl (fun a ha =>
    hSuffix a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)))

/-- The error invariant carries an actual feasible completion at
each prefix. A transition need only preserve its own charged block
up to the allowance; it may change both matchings at earlier cuts. -/
theorem sweep_completion_invariant {A : Type*} (feasible : A → Prop) (cost : A → ℚ)
    (stored : ℕ → A → Prop) (allowance : ℕ → ℚ) (a₀ : A)
    (h₀ : feasible a₀ ∧ stored 0 a₀)
    (hStep : ∀ i a, feasible a → stored i a →
      ∃ b, feasible b ∧ stored (i+1) b ∧ cost b ≤ cost a+allowance i) :
    ∀ j, ∃ b, feasible b ∧ stored j b ∧ cost b ≤ cost a₀ + ∑ i ∈ Finset.range j, allowance i := by
  intro j
  induction j with
  | zero => exact ⟨a₀,h₀.1,h₀.2,by simp⟩
  | succ j ih =>
    obtain ⟨a,ha,hStore,hCost⟩ := ih
    obtain ⟨b,hb,hStore',hNext⟩ := hStep j a ha hStore
    refine ⟨b,hb,hStore',?_⟩
    rw [Finset.sum_range_succ,← add_assoc]
    exact hNext.trans (add_le_add_right hCost _)

/-- The recursion budget decreases by the chosen cut index divided
by the harmonic factor, with the exact manuscript constant four. -/
theorem sweep_accuracy_drop (m S t : ℕ) (z H : ℚ)
    (hm : 0 < m) (ht : 0 < t) (hz : 0 < z) (hH : 0 < H) (hS : S ≤ m)
    (hChoice : (S:ℚ)/t > (m:ℚ)/(4*z*H)) :
    z-z*((m-S:ℕ):ℚ)/m > (t:ℚ)/(4*H) := by
  have hm' : (0:ℚ) < m := by exact_mod_cast hm
  have ht' : (0:ℚ) < t := by exact_mod_cast ht
  have hPos : 0 < (4:ℚ)*z*H := by positivity
  have h : (m:ℚ)*(t:ℚ) < (4*z*H)*(S:ℚ) := by
    have h₁ := (div_lt_iff₀ hPos).mp hChoice
    have h₂ := mul_lt_mul_of_pos_right h₁ ht'
    simpa [div_mul_eq_mul_div,div_mul_cancel₀ _ ht'.ne',mul_assoc,mul_left_comm,mul_comm] using h₂
  rw [Nat.cast_sub hS,show z-z*((m:ℚ)-S)/m = z*S/m by field_simp; ring]
  apply (div_lt_div_iff₀ (by positivity) hm').mpr
  nlinarith

end PmrLogGap.Boundary
