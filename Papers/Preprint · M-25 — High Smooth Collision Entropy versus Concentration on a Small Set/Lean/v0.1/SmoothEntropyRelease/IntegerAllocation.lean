import SmoothEntropyRelease.Balancing

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

def countTotal (A : Finset X) (h : X → ℕ) : ℕ := ∑ i ∈ A, h i

def countSquare (h : X → ℕ) : ℕ := ∑ i, h i ^ 2

def balancingStep (h q : X → ℕ) : Prop :=
  ∃ i j, i ≠ j ∧ h j + 2 ≤ h i ∧ q = transferred h i j

abbrev balanceReach := Relation.ReflTransGen (@balancingStep X _ _)

theorem transferred_total_on (A : Finset X) (h : X → ℕ) {i j : X}
    (hne : i ≠ j) (hgap : h j + 2 ≤ h i) :
    countTotal A (transferred h i j) + (if i ∈ A then 1 else 0) =
      countTotal A h + (if j ∈ A then 1 else 0) := by
  have point (x : X) :
      (transferred h i j x : ℤ) = (h x : ℤ) -
        (if x = i then 1 else 0) + (if x = j then 1 else 0) := by
    by_cases hi : x = i
    · subst x
      simp only [transferred, if_pos rfl, if_neg hne, add_zero]
      rw [Nat.cast_sub (by omega : 1 ≤ h i)]
      rfl
    · by_cases hj : x = j <;> simp [transferred, hi, hj]
  have hsum :
      (∑ x ∈ A, (transferred h i j x : ℤ)) = (∑ x ∈ A, (h x : ℤ)) -
        (if i ∈ A then 1 else 0) + (if j ∈ A then 1 else 0) := by
    simp_rw [point, sum_add_distrib, sum_sub_distrib]
    simp
  unfold countTotal
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
    simp [hi, hj] at hsum ⊢ <;> exact_mod_cast (show
      (∑ x ∈ A, (transferred h i j x : ℤ)) + (if i ∈ A then 1 else 0) =
        (∑ x ∈ A, (h x : ℤ)) + (if j ∈ A then 1 else 0) by
          simp [hi, hj] at hsum ⊢ <;> linarith)

theorem transferred_total (h : X → ℕ) {i j : X} (hne : i ≠ j) (hgap : h j + 2 ≤ h i) :
    (∑ x, transferred h i j x) = ∑ x, h x := by
  have he := transferred_total_on univ h hne hgap
  simpa [countTotal] using he

private theorem witness_surplus {A : Finset X} {h target : X → ℕ}
    (hA : countTotal A target < countTotal A h) : ∃ i ∈ A, target i < h i := by
  by_contra! hn
  have hs : countTotal A h ≤ countTotal A target := sum_le_sum hn
  omega

/-- Cross-group transfers align the two group totals. The target first
group must lie entirely above the target second group. -/
theorem align_group_totals (A : Finset X) (target : X → ℕ)
    (ordered : ∀ i ∈ A, ∀ j ∉ A, target j ≤ target i) :
    ∀ h : X → ℕ, (∑ x, h x) = ∑ x, target x →
      countTotal A target ≤ countTotal A h →
      ∃ q, balanceReach h q ∧ countTotal A q = countTotal A target ∧
        (∑ x, q x) = ∑ x, target x := by
  classical
  have go (d : ℕ) : ∀ h : X → ℕ, countSquare h = d →
      (∑ x, h x) = ∑ x, target x → countTotal A target ≤ countTotal A h →
      ∃ q, balanceReach h q ∧ countTotal A q = countTotal A target ∧
        (∑ x, q x) = ∑ x, target x := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro h hd htotal hA
        by_cases he : countTotal A h = countTotal A target
        · exact ⟨h, .refl, he, htotal⟩
        have hlt : countTotal A target < countTotal A h := lt_of_le_of_ne hA (Ne.symm he)
        have hh := sum_compl_add_sum A h
        have ht := sum_compl_add_sum A target
        have hAc : countTotal Aᶜ h < countTotal Aᶜ target := by
          unfold countTotal at hlt ⊢
          omega
        obtain ⟨i, hi, hsurplus⟩ := witness_surplus hlt
        obtain ⟨j, hjc, hshort⟩ := witness_surplus hAc
        have hj : j ∉ A := mem_compl.mp hjc
        have hne : i ≠ j := fun he => hj (he ▸ hi)
        have hgap : h j + 2 ≤ h i := by
          have := ordered i hi j hj
          omega
        let h' := transferred h i j
        have hdec : countSquare h' < d := by
          rw [← hd]
          exact transferred_squares_decrease h hne hgap
        have hmove : countTotal A h' + 1 = countTotal A h := by
          simpa [hi, hj] using transferred_total_on A h hne hgap
        obtain ⟨q, hpath, hsame, hsum⟩ := ih (countSquare h') hdec h' rfl
          ((transferred_total h hne hgap).trans htotal) (by omega)
        have first : balanceReach h h' := .single ⟨i, j, hne, hgap, rfl⟩
        exact ⟨q, first.trans hpath, hsame, hsum⟩
  intro h hs hA
  exact go (countSquare h) h rfl hs hA

def evenOn (A : Finset X) (h : X → ℕ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, h i ≤ h j + 1

/-- Balancing terminates with counts differing by at most one within
each of the two groups, without changing either total. -/
theorem even_two_groups (A : Finset X) (h : X → ℕ) :
    ∃ q, balanceReach h q ∧ countTotal A q = countTotal A h ∧
      countTotal Aᶜ q = countTotal Aᶜ h ∧ evenOn A q ∧ evenOn Aᶜ q := by
  classical
  have go (d : ℕ) : ∀ h : X → ℕ, countSquare h = d →
      ∃ q, balanceReach h q ∧ countTotal A q = countTotal A h ∧
        countTotal Aᶜ q = countTotal Aᶜ h ∧ evenOn A q ∧ evenOn Aᶜ q := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro h hd
        by_cases he : evenOn A h ∧ evenOn Aᶜ h
        · exact ⟨h, .refl, rfl, rfl, he⟩
        have bad : ∃ i j, (i ∈ A ↔ j ∈ A) ∧ h j + 2 ≤ h i := by
          by_cases ha : evenOn A h
          · have hc : ¬ evenOn Aᶜ h := fun hc => he ⟨ha, hc⟩
            unfold evenOn at hc
            push_neg at hc
            obtain ⟨i, hi, j, hj, hgap⟩ := hc
            exact ⟨i, j, by simp [mem_compl.mp hi, mem_compl.mp hj], by omega⟩
          · unfold evenOn at ha
            push_neg at ha
            obtain ⟨i, hi, j, hj, hgap⟩ := ha
            exact ⟨i, j, by simp [hi, hj], by omega⟩
        obtain ⟨i, j, hij, hgap⟩ := bad
        have hne : i ≠ j := by
          rintro rfl
          omega
        let h' := transferred h i j
        have hdec : countSquare h' < d := by
          rw [← hd]
          exact transferred_squares_decrease h hne hgap
        have hi := transferred_total_on A h hne hgap
        have hj := transferred_total_on Aᶜ h hne hgap
        have sameA : countTotal A h' = countTotal A h := by
          by_cases hm : j ∈ A <;> simpa [hm, hij] using hi
        have sameAc : countTotal Aᶜ h' = countTotal Aᶜ h := by
          by_cases hm : j ∈ A <;> simpa [mem_compl, hm, hij] using hj
        obtain ⟨q, hpath, hQa, hQc, hevA, hevC⟩ := ih (countSquare h') hdec h' rfl
        have first : balanceReach h h' := .single ⟨i, j, hne, hgap, rfl⟩
        exact ⟨q, first.trans hpath, hQa.trans sameA, hQc.trans sameAc, hevA, hevC⟩
  exact go (countSquare h) h rfl

end
end SmoothEntropyRelease
