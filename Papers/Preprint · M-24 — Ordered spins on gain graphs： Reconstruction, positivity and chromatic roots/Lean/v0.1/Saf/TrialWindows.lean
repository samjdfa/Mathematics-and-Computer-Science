import Saf.ScalarDigits

namespace Saf.Scalar

/-- Each monomial of degree m lands in the intended trial window. -/
theorem current_trial_window (m r j S : ℕ) (hm : 0 < m) (hS : 0 < S)
    (weights : List ℕ) (hlen : weights.length = m)
    (hweights : ∀ w ∈ weights, w < S) :
    m*(r+j)*S ≤ (weights.map (fun w => (r+j)*S+w)).sum ∧
      (weights.map (fun w => (r+j)*S+w)).sum < m*(r+j+1)*S := by
  have hsum : ∀ l : List ℕ, (l.map (fun w => (r+j)*S+w)).sum =
      l.length*(r+j)*S + l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons w l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
      ring
  rw [hsum,hlen]
  have hb : weights.sum < weights.length*S := by
    have aux (l : List ℕ) (h : ∀ w ∈ l, w < S) : l.sum ≤ l.length*(S-1) := by
      induction l with
      | nil => simp
      | cons w l ih =>
        have hw := h w (by simp)
        have hl := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
        rw [List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
        omega
    have hr := aux weights hweights
    have hh := Nat.mul_lt_mul_of_pos_left (show S-1 < S by omega) (show 0 < weights.length by omega)
    exact hr.trans_lt hh
  rw [hlen] at hb
  constructor
  · omega
  · calc
      m*(r+j)*S + weights.sum < m*(r+j)*S + m*S := Nat.add_lt_add_left hb _
      _ = m*(r+j+1)*S := by ring

/-- Contributions to the window from later trials, from larger
components in the current trial, or from two nonconstant factors
all start at or beyond the upper endpoint. Earlier trials need not
be excluded and are handled by conditioning in the paper. -/
theorem excluded_trial_contributions (m r j S : ℕ) (hjr : j < r) (hmr : m ≤ r) :
    (∀ k ≥ j+1, ∀ a ≥ m, m*(r+j+1)*S ≤ a*(r+k)*S) ∧
    (∀ a ≥ m+1, m*(r+j+1)*S ≤ a*(r+j)*S) ∧
    m*(r+j+1)*S ≤ 2*(m*r*S) := by
  refine ⟨?_,?_,?_⟩
  · intro k hk a ha
    exact Nat.mul_le_mul_right S (Nat.mul_le_mul ha (by omega))
  · intro a ha
    apply Nat.mul_le_mul_right
    calc
      m*(r+j+1) = m*(r+j) + m := by ring
      _ ≤ m*(r+j) + (r+j) := Nat.add_le_add_left (by omega) _
      _ = (m+1)*(r+j) := by ring
      _ ≤ a*(r+j) := Nat.mul_le_mul_right _ ha
  · calc
      m*(r+j+1)*S ≤ m*(2*r)*S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 2*(m*r*S) := by ring

end Saf.Scalar
