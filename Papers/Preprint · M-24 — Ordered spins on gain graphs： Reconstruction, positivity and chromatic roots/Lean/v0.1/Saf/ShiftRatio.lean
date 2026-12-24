import Saf.AntichainLeading

open scoped BigOperators

namespace Saf.RootBounds

/-- Exact adjacent binomial ratio, with all zero boundary cases
avoided by the prescribed coefficient index. -/
theorem choose_adjacent (i j : ℕ) (h : i ≤ j) :
    ((j+1).choose i : ℝ)*((j+1-i:ℕ):ℝ) =
      (j.choose i : ℝ)*((j+1:ℕ):ℝ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := j) (k := i) h
  have h2 := Nat.choose_mul_factorial_mul_factorial (n := j+1) (k := i) (by omega)
  have hfac : (j+1-i).factorial = (j+1-i)*(j-i).factorial := by
    rw [show j+1-i=(j-i)+1 by omega,Nat.factorial_succ]
  rw [hfac,Nat.factorial_succ] at h2
  have h := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos i) (show
      ((j+1).choose i * (j+1-i) * (j-i).factorial) * i.factorial =
        (j.choose i * (j+1) * (j-i).factorial) * i.factorial by
      calc
        _ = (j+1).choose i * i.factorial * ((j+1-i)*(j-i).factorial) := by ring
        _ = (j+1)*j.factorial := h2
        _ = _ := by rw [← h1]; ring)
  exact_mod_cast (Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (j-i)) h)

def shiftedMagnitude (c : ℕ → ℝ) (a : ℝ) (i j : ℕ) : ℝ :=
  (j.choose i : ℝ)*c j*a^(j-i)

/-- The manuscript's coefficient-ratio condition controls each
coefficient of the shifted polynomial, with the binomial factor. -/
theorem shifted_magnitude_decreasing (c : ℕ → ℝ) (d : ℕ) (η : ℝ)
    (hd : 0 < d) (hη : 0 < η) (hc : ∀ j ≤ d, 0 ≤ c j)
    (h : ∀ j < d, η*((j:ℝ)+1)*c (j+1) ≤ ((d:ℝ)-j)*c j)
    (i j : ℕ) (hij : i ≤ j) (hj : j < d) :
    shiftedMagnitude c (η/d) i (j+1) ≤ shiftedMagnitude c (η/d) i j := by
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  have hK : (0:ℝ) < ((j+1-i:ℕ):ℝ) := by exact_mod_cast (show 0 < j+1-i by omega)
  have hBin := choose_adjacent i j hij
  have hCoef := h j hj
  have hR : 0 ≤ η/(d:ℝ) := (div_pos hη hD).le
  have hLeft : ((j+1).choose i : ℝ) * c (j+1) * (η/d) ≤ (j.choose i : ℝ)*c j := by
    apply le_of_mul_le_mul_right _ (mul_pos hD hK)
    have h₁ := mul_le_mul_of_nonneg_left hCoef (show (0:ℝ) ≤ j.choose i by positivity)
    have h₂ : ((d:ℝ)-j) ≤ d * ((j+1-i:ℕ):ℝ) := by
      have h₃ : (1:ℝ) ≤ ((j+1-i:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ j+1-i by omega)
      have h₄ := mul_le_mul_of_nonneg_left h₃ hD.le
      nlinarith
    have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg
      (show (0:ℝ) ≤ j.choose i by positivity) (hc j hj.le))
    calc
      _ = ((j+1).choose i : ℝ)*((j+1-i:ℕ):ℝ) * (η*c (j+1)) := by field_simp; ring
      _ = ((j.choose i : ℝ)*((j:ℝ)+1)) * (η*c (j+1)) := by rw [hBin]; push_cast; rfl
      _ ≤ ((j.choose i : ℝ)*c j)*((d:ℝ)-j) := by nlinarith only [h₁]
      _ ≤ _ := by nlinarith only [h₃]
  unfold shiftedMagnitude
  rw [show j+1-i=j-i+1 by omega,pow_succ]
  simpa only [mul_assoc,mul_left_comm (c (j+1)),mul_comm ((η/(d:ℝ))^(j-i))]
    using mul_le_mul_of_nonneg_right hLeft (pow_nonneg hR (j-i))

end Saf.RootBounds
