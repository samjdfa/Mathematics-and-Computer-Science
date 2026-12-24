import OrientationPapers.PoleVolumes
import OrientationPapers.SquareVolumes

namespace Papers.Poles

theorem sumThrough_mono {p q : Poly} (h : Below p q) (d : Nat) :
    sumThrough p d ≤ sumThrough q d := by
  induction d with
  | zero => exact h 0
  | succ d ih => exact Nat.add_le_add ih (h (d + 1))

/-- The greatest acyclic profile on K_{2,m} has volume 3·2^{m−2},
as used for the deficit of §10. -/
theorem acyclic_peak_volume (m : Nat) (hm : 3 ≤ m) :
    sumThrough (profile m 0 (m - 1)) m = 3 * 2 ^ (m - 2) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  rw [show r + 2 - 1 = r + 1 by omega, profile, show r + 2 - (r + 1) = 1 by omega,
    sum_lift, show r + 2 - 2 = r by omega]
  simp [Nat.mul_comm]

theorem acyclic_volume_le (m s : Nat) (hm : 3 ≤ m) (hs : s ≤ m) :
    sumThrough (profile m 0 s) m ≤ 3 * 2 ^ (m - 2) := by
  by_cases eq : s = m - 1
  · rw [eq, acyclic_peak_volume _ hm]
  · rw [← acyclic_peak_volume _ hm]
    exact sumThrough_mono (acyclic_peak m s hm hs eq).1 m

/-- Once the chromatic count gives Tutte value 2^m−1, the numerical
deficit formula is exact. -/
theorem acyclic_pole_deficit (m : Nat) (hm : 3 ≤ m) :
    (2 ^ m - 1) - sumThrough (profile m 0 (m - 1)) m = 2 ^ (m - 2) - 1 := by
  rw [acyclic_peak_volume _ hm, show m = m - 2 + 2 by omega]
  have eq : (2 : Nat) ^ (m - 2 + 2) = 4 * 2 ^ (m - 2) := by
    rw [Nat.pow_succ, Nat.pow_succ]
    omega
  have pos : 0 < (2 : Nat) ^ (m - 2) := Nat.pow_pos (by decide)
  have index : m - 2 + 2 - 2 = m - 2 := by omega
  rw [eq, index]
  omega

end Papers.Poles

namespace Papers.Squares

/-- The two coefficient bounds in the family used for Theorem D follow
from domination by the corresponding peak. Both bounds are sharp. -/
theorem two_square_coefficient_bounds (a b : Shape) (r q : Nat)
    (len : 1 ≤ r + q) (dir : q ≤ r) (legal' : legal a b q = true) :
    coeff a b r q 2 ≤ 6 ∧ coeff a b r q (r + q + 4) ≤ 1 := by
  have below := dominated a b r q len dir legal'
  obtain ⟨p₂, q₂, pTop, qTop⟩ := cross (r + q) len
  cases h : large a b
  · have lo := below 2
    have top := below (r + q + 4)
    simp only [h] at lo top
    omega
  · have lo := below 2
    have top := below (r + q + 4)
    simp only [h] at lo top
    omega

end Papers.Squares
