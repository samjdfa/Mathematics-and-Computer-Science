import Saf.ScalarEquivalence

namespace Saf.Scalar

/-- Round up to the smallest power of two, controlling both the
result and its minimality. -/
theorem least_power_two (x : ℕ) (hx : 0<x) :
    ∃ d : ℕ, x≤2^d ∧ 2^d≤2*x ∧ ∀ k<d, 2^k<x := by
  have hExists : ∃ d : ℕ, x≤2^d := by
    refine ⟨x,?_⟩
    induction x with
    | zero => simp
    | succ x ih =>
      have hp : 0<(2:ℕ)^x := by positivity
      rw [pow_succ]
      omega
  let d := Nat.find hExists
  have hd : x≤2^d := Nat.find_spec hExists
  have hMin : ∀ k<d, 2^k<x := by
    intro k hk
    by_contra h
    exact (Nat.not_le_of_gt hk) (Nat.find_min' hExists (show x≤2^k by omega))
  refine ⟨d,hd,?_,hMin⟩
  cases h : d with
  | zero => rw [h,pow_zero]; omega
  | succ d' =>
    have hLt := hMin d' (by omega)
    rw [h,pow_succ]
    omega

private theorem width_exponent_square (d : ℕ) (hd : 4≤d) : d^2≤2^d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : 4≤d
    · have hStep : (d+1)^2≤2*d^2 := by
        nlinarith [mul_nonneg (show 0≤d-4 by omega) (show 0≤d from Nat.zero_le _)]
      simpa [pow_succ,mul_comm] using hStep.trans (Nat.mul_le_mul_left 2 (ih h))
    · have he : d=3 := by omega
      subst d
      decide

/-- An exponent-width estimate for the exact arithmetic of the
decoder. The powers of two are the actual digit base of the
integer, and all inequalities are strict where a carry could
occur. -/
theorem scalar_width_carry (N M T d t : ℕ)
    (hd : 4≤d) (hT : T≤2^t)
    (hN : 16*N^2≤2^d) (hLog : 4*N*t≤2^d) (hM : 12*M≤2^d) :
    (2^d*T)^N*2^(3*M) < 2^(2^d) := by
  let B := (2:ℕ)^d
  have hB : 0<B := by positivity
  have hD : d^2≤B := width_exponent_square d hd
  have hDN : 4*N*d≤B := by
    have hMul := Nat.mul_le_mul hN hD
    have hSquare : (4*N*d)^2≤B^2 := calc
      _ = 16*N^2*d^2 := by ring
      _ ≤ B*B := hMul
      _ = B^2 := by ring
    by_contra hn
    have ht : B<4*N*d := by omega
    have hBad : B^2<(4*N*d)^2 := Nat.pow_lt_pow_left ht (by decide)
    omega
  have hExponent : (d+t)*N+3*M < B := by
    have hE : 4*((d+t)*N+3*M) = 4*N*d+4*N*t+12*M := by ring
    change 4*N*t≤B at hLog
    change 12*M≤B at hM
    omega
  calc
    _ ≤ (2^d*2^t)^N*2^(3*M) := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hT) _)
    _ = 2^((d+t)*N+3*M) := by rw [← pow_add,← pow_mul,← pow_add]
    _ < 2^(2^d) := Nat.pow_lt_pow_right (by decide) hExponent

theorem choose_scalar_width (N M T t : ℕ) (hT : T≤2^t) :
    ∃ d : ℕ,
      4≤d ∧ 3*M<2^d ∧
      (2^d*T)^N*2^(3*M) < 2^(2^d) ∧
      2^d≤2*max 16 (max (16*N^2) (max (4*N*t) (12*M))) := by
  let x := max 16 (max (16*N^2) (max (4*N*t) (12*M)))
  obtain ⟨d,hLow,hHigh,_⟩ := least_power_two x (by dsimp [x]; omega)
  have hx₀ : 16≤x := le_max_left _ _
  have hd : 4≤d := by
    by_contra hn
    have hB : 2^d≤(2:ℕ)^3 := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
    omega
  have hN : 16*N^2≤2^d := (le_max_left _ _).trans ((le_max_right _ _).trans hLow)
  have hLog : 4*N*t≤2^d := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hLow))
  have hM : 12*M≤2^d := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hLow))
  refine ⟨d,hd,?_,scalar_width_carry N M T d t hd hT hN hLog hM,hHigh⟩
  have hPos : 0<(2:ℕ)^d := by positivity
  omega

/-- Parameters common to every input. S and the two radices are
the least powers of two satisfying the exact manuscript bounds. -/
theorem choose_trial_radices (M r : ℕ) (hM : 0<M) (hr : 0<r) :
    ∃ s a b : ℕ,
      2*M≤2^s ∧ 2^s≤4*M ∧ (∀ j<s, 2^j<2*M) ∧
      M<2^a ∧ 2^a≤2*(M+1) ∧ (∀ j<a, 2^j≤M) ∧
      M*(2*r*2^s-1)<2^b ∧
      2^b≤2*(M*(2*r*2^s-1)+1) ∧ (∀ j<b, 2^j≤M*(2*r*2^s-1)) := by
  obtain ⟨s,hs,hS,hSM⟩ := least_power_two (2*M) (by omega)
  obtain ⟨a,ha,hA,hAM⟩ := least_power_two (M+1) (by omega)
  let W := M*(2*r*2^s-1)
  obtain ⟨b,hb,hB,hBM⟩ := least_power_two (W+1) (by omega)
  exact ⟨s,a,b,hs,by omega,hSM,by omega,hA,fun j hj => by have := hAM j hj; omega,
    by omega,hB,fun j hj => by have := hBM j hj; omega⟩

/-- Choosing r+1 as a power of two achieves the exact slack used
by the union bound and keeps the extra-block base count a unit
modulo any odd prime. -/
theorem choose_trial_count (H λ h : ℕ) (hH : H≤2^h) :
    ∃ d r : ℕ, r+1=2^d ∧ (2*h+λ≤r) ∧
      2^λ*H^2≤2^r ∧ 2^d≤2*(2*h+λ+1) ∧
      ∀ k<d, 2^k≤2*h+λ := by
  obtain ⟨d,hd,hUpper,hMin⟩ := least_power_two (2*h+λ+1) (by omega)
  let r := 2^d-1
  have hLE : 2*h+λ≤r := by dsimp [r]; omega
  refine ⟨d,r,by dsimp [r]; omega,hLE,?_,hUpper,fun k hk => by have := hMin k hk; omega⟩
  calc
    _ ≤ 2^λ*(2^h)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH _)
    _ = 2^(2*h+λ) := by rw [← pow_mul,← pow_add]; congr 1; omega
    _ ≤ 2^r := Nat.pow_le_pow_right (by decide) hLE

theorem common_target_carry {N M B T X v e : ℕ} (hV : v≤N) (hE : e≤M) (hX : X≤B*T)
    (hT : 1≤B*T) (hWidth : (B*T)^N*2^(3*M)<2^B) :
    X^v*2^(3*e)<2^B := by
  apply lt_of_le_of_lt _ hWidth
  have hX' := (Nat.pow_le_pow_left hX v).trans (Nat.pow_le_pow_right hT hV)
  have hE' := Nat.pow_le_pow_right (by decide : 0<2) (show 3*e≤3*M by omega)
  exact Nat.mul_le_mul hX' hE'

end Saf.Scalar
