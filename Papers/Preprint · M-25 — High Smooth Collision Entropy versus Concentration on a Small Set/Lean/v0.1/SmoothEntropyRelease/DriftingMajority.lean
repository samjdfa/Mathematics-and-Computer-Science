import SmoothEntropyRelease.MajoritySampler

namespace SmoothEntropyRelease

noncomputable section

def binaryCeiling (n : ℕ) : ℕ :=
  Nat.find (show ∃ k : ℕ, n ≤ 2^k from ⟨n,(Nat.lt_two_pow_self n).le⟩)

theorem binaryCeiling_bounds {n : ℕ} (hn : 0 < n) :
    n ≤ 2^binaryCeiling n ∧ 2^binaryCeiling n < 2*n := by
  have h : n ≤ 2^binaryCeiling n := Nat.find_spec _
  refine ⟨h,?_⟩
  by_cases hz : binaryCeiling n = 0
  · simp [hz]
    omega
  let k := binaryCeiling n - 1
  have hk : binaryCeiling n = k+1 := by dsimp [k]; omega
  have hp : 2^k < n := by
    by_contra! hh
    have hle : binaryCeiling n ≤ k := Nat.find_min' _ hh
    omega
  rw [hk,pow_succ]
  omega

def driftExponent (d k₀ r : ℕ) : ℕ := d * binaryCeiling (2*(r+1)) + k₀

theorem drift_polynomial_padding (d k₀ r : ℕ) :
    2^driftExponent d k₀ r ≤ 2^k₀ * (4*(r+1))^d := by
  have h := (binaryCeiling_bounds (n := 2*(r+1)) (by omega)).2
  rw [driftExponent,pow_add,Nat.mul_comm d,pow_mul,mul_comm]
  gcongr
  omega

private theorem binomial_two_lower {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    1 + k*x + x^2 * (k : ℝ) * ((k : ℝ)-1) / 2 ≤ (1+x)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [pow_succ]
      have hh := mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+x)
      have he : 0 ≤ x^3 * (k : ℝ) * ((k : ℝ)-1) := by
        cases k with
        | zero => simp
        | succ k => push_cast; convert mul_nonneg (mul_nonneg (pow_nonneg hx 3)
            (show 0 ≤ (k : ℝ)+1 by positivity)) (Nat.cast_nonneg k) using 1 <;> ring
      push_cast
      nlinarith only [hh,he]

/-- An elementary quadratic lower bound for geometric growth supplies
one fixed offset adequate for every input size. -/
theorem drift_exponential_offset {a : ℝ} (ha : 0 < a) (N₀ : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, 2*(k : ℝ) ≤ ((2 : ℝ)^k)^a ∧
      16 ≤ ((2 : ℝ)^k)^a ∧ 8 ≤ (2 : ℝ)^k ∧ N₀ ≤ 2^k := by
  let x := Real.rpow 2 a - 1
  have hx : 0 < x := by
    change 0 < Real.rpow 2 a-1
    have h := Real.one_lt_rpow (by norm_num : (1 : ℝ)<2) ha
    linarith
  obtain ⟨K,hK⟩ := exists_nat_ge (max (8 / x^2 + 1) 8)
  let k₀ := max K (max N₀ 8)
  refine ⟨k₀,fun k hk => ?_⟩
  have hk₁ : K ≤ k := (le_max_left _ _).trans hk
  have hk₂ : 8 ≤ k := (le_max_right N₀ 8).trans ((le_max_right _ _).trans hk)
  have hk₃ : N₀ ≤ k := (le_max_left N₀ 8).trans ((le_max_right _ _).trans hk)
  have hreal : 8 / x^2 + 1 ≤ (k : ℝ) :=
    (le_max_left _ _).trans (hK.trans (by exact_mod_cast hk₁))
  have hh : 8 ≤ x^2 * ((k : ℝ)-1) := by
    have h := (div_le_iff₀ (sq_pos_of_pos hx)).mp (show 8 / x^2 ≤ (k : ℝ)-1 by linarith)
    simpa [mul_comm] using h
  have hb := binomial_two_lower hx.le k
  have hp : (1+x) ^ k = ((2 : ℝ)^k)^a := by
    rw [show 1+x = (2 : ℝ)^a by dsimp [x]; ring, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [hp] at hb
  have hg := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg k)
  have hl : (2 : ℝ) * k ≤ ((2 : ℝ)^k)^a := by
    nlinarith only [hb,hg,mul_nonneg (Nat.cast_nonneg k) hx.le]
  refine ⟨hl,?_,?_,hk₃.trans (Nat.lt_two_pow_self k).le⟩
  · linarith only [hl,show (8 : ℝ) ≤ k by exact_mod_cast hk₂]
  · exact_mod_cast (hk₂.trans (Nat.lt_two_pow_self k).le)

theorem drift_entropy_budget {β α : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    {r k : ℕ} (hk : 0 < k)
    (hr : (r : ℝ) ≤ ((2 : ℝ)^k)^((1-β)/2))
    (hclock : 2*(k : ℝ) ≤ ((2 : ℝ)^k)^((1-β)/2))
    (hlarge : 16 ≤ ((2 : ℝ)^k)^((1-β)/2)) (hN : (8 : ℝ) ≤ (2 : ℝ)^k)
    (hα : ((2 : ℝ)^k)^(-β) ≤ α-1) :
    α / (α-1) * (r + 2*k : ℕ) ≤ ((2^k / 2 : ℕ) : ℝ) - 2 := by
  let N := (2 : ℝ)^k
  let a := (1-β)/2
  have hN0 : 0 < N := by dsimp [N]; positivity
  have hN1 : 1 ≤ N := by dsimp [N]; linarith
  have ha : 0 < α-1 := (Real.rpow_pos_of_pos hN0 _).trans_le hα
  have hf : α/(α-1) ≤ 1 + N^β := by
    have hi := inv_le_inv₀ (Real.rpow_pos_of_pos hN0 (-β)) hα
    rw [Real.rpow_neg hN0.le,inv_inv] at hi
    rw [show α / (α-1) = 1 + (α-1)⁻¹ by field_simp [ha.ne']; ring]
    linarith
  have hβN : 1 ≤ N^β := Real.one_le_rpow hN1 hβ.le
  have hbound : α/(α-1) * (r + 2*k : ℕ) ≤ 4 * (N^β * N^a) := by
    push_cast
    have hn : (0 : ℝ) ≤ (r : ℝ) + 2*k := by positivity
    have h₁ : α/(α-1) ≤ 2*N^β := by linarith
    have h₂ : (r : ℝ) + 2*k ≤ 2*N^a := by
      change (r : ℝ) ≤ N^a at hr
      change 2*(k : ℝ) ≤ N^a at hclock
      linarith
    calc
      _ ≤ (2*N^β) * (2*N^a) := mul_le_mul h₁ h₂ hn (by positivity)
      _ = _ := by ring
  have hproduct : N^β * N^a * N^a = N := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, show β+a+a = 1 by dsimp [a]; ring,Real.rpow_one]
  have hsmall : 4 * (N^β * N^a) ≤ N/4 := by
    have h := mul_le_mul_of_nonneg_right hlarge
      (show 0 ≤ N^β * N^a by positivity)
    nlinarith only [h,hproduct]
  have hm : ((2^k / 2 : ℕ) : ℝ) = N/2 := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ,Nat.mul_div_cancel_right _ (by decide : 0 < 2)]
    simp [N,pow_succ]
    ring
  rw [hm]
  linarith only [hbound,hsmall,hN]

theorem drift_source_exponent {β : ℝ} (hβ' : β < 1) {d : ℕ}
    (hd : 1 ≤ (d : ℝ)*((1-β)/2)) (k₀ r : ℕ) :
    (r : ℝ) ≤ ((2 : ℝ)^driftExponent d k₀ r)^((1-β)/2) := by
  let l := binaryCeiling (2*(r+1))
  let a := (1-β)/2
  have hr : (r : ℝ) ≤ (2 : ℝ)^l := by
    have h := (binaryCeiling_bounds (n := 2*(r+1)) (by omega)).1
    exact_mod_cast (show r ≤ 2 ^ l from (by omega : r ≤ 2*(r+1)).trans h)
  have hm : (l : ℝ) ≤ (driftExponent d k₀ r : ℝ)*a := by
    change 1 ≤ (d : ℝ)*a at hd
    have hh := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg l)
    unfold driftExponent
    push_cast
    change (l : ℝ) ≤ ((d : ℝ)*l+k₀)*a
    nlinarith only [hh,mul_nonneg (Nat.cast_nonneg k₀) (show 0 ≤ a by dsimp [a]; linarith)]
  apply hr.trans
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm

/-- The same padded majority sampler works for the whole eventual
order schedule, with exactly N seed bits and both specified radii. -/
theorem drifting_majority_sampler (α : ℕ → ℝ) {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (N₀ : ℕ) (hschedule : ∀ N ≥ N₀, (N : ℝ)^(-β) ≤ α N-1) :
    ∃ d k₀ : ℕ, ∀ r, 0 < r → ∀ reject : Fin (2^r) → Bool,
      let k := driftExponent d k₀ r
      let N := 2^k
      let m := N/2
      let pad := N-(r+(2*k-1)+m)
      let C := paddedMajorityOutput (k := k) (m := m) (pad := pad) reject
      let P := pushLaw C (fun _ => uniformHeight (MajoritySeeds r k m pad))
      let U := fun _ : Fin (2^m) => uniformHeight (Fin (2^m))
      let ε := ((N : ℝ)^2)⁻¹
      let radius := ε * (1 + ((2 : ℝ)^⌈Real.sqrt N⌉₊)⁻¹)
      let p := rejectionFraction r (majorityRejectionCount reject)
      N ≤ 2^k₀ * (4*(r+1))^d ∧ Fintype.card (MajoritySeeds r k m pad) = 2^N ∧
      probability P ∧ (∀ x, 0 < P x) ∧
      (p ≤ 1/2 → totalVariationMass P U ≤ ε ∧ renyiEntropy (α N) U = m) ∧
      (1/2 < p → ∀ Q : Fin (2^m) → ℝ, probability Q →
        (totalVariationMass P Q ≤ ε ∨ totalVariationMass P Q ≤ radius) →
          renyiEntropy (α N) Q ≤ (m : ℝ)-2) := by
  obtain ⟨d,hd⟩ := exists_nat_ge (2 / (1-β))
  have hd' : 1 ≤ (d : ℝ)*((1-β)/2) := by
    have h := (div_le_iff₀ (sub_pos.mpr hβ')).mp hd
    linarith only [h]
  obtain ⟨k₀,hk₀⟩ := drift_exponential_offset (show 0 < (1-β)/2 by linarith) N₀
  refine ⟨d,k₀,?_⟩
  intro r hr reject k N m pad C P U ε radius p
  have hkBound : k₀ ≤ k := by unfold k driftExponent; omega
  obtain ⟨hclock,hlarge,hN,hvalid⟩ := hk₀ k hkBound
  have hk : 0 < k := by by_contra! h; have hk0 : k = 0 := by omega; norm_num [hk0] at hN
  have hNatN : 8 ≤ N := by exact_mod_cast hN
  have hα0 := hschedule N hvalid
  have hα : 1 < α N := by
    have hpos : (0 : ℝ) < (N : ℝ)^(-β) := Real.rpow_pos_of_pos (by positivity) _
    linarith only [hpos,hα0]
  have hc := drift_source_exponent hβ' hd' k₀ r
  have hα' : ((2 : ℝ)^k)^(-β) ≤ α N-1 := by simpa [N,Nat.cast_pow] using hα0
  have hentropy : α N/(α N-1) * (r+2*k : ℕ) ≤ (m : ℝ)-2 :=
    drift_entropy_budget hβ hβ' hk hc hclock hlarge hN hα'
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hfit : r+(2*k-1)+m ≤ N := by
    have hcoef : 1 ≤ α N / (α N - 1) := (le_div_iff₀ (by linarith : 0 < α N-1)).mpr (by linarith)
    have hm' := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ ((r+2*k : ℕ) : ℝ) by positivity)
    have hx : ((r+2*k : ℕ) : ℝ) ≤ (m : ℝ)-2 := by linarith only [hm',hentropy]
    have hnat : r+2*k ≤ m-2 := by rw [← Nat.cast_sub hm] at hx; exact_mod_cast hx
    dsimp [m] at *
    omega
  have hNpow : (N : ℝ)^2 = (2 : ℝ) ^ (2*k) := by
    simp only [N,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,Nat.mul_comm]
  have hsource : (r : ℝ) ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    have hmono : ((2 : ℝ)^k)^((1-β)/2) ≤ ((2 : ℝ)^k)^(1/2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    simpa [N,Nat.cast_pow] using hc.trans hmono
  have hceil : r ≤ ⌈Real.sqrt N⌉₊ := (Nat.le_ceil_iff (by positivity)).2 hsource
  have hrad : radius ≤ ((2 : ℝ)^(2*k))⁻¹ * (1 + ((2 : ℝ)^r)⁻¹) := by
    dsimp [radius,ε]
    rw [hNpow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    gcongr
    exact inv_le_inv₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hceil)
  have hεr : ε ≤ radius := by
    dsimp [radius]
    exact le_mul_of_one_le_right (by positivity) (by positivity)
  have hwidth : Fintype.card (MajoritySeeds r k m pad) = 2^N := by
    rw [majority_seeds_card]
    congr 1
    dsimp [pad]
    omega
  have hP : P = flagMixture (0 : Fin (2^m)) (2*ε*p) := by
    change pushLaw C _ = _
    rw [show C = paddedMajorityOutput reject from rfl,padded_majority_output_law hk]
    simp [ε,p,hNpow]
  have hg := majority_flag_gap_real_budget hr hα hentropy (majorityRejectionCount reject)
    (majorityRejectionCount_bound reject) hm hk hrad
  rw [hP]
  have hmain := show probability (flagMixture (0 : Fin (2^m)) (2*ε*p)) ∧
      (∀ x, 0 < flagMixture (0 : Fin (2^m)) (2*ε*p) x) ∧
      (p ≤ 1/2 → totalVariationMass (flagMixture (0 : Fin (2^m)) (2*ε*p)) U ≤ ε ∧
        renyiEntropy (α N) U = m) ∧
      (1/2 < p → ∀ Q : Fin (2^m) → ℝ, probability Q →
        totalVariationMass (flagMixture (0 : Fin (2^m)) (2*ε*p)) Q ≤ radius →
          renyiEntropy (α N) Q ≤ (m : ℝ)-2) from by
    simpa [ε,p,U,hNpow] using hg
  exact ⟨drift_polynomial_padding d k₀ r,hwidth,hmain.1,hmain.2.1,hmain.2.2.1,
    fun h Q hQ hdist => hmain.2.2.2 h Q hQ (hdist.elim (fun h => h.trans hεr) id)⟩

end
end SmoothEntropyRelease
