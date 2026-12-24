import PmrLogGap.Transfer

open scoped BigOperators

namespace PmrLogGap.Width

/-- The two cycle coordinates at a vertex give the manuscript's
overlap estimate with the attachment product retained. -/
theorem cycle_vertex_score (a b c d η θ : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hη : 0 ≤ η) (hθ : 0 ≤ θ) (hL : a+b=1-η) (hR : c+d=1-θ) :
    min a c + min b d - (η+θ)/2 + η*θ ≤ 2*(a*c+b*d) := by
  let t := (|a-c|+|b-d|)/2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hta : |a-c| ≤ a+c := by
    rw [abs_le]
    constructor <;> linarith
  have htb : |b-d| ≤ b+d := by rw [abs_le]; constructor <;> linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have htSq : t*t ≤ t := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have hDiff : |(a-b)-(c-d)| ≤ 2*t := by
    dsimp [t]
    rw [show (a-b)-(c-d) = (a-c)-(b-d) by ring]
    exact abs_sub _ _
  have hsq : ((a-b)-(c-d))^2 ≤ (2*t)^2 := by
    calc
      _ = |(a-b)-(c-d)|^2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hDiff 2
  have hProd : -(t*t) ≤ (a-b)*(c-d) := by
    nlinarith [sq_nonneg ((a-b)+(c-d))]
  have hMin : min a c+min b d = (a+b+c+d)/2-t := by
    dsimp [t]
    rcases le_total a c with h | h <;> rcases le_total b d with h' | h'
    · rw [min_eq_left h,min_eq_left h',abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr h')]
      ring
    · rw [min_eq_left h,min_eq_right h',abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr h')]
      ring
    · rw [min_eq_right h,min_eq_left h',abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr h')]
      ring
    · rw [min_eq_right h,min_eq_right h',abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr h')]
      ring
  rw [hMin]
  have hEq : 2*(a*c+b*d) = (1-η)*(1-θ)+(a-b)*(c-d) := by
    rw [← hL,← hR]
    ring
  rw [hEq]
  nlinarith

theorem weighted_product_lower (x y q t : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    q*min x y-q^2/(4*t) ≤ t*x*y := by
  let z := min x y
  have hz : 0 ≤ z := le_min hx hy
  have hzx : z ≤ x := min_le_left _ _
  have hzy : z ≤ y := min_le_right _ _
  have hprod := mul_le_mul hzx hzy hz hx
  have hquad : q*z-q^2/(4*t) ≤ t*z*z := by
    have h := sq_nonneg (2*t*z-q)
    have hp : 0 < 4*t := by positivity
    have h' : (q*z-t*z*z)*(4*t) ≤ q^2 := by nlinarith
    have hv := (le_div_iff₀ hp).mpr h'
    linarith
  exact hquad.trans (by dsimp [z] at hprod; simpa [z,mul_assoc] using mul_le_mul_of_nonneg_left hprod ht.le)

/-- The overlap tally inequalities imply the exact score-cross
constants in the degree-five computation. -/
theorem crossing_score (r s g L f m w d j H : ℚ)
    (h₁ : d ≤ L-f+m-2*w) (h₂ : f+m+2*w ≤ L)
    (hj : 2*f-2*m+d ≤ j) (hw : 0 ≤ w) (hm : 0 ≤ m)
    (hScore : 12800*H = 7996*2*r-6400*L-1600*d-6080*(f+w)+j)
    (hLoss : L ≤ 3*r-s-g) (hSR : r ≤ s) :
    (6239*g-10882*s+10721*(s-r))/6400 ≤ H-s ∧
      (6239*g-10882*s)/6400 ≤ H-s := by
  have hBound : 1600*d+6080*(f+w)-j ≤ 6078*L := by
    calc
      _ ≤ 1599*d+6078*f+6080*w+2*m := by linarith
      _ ≤ 1599*L+4479*f+1601*m+2882*w := by linarith
      _ ≤ 6078*L := by linarith
  constructor <;> linarith

def clip (x : ℚ) : ℚ := min 1 (max 0 x)

theorem clip_range (x : ℚ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

/-- Projection to the unit interval can only reduce squared
distance to any comparator coordinate in that interval. -/
theorem clip_sq (x z : ℚ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    (clip x-z)^2 ≤ (x-z)^2 := by
  unfold clip
  by_cases h₀ : x ≤ 0
  · rw [max_eq_left h₀,min_eq_right (by norm_num)]
    nlinarith [mul_nonneg (neg_nonneg.mpr h₀) hz₀]
  · have hx : 0 ≤ x := le_of_lt (lt_of_not_ge h₀)
    rw [max_eq_right hx]
    by_cases h₁ : x ≤ 1
    · rw [min_eq_right h₁]
    · rw [min_eq_left (le_of_lt (lt_of_not_ge h₁))]
      nlinarith [mul_nonneg (show 0 ≤ x-1 by linarith) (show 0 ≤ 1-z by linarith)]

/-- One online update gives the exact squared-distance inequality. -/
theorem clip_gradient_step (N x z d : ℚ) (hN : 0 < N)
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) (hd : d^2 ≤ 1) :
    let y := clip (x-d/N)
    (x-z)*d ≤ N/2*((x-z)^2-(y-z)^2)+1/(2*N) := by
  dsimp only
  have hClip := clip_sq (x-d/N) z hz₀ hz₁
  have hScaled := mul_le_mul_of_nonneg_left hClip (show 0 ≤ N/2 by positivity)
  have h' := (div_le_div_of_nonneg_right hd (show 0 ≤ 2*N by positivity))
  have hEq : N/2*((x-d/N-z)^2) =
      N/2*(x-z)^2-(x-z)*d+d^2/(2*N) := by field_simp; ring
  rw [hEq] at hScaled
  linarith

theorem clip_gradient_regret (N : ℕ) (hN : 0 < N) (z : ℚ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (x d : ℕ → ℚ) (hStart : 0 ≤ x 0 ∧ x 0 ≤ 1)
    (hUpdate : ∀ i < N^2, x (i+1) = clip (x i-d i/(N:ℚ)))
    (hDir : ∀ i < N^2, (d i)^2 ≤ 1) :
    (∑ i ∈ Finset.range (N^2), (x i-z)*d i) ≤ N := by
  have hn : (0:ℚ) < N := by exact_mod_cast hN
  have hSum (T : ℕ) (hT : T ≤ N^2) :
      (∑ i ∈ Finset.range T, (x i-z)*d i) ≤
        (N:ℚ)/2*((x 0-z)^2-(x T-z)^2)+T/(2*(N:ℚ)) := by
    induction T with
    | zero => simp
    | succ T ih =>
      have ht : T < N^2 := by omega
      have hs := clip_gradient_step N (x T) z (d T) hn hz₀ hz₁ (hDir T ht)
      rw [← hUpdate T ht] at hs
      rw [Finset.sum_range_succ]
      have hi := ih (by omega)
      push_cast
      linarith
  have hStartSq : (x 0-z)^2 ≤ 1 := by
    have hb : |x 0-z| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hStart.1,hStart.2]
    exact le_trans (le_of_eq (sq_abs (x 0-z)).symm) (by simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2)
  have hEnd : 0 ≤ (x (N^2)-z)^2 := sq_nonneg _
  have hRange : (x 0-z)^2-(x (N^2)-z)^2 ≤ 1 := by linarith
  have hFin := hSum (N^2) le_rfl
  have he : ((N^2:ℕ):ℚ)/(2*(N:ℚ)) = (N:ℚ)/2 := by push_cast; field_simp; ring
  rw [he] at hFin
  have hh := mul_le_mul_of_nonneg_left hRange (show (0:ℚ) ≤ N/2 by positivity)
  linarith

end PmrLogGap.Width
