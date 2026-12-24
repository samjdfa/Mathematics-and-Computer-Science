import MMS.ProperCovering

namespace MMS.Paper

def coveringScale (x : ℝ) := Real.sqrt (Real.log x/Real.log (Real.log x))

/-- The two floor operations give strict slack in the total budget,
while losing fewer than one divider at the scale of δr. -/
theorem covering_parameters (δ θ F : ℝ) (hδ : 0 < δ) (hθ : 0 < θ) (hF : 0 < F) :
    let r := ⌊θ*F/δ⌋₊
    let h := ⌊δ*r⌋₊+1
    θ*F-δ < δ*r ∧ δ*r ≤ θ*F ∧ δ*r < h ∧ (h:ℝ) ≤ θ*F+1 := by
  dsimp only
  let r := ⌊θ*F/δ⌋₊
  let h := ⌊δ*r⌋₊+1
  have hx : 0 ≤ θ*F/δ := by positivity
  have hlow : θ*F/δ < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have hu : (r:ℝ) ≤ θ*F/δ := Nat.floor_le hx
  have hlow' : θ*F < ((r:ℝ)+1)*δ := (div_lt_iff₀ hδ).mp hlow
  have hu' : (r:ℝ)*δ ≤ θ*F := (le_div_iff₀ hδ).mp hu
  have hh : δ*r < (h:ℝ) := by
    simpa only [h,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (δ*r))
  have hh' : (h:ℝ) ≤ δ*r+1 := by
    simp only [h,Nat.cast_add,Nat.cast_one]
    exact add_le_add_right (Nat.floor_le (by positivity)) 1
  exact ⟨by linarith,by linarith,hh,hh'.trans (by linarith)⟩

/-- An explicit finite bound for the final ratio in Proposition 6.
Here the gap inequality is the numerical condition supplied by the
bin-covering construction. -/
theorem covering_ratio (δ θ F ρ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1)
    (hθ : 0 < θ) (hF : 0 < F) (hρ : 0 < ρ)
    (hratio : F ≤ ρ*(θ*F-δ))
    (room : 2*δ+δ*(θ*F+1) ≤ θ*F-δ)
    (m K : ℕ) (hm : 0 < m)
    (hgap : θ*F+1 < ((⌊θ*F/δ⌋₊-K : ℕ) : ℝ))
    (v : Utility) (hv : ∀ g < m, 0 ≤ v g) (hCover : ProperCoverBound m v K)
    (hAPS : AnyPriceAtLeast m v (1/(⌊θ*F/δ⌋₊:ℝ)) 1) :
    cStar δ * F / δ ≤ ρ := by
  let r := ⌊θ*F/δ⌋₊
  let h := ⌊δ*r⌋₊+1
  let n := r-h
  obtain ⟨hr₁,hr₂,hh₁,hh₂⟩ := covering_parameters δ θ F hδ hθ hF
  have hR : 0 < (r:ℝ) := by
    by_contra H
    have hzero : (r:ℝ)=0 := le_antisymm (le_of_not_gt H) (by positivity)
    rw [hzero,mul_zero] at hr₁
    linarith
  have hR' : 0 < r := by exact_mod_cast hR
  have hN : 2 ≤ n := by
    have hu : δ*(h:ℝ) ≤ δ*(θ*F+1) := mul_le_mul_of_nonneg_left hh₂ hδ.le
    have hi : δ*((h:ℝ)+2) ≤ δ*r := by linarith
    have hle : (h:ℝ)+2 ≤ r := le_of_mul_le_mul_left hi hδ
    have := (show h+2≤r by exact_mod_cast hle)
    dsimp [n]
    omega
  have hncap : K < n := by
    have hsmall : (h:ℝ) < (r-K:ℕ) := hh₂.trans_lt hgap
    have hnat : h < r-K := by exact_mod_cast hsmall
    dsimp [n]
    omega
  have hsum : (n:ℝ)+(h:ℝ) = r := by
    exact_mod_cast (show n+h=r by dsimp [n] at hN ⊢; omega)
  have hbudget : (n:ℝ)/r < 1-δ := by
    apply (div_lt_iff₀ hR).mpr
    nlinarith
  have hc := proper_covering_bounds_cap δ m r n K hm hR' hncap hbudget v hv hCover hAPS
  calc
    _ ≤ (1/(r:ℝ))*F/δ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc hF.le) hδ.le
    _ = F/(δ*r) := by field_simp
    _ ≤ ρ := (div_le_iff₀ (mul_pos hδ hR)).mpr
      (hratio.trans (mul_le_mul_of_nonneg_left hr₁.le hρ.le))

/-- The slow variation of the scale follows from the two explicit
relative logarithm bounds. -/
theorem coveringScale_compare (x y a b : ℝ)
    (hx : Real.exp 1 < x) (hy : Real.exp 1 < y)
    (ha : 0 ≤ a) (hb : 0 < b)
    (hle : a*Real.log x ≤ Real.log y)
    (hlog : Real.log (Real.log y) ≤ b*Real.log (Real.log x)) :
    Real.sqrt (a/b) * coveringScale x ≤ coveringScale y := by
  have hx' : 1 < Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos _) hx
  have hy' : 1 < Real.log y := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos _) hy
  have hx'' : 0 < Real.log (Real.log x) := Real.log_pos hx'
  have hy'' : 0 < Real.log (Real.log y) := Real.log_pos hy'
  unfold coveringScale
  rw [← Real.sqrt_mul (div_nonneg ha hb.le)]
  apply Real.sqrt_le_sqrt
  rw [div_mul_div_comm]
  exact (div_le_div_of_nonneg_right hle (mul_nonneg hb.le hx''.le)).trans
    (div_le_div_of_nonneg_left hy'.le hy'' hlog)

end MMS.Paper
