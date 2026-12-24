import MMS.CoveringParameters

namespace MMS.Paper

/-- On the range used by the construction the covering scale is
monotone. An elementary logarithm inequality gives the needed
comparison between the parameter 1/δ and the bin instance size. -/
theorem coveringScale_mono {x y : ℝ} (hx : Real.exp (Real.exp 1) ≤ x) (hxy : x ≤ y) :
    coveringScale x ≤ coveringScale y := by
  have hX : 0 < x := (Real.exp_pos _).trans_le hx
  have hY : 0 < y := hX.trans_le hxy
  let a := Real.log x
  let b := Real.log y
  have ha : Real.exp 1 ≤ a := by
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hb : a ≤ b := Real.log_le_log hX hxy
  have hap : 0 < a := (Real.exp_pos _).trans_le ha
  have hbp : 0 < b := hap.trans_le hb
  have hla : 1 ≤ Real.log a := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) ha
  have hlb : 0 < Real.log b := by
    have hh := Real.log_le_log hap hb
    linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hbp hap)
  rw [Real.log_div hbp.ne' hap.ne'] at hlog
  have hd : 0 ≤ b/a-1 := by rw [le_sub_iff_add_le,zero_add]; exact (le_div_iff₀ hap).mpr (by simpa using hb)
  have hm := mul_le_mul_of_nonneg_left hla hd
  have he : Real.log b ≤ (b/a)*Real.log a := by nlinarith
  have hh : Real.log b*a ≤ b*Real.log a := by
    calc
      _ ≤ ((b/a)*Real.log a)*a := mul_le_mul_of_nonneg_right he hap.le
      _ = _ := by field_simp
  unfold coveringScale
  exact Real.sqrt_le_sqrt (by
    change a/Real.log a ≤ b/Real.log b
    exact (div_le_div_iff₀ (by linarith) hlb).mpr (by simpa [mul_comm] using hh))

/-- The scale eventually exceeds every prescribed positive constant.
The proof uses log a ≤ 2 sqrt a, so no slow-variation theorem is
needed for the one-sided bound. -/
theorem coveringScale_eventually_large (M : ℝ) (hM : 0 < M) :
    ∃ X : ℝ, Real.exp (Real.exp 1) ≤ X ∧ ∀ x ≥ X, M ≤ coveringScale x := by
  let A := max (Real.exp 1) ((2*M^2+1)^2)
  refine ⟨Real.exp A,Real.exp_le_exp.mpr (le_max_left _ _),fun x hx => ?_⟩
  have hax : A ≤ Real.log x := by
    rw [← Real.log_exp A]
    exact Real.log_le_log (Real.exp_pos _) hx
  let a := Real.log x
  have ha : 0 < a := (Real.exp_pos 1).trans_le ((le_max_left _ _).trans hax)
  have hlog : 0 < Real.log a := by
    have h' := Real.log_le_log (Real.exp_pos 1) ((le_max_left _ _).trans hax)
    rw [Real.log_exp] at h'
    linarith
  have hs : 0 < Real.sqrt a := Real.sqrt_pos_of_pos ha
  have hSq := Real.sq_sqrt ha.le
  have hL := Real.log_le_sub_one_of_pos hs
  have hLogSq : 2*Real.log (Real.sqrt a) = Real.log a := by
    rw [← hSq,Real.log_pow]
    ring
  have hLogged : Real.log a ≤ 2*Real.sqrt a := by linarith
  have hLower : 2*M^2+1 ≤ Real.sqrt a := by
    have hh := Real.sqrt_le_sqrt ((le_max_right (Real.exp 1) ((2*M^2+1)^2)).trans hax)
    rw [Real.sqrt_sq (by positivity : 0 ≤ 2*M^2+1)] at hh
    exact hh
  have hnum : M^2*Real.log a ≤ a := by
    calc
      _ ≤ M^2*(2*Real.sqrt a) := mul_le_mul_of_nonneg_left hLogged (sq_nonneg M)
      _ ≤ Real.sqrt a*Real.sqrt a := by
        nlinarith [mul_le_mul_of_nonneg_right (show 2*M^2 ≤ Real.sqrt a by linarith) hs.le]
      _ = a := by nlinarith [hSq]
  have hv := Real.sqrt_le_sqrt ((le_div_iff₀ hlog).mpr hnum)
  rw [Real.sqrt_sq hM.le] at hv
  exact hv

/-- Numerical input for the proper bin-covering construction, with
optional restrictions on the actual item values retained by the
asymptotic argument. -/
def CoveringFamilyWith (condition : ℕ → Utility → Prop) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1/8 →
    ∃ r₀ : ℕ, ∀ r ≥ r₀, 0 < r →
      ∃ K : ℕ, ∃ v : Utility,
        condition (3*r) v ∧ ProperCoverBound (3*r) v K ∧
        AnyPriceAtLeast (3*r) v (1/(r:ℝ)) 1 ∧
        γ*coveringScale (3*(r:ℝ)) ≤ ((r-K:ℕ):ℝ)

def CoveringFamily : Prop :=
  CoveringFamilyWith (fun m v => ∀ g<m, 0≤v g)

/-- Build the same floor-parameter witness for the unrestricted
and the distinct, near-third cap. -/
theorem eventual_covering_application (condition : ℕ → Utility → Prop)
    (hFam : CoveringFamilyWith condition) (ρ : ℝ) (hρ : 8 < ρ)
    {claim : ℝ → ℝ → Prop}
    (conclude : ∀ (δ θ F : ℝ) (K : ℕ) (v : Utility),
      0<δ → δ<1 → 0<θ → 0<F → 0<ρ →
      F≤ρ*(θ*F-δ) → 2*δ+δ*(θ*F+1)≤θ*F-δ →
      0<3*⌊θ*F/δ⌋₊ → θ*F+1<((⌊θ*F/δ⌋₊-K : ℕ):ℝ) →
      condition (3*⌊θ*F/δ⌋₊) v → ProperCoverBound (3*⌊θ*F/δ⌋₊) v K →
      AnyPriceAtLeast (3*⌊θ*F/δ⌋₊) v (1/(⌊θ*F/δ⌋₊:ℝ)) 1 → claim δ F) :
    ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ < δ₀ → claim δ (coveringScale (1/δ)) := by
  have hρp : 0 < ρ := by linarith
  have hInv : 1/ρ < (1:ℝ)/8 := (div_lt_div_iff₀ hρp (by norm_num)).mpr (by linarith)
  obtain ⟨θ,hθ₁,hθ₂⟩ := exists_between hInv
  obtain ⟨γ,hγ₁,hγ₂⟩ := exists_between hθ₂
  have hθ : 0 < θ := (by positivity : 0 < 1/ρ).trans hθ₁
  obtain ⟨r₀,hFamily⟩ := hFam γ (hθ.trans hγ₁) hγ₂
  have hSlack : 0 < ρ*θ-1 := by
    have h := (div_lt_iff₀ hρp).mp hθ₁
    nlinarith
  let M := 1 + ((r₀:ℝ)+2)/θ + 2/(γ-θ) + ρ/(ρ*θ-1)
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨X,hX,hLarge⟩ := coveringScale_eventually_large M hM
  have hXp : 0 < X := (Real.exp_pos _).trans_le hX
  let δ₀ := min (1/X) (min (1/4) (θ/8))
  refine ⟨δ₀,by dsimp [δ₀]; positivity,fun δ hδ hδ₀ => ?_⟩
  have hδX : δ < 1/X := hδ₀.trans_le (min_le_left _ _)
  have hδ4 : δ < 1/4 := hδ₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδθ : δ < θ/8 := hδ₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hInvX : X ≤ 1/δ := by
    apply (le_div_iff₀ hδ).mpr
    have h := (lt_div_iff₀ hXp).mp hδX
    simpa [mul_comm] using h.le
  let F := coveringScale (1/δ)
  have hF : M ≤ F := hLarge _ hInvX
  have hFp : 0 < F := hM.trans_le hF
  have hM₁ : 1 ≤ F := by
    have h : 1 ≤ M := by dsimp [M]; linarith [show 0 ≤ ((r₀:ℝ)+2)/θ by positivity,show 0 ≤ 2/(γ-θ) by positivity,show 0 ≤ ρ/(ρ*θ-1) by positivity]
    exact h.trans hF
  have hM₂ : ((r₀:ℝ)+2)/θ ≤ F := by
    have h : ((r₀:ℝ)+2)/θ ≤ M := by dsimp [M]; linarith [show 0 ≤ 2/(γ-θ) by positivity,show 0 ≤ ρ/(ρ*θ-1) by positivity]
    exact h.trans hF
  have hM₃ : 2/(γ-θ) ≤ F := by
    have h : 2/(γ-θ) ≤ M := by dsimp [M]; linarith [show 0 ≤ ((r₀:ℝ)+2)/θ by positivity,show 0 ≤ ρ/(ρ*θ-1) by positivity]
    exact h.trans hF
  have hM₄ : ρ/(ρ*θ-1) ≤ F := by
    have h : ρ/(ρ*θ-1) ≤ M := by dsimp [M]; linarith [show 0 ≤ ((r₀:ℝ)+2)/θ by positivity,show 0 ≤ 2/(γ-θ) by positivity]
    exact h.trans hF
  have hFbig : (r₀:ℝ)+2 ≤ θ*F := by
    have h := (div_le_iff₀ hθ).mp hM₂
    simpa [mul_comm] using h
  have hFgap : θ*F+1 < γ*F := by
    have h := (div_le_iff₀ (sub_pos.mpr hγ₁)).mp hM₃
    nlinarith
  have hRatio : F ≤ ρ*(θ*F-δ) := by
    have h := (div_le_iff₀ hSlack).mp hM₄
    nlinarith
  have hRoom : 2*δ+δ*(θ*F+1) ≤ θ*F-δ := by
    have h := mul_le_mul_of_nonneg_left hM₁ hθ.le
    have h' := mul_le_mul_of_nonneg_right hδ4.le (show 0 ≤ θ*F by positivity)
    nlinarith
  let r := ⌊θ*F/δ⌋₊
  have hFloor := (covering_parameters δ θ F hδ hθ hFp).1
  change θ*F-δ < δ*(r:ℝ) at hFloor
  have hr : 0 < r := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h,Nat.cast_zero,mul_zero] at hFloor
    linarith
  have hR₀ : r₀ ≤ r := by
    have hh : δ*(r:ℝ) ≤ (r:ℝ) := by
      simpa using mul_le_mul_of_nonneg_right (show δ ≤ 1 by linarith) (by positivity : 0 ≤ (r:ℝ))
    exact_mod_cast (show (r₀:ℝ) ≤ r by linarith)
  have hScale : F ≤ coveringScale (3*(r:ℝ)) := by
    apply coveringScale_mono (hX.trans hInvX)
    apply (div_le_iff₀ hδ).mpr
    nlinarith
  obtain ⟨K,v,hv,hC,hAPS,hGap⟩ := hFamily r hR₀ hr
  have hGap' : θ*F+1 < ((r-K:ℕ):ℝ) :=
    hFgap.trans_le ((mul_le_mul_of_nonneg_left hScale (by linarith)).trans hGap)
  exact conclude δ θ F K v hδ (by linarith) hθ hFp hρp hRatio hRoom (by omega)
    hGap' hv hC hAPS

/-- The eventual epsilon-bound form of the unrestricted cap inequality. -/
theorem eventual_covering_ratio (hFam : CoveringFamily) (ρ : ℝ) (hρ : 8 < ρ) :
    ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      cStar δ*coveringScale (1/δ)/δ ≤ ρ := by
  apply eventual_covering_application (fun m v => ∀ g<m, 0≤v g) hFam ρ hρ
  intro δ θ F K v hd hd' hθ hF hρ' hRatio hRoom hGoods hGap hv hCover hAPS
  exact covering_ratio δ θ F ρ hd hd' hθ hF hρ' hRatio hRoom
    _ K hGoods hGap v hv hCover hAPS

end MMS.Paper
