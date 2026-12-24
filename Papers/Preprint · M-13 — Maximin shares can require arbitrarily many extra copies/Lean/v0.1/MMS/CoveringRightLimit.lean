import MMS.ProperCoverPerturbation

namespace MMS.Paper

/-- The limsup at zero from above, expressed as the infimum of
the real bounds on an entire punctured right neighborhood. -/
noncomputable def rightLimSupZero (f : ℝ → ℝ) : ℝ :=
  sInf {a : ℝ | ∃ t>0, ∀ δ : ℝ, 0<δ → δ<t → f δ≤a}

theorem rightLimSupZero_le {f : ℝ → ℝ} (a : ℝ)
    (hNonneg : ∃ t>0, ∀ δ : ℝ, 0<δ → δ<t → 0≤f δ)
    (hBound : ∀ b>a, ∃ t>0, ∀ δ : ℝ, 0<δ → δ<t → f δ≤b) :
    rightLimSupZero f≤a := by
  let S : Set ℝ := {b | ∃ t>0, ∀ δ : ℝ, 0<δ → δ<t → f δ≤b}
  obtain ⟨u,hu,hU⟩ := hNonneg
  have hLower : BddBelow S := by
    refine ⟨0,?_⟩
    rintro b ⟨v,hv,hV⟩
    let δ := min u v/2
    have hp : 0<δ := by dsimp [δ]; positivity
    have hu' : δ<u := (show δ<min u v by dsimp [δ]; linarith [lt_min hu hv]).trans_le (min_le_left _ _)
    have hv' : δ<v := (show δ<min u v by dsimp [δ]; linarith [lt_min hu hv]).trans_le (min_le_right _ _)
    exact (hU δ hp hu').trans (hV δ hp hv')
  apply le_of_forall_pos_le_add
  intro ε hε
  exact csInf_le hLower (hBound (a+ε) (by linarith))

private theorem small_scale_nonneg (δ : ℝ) (hδ : 0<δ) : 0≤coveringScale (1/δ) :=
  Real.sqrt_nonneg _

theorem cStar_nonnegative (δ : ℝ) : 0≤cStar δ := by
  apply le_csSup (show BddAbove {κ : ℝ | SafeCap δ κ} from ⟨1,fun _ h => h.2.1⟩)
  refine ⟨le_rfl,by norm_num,?_⟩
  intro A _ agents hList hAll m hm v b s hv hb hBudget hAPS
  have hVoid (a : A) : False := (hb a).1.not_ge (hb a).2
  have he : agents=[] := by
    cases agents with
    | nil => rfl
    | cons a as => exact (hVoid a).elim
  exact ⟨fun _ => [],by simp [he,validAllocation],by simp [he,flatten],fun a => (hVoid a).elim⟩

theorem uniformNearThirdCap_nonnegative (ε : ℚ) (δ : ℝ) : 0≤uniformNearThirdCap ε δ := by
  apply le_csSup (show BddAbove {κ : ℝ | UniformNearThirdSafe ε δ κ} from ⟨1,fun _ h => h.2.1⟩)
  refine ⟨le_rfl,by norm_num,?_⟩
  intro _ _ _ _ b _ _ _ hb hCap
  exact (hb.not_ge hCap).elim

/-- Proposition 6 in its right-limsup form with the precise
quantitative proper covering family as the input. -/
theorem covering_right_limsup (hFam : CoveringFamily) :
    rightLimSupZero (fun δ => cStar δ*coveringScale (1/δ)/δ)≤8 := by
  apply rightLimSupZero_le
  · exact ⟨1,by norm_num,fun δ hδ _ =>
      div_nonneg (mul_nonneg (cStar_nonnegative δ) (small_scale_nonneg δ hδ)) hδ.le⟩
  · exact eventual_covering_ratio hFam

theorem uniform_near_third_right_limsup (ε : ℚ) (hε : 0<ε)
    (hFam : CoveringFamilyWith (fun m v => ∀ g<m, (1:ℚ)/4<v g ∧ v g<(1:ℚ)/2)) :
    rightLimSupZero (fun δ => uniformNearThirdCap ε δ*coveringScale (1/δ)/δ)≤8 := by
  apply rightLimSupZero_le
  · exact ⟨1,by norm_num,fun δ hδ _ =>
      div_nonneg (mul_nonneg (uniformNearThirdCap_nonnegative ε δ) (small_scale_nonneg δ hδ)) hδ.le⟩
  · exact eventual_uniform_near_third_ratio ε hε hFam

end MMS.Paper
