import Saf.OrderedFExpansion

open scoped BigOperators

namespace Saf.OrderedWitness

open FVertex FArc

variable {Q : Type*} [Fintype Q] [PartialOrder Q] [Nonempty Q]

private theorem fCoefficient_abs_le_one (k : ℝ) (hk : k∈Set.Icc 0 1) (S : Finset FArc) :
    |fCycleCoefficient k S|≤1 := by
  unfold fCycleCoefficient
  split
  · simpa [abs_neg,abs_of_nonneg hk.1] using hk.2
  · rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg hk.1]
    exact pow_le_one₀ hk.1 hk.2

private theorem fResidual_comparable (x : FVertex → Q) (S : Finset FArc)
    (hS : ¬ fBothOmitted S)
    (hSuccess : ∀ e∈fChosen S, x ((fCore Unit).tail e)≤x ((fCore Unit).head e)) :
    x source≤x first ∨ x extraSource≤x third := by
  classical
  by_cases h₀ : long₀∈S
  · exact Or.inl (hSuccess long₀ (Finset.mem_union_right _ h₀))
  · have h₂ : long₂∈S := by by_contra h; exact hS ⟨h₀,h⟩
    have h₃ : x extraSource≤x extraMiddle := hSuccess extra₀ (by simp [fChosen,fRequired])
    have h₄ : x extraMiddle≤x middle := hSuccess extra₁ (by simp [fChosen,fRequired])
    have h₅ : x middle≤x third := hSuccess long₂ (Finset.mem_union_right _ h₂)
    exact Or.inr (h₃.trans (h₄.trans h₅))

private theorem fResidual_summand (p q : Q → ℝ)
    (hp : ∀ x, p x∈Set.Icc 0 1) (hq : ∀ x, q x∈Set.Icc 0 1)
    (β : ℝ) (hβ : 0≤β) (hComp : ∀ x y, x≤y → p x*q y≤β)
    (k : ℝ) (hk : k∈Set.Icc 0 1) (x : FVertex → Q) (S : Finset FArc)
    (hS : ¬ fBothOmitted S) :
    fCoreSummand p q k x S≤β := by
  classical
  let Success (e : FArc) := x ((fCore Unit).tail e)≤x ((fCore Unit).head e)
  by_cases h : ∀ e∈fChosen S, Success e
  · have hI : (∏ e∈fChosen S, fArcIndicator x e)=1 := by
      rw [Finset.prod_congr rfl (fun e he => show fArcIndicator x e=1 by simp [fArcIndicator,h e he])]
      simp
    have hWeight : 0≤fCoreWeight p q x := by
      unfold fCoreWeight
      exact mul_nonneg (mul_nonneg (mul_nonneg (hp _).1 (hp _).1) (hq _).1) (hq _).1
    have hCoeff : fCycleCoefficient k S≤1 := (le_abs_self _).trans (fCoefficient_abs_le_one k hk S)
    have hW : fCoreWeight p q x≤β := by
      rcases fResidual_comparable x S hS h with h₀|h₁
      · rw [show fCoreWeight p q x=(p (x source)*q (x first))*(p (x extraSource)*q (x third)) by
          unfold fCoreWeight; ring]
        have hb : p (x extraSource)*q (x third)≤1 := by
          simpa using mul_le_mul (hp (x extraSource)).2 (hq (x third)).2 (hq (x third)).1 zero_le_one
        exact (mul_le_of_le_one_right (mul_nonneg (hp _).1 (hq _).1) hb).trans (hComp _ _ h₀)
      · rw [show fCoreWeight p q x=(p (x extraSource)*q (x third))*(p (x source)*q (x first)) by
          unfold fCoreWeight; ring]
        have hb : p (x source)*q (x first)≤1 := by
          simpa using mul_le_mul (hp (x source)).2 (hq (x first)).2 (hq (x first)).1 zero_le_one
        exact (mul_le_of_le_one_right (mul_nonneg (hp _).1 (hq _).1) hb).trans (hComp _ _ h₁)
    unfold fCoreSummand
    rw [hI,mul_one]
    exact (mul_le_of_le_one_left hWeight hCoeff).trans hW
  · push_neg at h
    obtain ⟨e,he,hn⟩ := h
    have hZero : fArcIndicator x e=0 := by simp [fArcIndicator,Success] at hn ⊢; exact hn
    rw [fCoreSummand,Finset.prod_eq_zero he hZero,mul_zero]
    exact hβ

theorem fCore_residual_bound (p q : Q → ℝ)
    (hp : ∀ x, p x∈Set.Icc 0 1) (hq : ∀ x, q x∈Set.Icc 0 1)
    (β : ℝ) (hβ : 0≤β) (hComp : ∀ x y, x≤y → p x*q y≤β)
    (k : ℝ) (hk : k∈Set.Icc 0 1) :
    fCoreTotal p q k≤fOmittedTwoTerm p q k+64*(Fintype.card Q:ℝ)^8*β := by
  classical
  let S := fCycleChoices.filter (fun T => ¬fBothOmitted T)
  have hS : S.card≤64 := by
    have hc : fCycle.card=6 := by decide
    have hSub : S⊆fCycle.powerset := by
      intro T hT
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1
    have hh := Finset.card_le_card hSub
    rw [Finset.card_powerset,hc] at hh
    exact hh
  have hCard : Fintype.card (FVertex → Q)=(Fintype.card Q)^8 := by
    rw [Fintype.card_fun]
    have hV : Fintype.card FVertex=8 := by decide
    rw [hV]
  have hBound (x : FVertex → Q) : (∑ T∈S, fCoreSummand p q k x T)≤64*β := calc
    _ ≤ ∑ _T∈S, β := Finset.sum_le_sum (fun T hT =>
      fResidual_summand p q hp hq β hβ hComp k hk x T (Finset.mem_filter.mp hT).2)
    _ = (S.card:ℝ)*β := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hβ
  rw [fCore_split]
  apply add_le_add_left
  calc
    (∑ x : FVertex → Q, ∑ T∈S, fCoreSummand p q k x T) ≤
        ∑ _x : FVertex → Q, 64*β := Finset.sum_le_sum fun x _ => hBound x
    _ = _ := by simp [hCard,nsmul_eq_mul]; ring

/-- The exact two manuscript sample points for the normalized
eight-spin sum, with the full contribution of all remaining
cycle selections included. -/
theorem fCore_two_test_points (p q : Q → ℝ)
    (hp : ∀ x, p x∈Set.Icc 0 1) (hq : ∀ x, q x∈Set.Icc 0 1)
    (hP : ∃ x, p x=1) (hQ : ∃ x, q x=1)
    (β : ℝ) (hβ : 0≤β) (hComp : ∀ x y, x≤y → p x*q y≤β)
    (ε : ℝ) (hε : 0<ε) (hε' : ε≤1/16) :
    ∃ z, (z=ε/2 ∨ z=ε) ∧
      fCoreTotal p q (z/Fintype.card Q)≤-ε^4/(64*(Fintype.card Q:ℝ)^4)+64*(Fintype.card Q:ℝ)^8*β := by
  obtain ⟨z,hz,hle⟩ := fOmittedTwo_test_points p q (fun x => (hp x).1) (fun x => (hq x).1) hP hQ ε hε
  have hs : (1:ℝ)≤Fintype.card Q := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
  have hz₀ : 0<z := hz.elim (fun h => by rw [h]; positivity) (fun h => h.symm ▸ hε)
  have hz₁ : z≤ε := hz.elim (fun h => by rw [h]; linarith) le_of_eq
  have hk : z/(Fintype.card Q:ℝ)∈Set.Icc 0 1 :=
    ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
  exact ⟨z,hz,(fCore_residual_bound p q hp hq β hβ hComp _ hk).trans (add_le_add_right hle _)⟩

noncomputable def fInWeights (r : ℕ) (x : Q) : ℝ :=
  (incoming x / incomingMax (Q := Q))^(2*r)

noncomputable def fOutWeights (r : ℕ) (x : Q) : ℝ :=
  (outgoing x / outgoingMax (Q := Q))^(2*r)

theorem fCore_uniform_negative (r : ℕ) (ε : ℝ) (hε : ε≤1/16)
    (hStrict : ∃ x y : Q, x<y)
    (hSmall : 8*(Fintype.card Q:ℝ)^3*(2/3:ℝ)^r<ε) :
    ∃ z : ℝ, (z=ε/2 ∨ z=ε) ∧
      fCoreTotal (fInWeights (Q := Q) r) (fOutWeights r) (z/Fintype.card Q)<0 := by
  classical
  obtain ⟨a,ha⟩ := maxValue_attained (incoming (Q := Q))
  obtain ⟨b,hb⟩ := maxValue_attained (outgoing (Q := Q))
  change incoming a=incomingMax (Q := Q) at ha
  change outgoing b=outgoingMax (Q := Q) at hb
  have hF : 0<incomingMax (Q := Q) := ((lowerSize_pos a).trans_le (incoming_ge_size a)).trans_eq ha
  have hG : 0<outgoingMax (Q := Q) := ((upperSize_pos b).trans_le (outgoing_ge_size b)).trans_eq hb
  have hp (x : Q) : fInWeights r x∈Set.Icc 0 1 := by
    have hn := (lowerSize_pos x).le.trans (incoming_ge_size x)
    have hl := (div_le_one hF).mpr (value_le_max incoming x)
    exact ⟨pow_nonneg (div_nonneg hn hF.le) _,pow_le_one₀ (div_nonneg hn hF.le) hl⟩
  have hq (x : Q) : fOutWeights r x∈Set.Icc 0 1 := by
    have hn := (upperSize_pos x).le.trans (outgoing_ge_size x)
    have hl := (div_le_one hG).mpr (value_le_max outgoing x)
    exact ⟨pow_nonneg (div_nonneg hn hG.le) _,pow_le_one₀ (div_nonneg hn hG.le) hl⟩
  have hComp (x y : Q) (hxy : x≤y) :
      fInWeights r x*fOutWeights r y≤(4/9:ℝ)^(2*r) := by
    unfold fInWeights fOutWeights
    rw [← mul_pow,div_mul_div_comm]
    apply pow_le_pow_left₀ (by
      exact div_nonneg (mul_nonneg ((lowerSize_pos x).le.trans (incoming_ge_size x))
        ((upperSize_pos y).le.trans (outgoing_ge_size y))) (mul_nonneg hF.le hG.le))
    exact (div_le_iff₀ (mul_pos hF hG)).mpr (by
      have hg := ordered_two_step_gap hStrict x y hxy
      simpa only [mul_assoc] using hg)
  have hP : ∃ x, fInWeights r x=1 := ⟨a,by simp [fInWeights,ha,hF.ne']⟩
  have hQ : ∃ x, fOutWeights r x=1 := ⟨b,by simp [fOutWeights,hb,hG.ne']⟩
  have hPos : 0<ε := (by positivity : 0≤8*(Fintype.card Q:ℝ)^3*(2/3:ℝ)^r).trans_lt hSmall
  obtain ⟨z,hz,hle⟩ := fCore_two_test_points _ _ hp hq hP hQ _ (by positivity) hComp ε hPos hε
  refine ⟨z,hz,hle.trans_lt ?_⟩
  linarith [fUniform_error_dominated (Q := Q) r ε hSmall]

end Saf.OrderedWitness
