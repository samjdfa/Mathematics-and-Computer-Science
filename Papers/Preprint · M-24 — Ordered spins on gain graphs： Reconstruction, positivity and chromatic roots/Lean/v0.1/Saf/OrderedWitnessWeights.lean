import Saf.OrderedTwoStepGap

open scoped BigOperators

namespace Saf.OrderedWitness

variable {Q : Type*} [Fintype Q] [PartialOrder Q] [Nonempty Q]

noncomputable def incomingMean : ℝ := (∑ x : Q, lowerSize x)/Fintype.card Q

noncomputable def outgoingMean : ℝ := (∑ x : Q, upperSize x)/Fintype.card Q

theorem two_order_means_equal : incomingMean (Q := Q)=outgoingMean (Q := Q) := by
  classical
  have hL (x : Q) : lowerSize x=∑ y : Q, if y≤x then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [lowerSize,below]
  have hU (x : Q) : upperSize x=∑ y : Q, if x≤y then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [upperSize,above]
  simp only [incomingMean,outgoingMean,hL,hU]
  rw [Finset.sum_comm]

noncomputable def incomingShift (z : ℝ) (x : Q) : ℝ :=
  incoming x-z*(lowerSize x+incomingMean (Q := Q))+z^2

noncomputable def outgoingShift (z : ℝ) (x : Q) : ℝ :=
  outgoing x-z*(upperSize x+outgoingMean (Q := Q))+z^2

noncomputable def edgeFactor (z : ℝ) (x y : Q) : ℝ := by
  classical
  exact (Fintype.card Q:ℝ)*(if x≤y then 1 else 0)-z

theorem average_incoming_edge (z : ℝ) (y : Q) :
    (∑ x : Q, edgeFactor z x y)/Fintype.card Q=lowerSize y-z := by
  classical
  let s : ℝ := Fintype.card Q
  have hs : 0<s := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
  have hSum : (∑ x : Q, (if x≤y then 1 else 0 : ℝ))=lowerSize y := by
    rw [← Finset.sum_filter]
    simp [lowerSize,below]
  unfold edgeFactor
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hSum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change (s*lowerSize y-s*z)/s=lowerSize y-z
  field_simp

/-- Conditional tree weight of a two-edge incoming path. The
mean term is the average lower-set size across the target. -/
theorem two_edges_incoming (z : ℝ) (x : Q) :
    (∑ y : Q, (∑ a : Q, edgeFactor z a y*edgeFactor z y x))/
      (Fintype.card Q:ℝ)^2=incomingShift z x := by
  classical
  let s : ℝ := Fintype.card Q
  have hs : 0<s := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
  have he (y : Q) : (∑ a : Q, edgeFactor z a y)=s*(lowerSize y-z) := by
    have he := (div_eq_iff hs.ne').mp (average_incoming_edge z y)
    exact he.trans (mul_comm _ _)
  have hSum : (∑ y : Q, (lowerSize y-z)*edgeFactor z y x)=
      s*(incoming x-z*lowerSize x)-z*((∑ y : Q, lowerSize y)-s*z) := by
    calc
      _ = ∑ y : Q, (if y≤x then s*(lowerSize y-z) else 0)-z*(lowerSize y-z) := by
        apply Finset.sum_congr rfl
        intro y _
        unfold edgeFactor
        by_cases h : y≤x <;> simp [h,s] <;> ring
      _ = _ := by
        rw [Finset.sum_sub_distrib,← Finset.sum_filter,← Finset.mul_sum,← Finset.mul_sum]
        simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,s]
        rfl
  calc
    _ = (s*(∑ y : Q, (lowerSize y-z)*edgeFactor z y x))/s^2 := by
      congr 1
      simp only [← Finset.sum_mul,he,Finset.mul_sum,mul_assoc]
    _ = _ := by
      rw [hSum]
      unfold incomingShift incomingMean
      change (s*(s*(incoming x-z*lowerSize x)-z*((∑ y : Q, lowerSize y)-s*z)))/s^2=
        incoming x-z*(lowerSize x+(∑ y : Q, lowerSize y)/s)+z^2
      field_simp
      ring

theorem two_edges_outgoing (z : ℝ) (x : Q) :
    (∑ y : Q, (∑ a : Q, edgeFactor z x y*edgeFactor z y a))/
      (Fintype.card Q:ℝ)^2=outgoingShift z x := by
  simpa [edgeFactor,mul_comm,outgoingShift,incomingShift] using
    (two_edges_incoming (Q := Qᵒᵈ) z x)

private theorem incomingMean_nonneg : 0≤incomingMean (Q := Q) :=
  div_nonneg (Finset.sum_nonneg (fun x _ => (lowerSize_pos x).le)) (by positivity)

private theorem incomingMean_le (F : ℝ) (h : ∀ x : Q, lowerSize x≤F) :
    incomingMean (Q := Q)≤F := by
  have hs : (0:ℝ)<Fintype.card Q := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
  apply (div_le_iff₀ hs).mpr
  calc
    _ ≤ ∑ _x : Q, F := Finset.sum_le_sum (fun x _ => h x)
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

theorem incomingShift_bounds (z : ℝ) (hz : 0≤z) (hz₁ : z≤1) (F : ℝ)
    (hF : ∀ y : Q, incoming y≤F) (x : Q) :
    incoming x-2*z*F≤incomingShift z x ∧ incomingShift z x≤incoming x := by
  have hL : lowerSize x≤F := (incoming_ge_size x).trans (hF x)
  have hm : incomingMean (Q := Q)≤F :=
    incomingMean_le F (fun y => (incoming_ge_size y).trans (hF y))
  have hLt : (1:ℝ)≤lowerSize x := by
    have h := (lowerSize_pos x)
    unfold lowerSize at h ⊢
    exact_mod_cast (show 1≤(below x).card by exact_mod_cast h)
  have hm₀ := incomingMean_nonneg (Q := Q)
  have hSub := mul_nonneg hz (show 0≤2*F-(lowerSize x+incomingMean (Q := Q)) by linarith)
  have hCut := mul_nonneg hz (show 0≤lowerSize x+incomingMean (Q := Q)-z by linarith)
  unfold incomingShift
  constructor <;> nlinarith

theorem outgoingShift_bounds (z : ℝ) (hz : 0≤z) (hz₁ : z≤1) (F : ℝ)
    (hF : ∀ y : Q, outgoing y≤F) (x : Q) :
    outgoing x-2*z*F≤outgoingShift z x ∧ outgoingShift z x≤outgoing x :=
  incomingShift_bounds (Q := Qᵒᵈ) z hz hz₁ F hF x

private theorem shifted_abs {z f a F : ℝ} (hz : 0≤z) (hZ : 2*z≤1)
    (hf : 0≤f) (hF : f≤F) (hLower : f-2*z*F≤a) (hUpper : a≤f) :
    |a|≤F := by
  have h := mul_nonneg (show 0≤1-2*z by linarith) (show 0≤F by linarith)
  exact abs_le.mpr ⟨by nlinarith,hUpper.trans hF⟩

/-- The comparable-endpoint bound survives the alternating tree
weights, even when a conditional factor has changed sign. -/
theorem shifted_comparable_gap (z : ℝ) (hz : 0≤z) (hZ : z≤1/16)
    (hStrict : ∃ x y : Q, x<y) (F G : ℝ)
    (hF : ∀ x : Q, incoming x≤F) (hG : ∀ x : Q, outgoing x≤G)
    (hMaxF : incomingMax (Q := Q)≤F) (hMaxG : outgoingMax (Q := Q)≤G)
    (x y : Q) (hxy : x≤y) :
    |incomingShift z x*outgoingShift z y|≤(4/9:ℝ)*F*G := by
  have hf := incomingShift_bounds z hz (by linarith) F hF x
  have hg := outgoingShift_bounds z hz (by linarith) G hG y
  have h₀ : 0≤incoming x := (lowerSize_pos x).le.trans (incoming_ge_size x)
  have h₁ : 0≤outgoing y := (upperSize_pos y).le.trans (outgoing_ge_size y)
  have hF₀ : 0≤F := h₀.trans (hF x)
  have hG₀ : 0≤G := h₁.trans (hG y)
  have hAF := shifted_abs hz (by linarith) h₀ (hF x) hf.1 hf.2
  have hAG := shifted_abs hz (by linarith) h₁ (hG y) hg.1 hg.2
  rw [abs_mul]
  by_cases hx : 0≤incomingShift z x
  · by_cases hy : 0≤outgoingShift z y
    · rw [abs_of_nonneg hx,abs_of_nonneg hy]
      have hBound := ordered_two_step_gap hStrict x y hxy
      have hM₀ : 0≤incomingMax (Q := Q) :=
        (lowerSize_pos x).le.trans ((incoming_ge_size x).trans (value_le_max incoming x))
      have hN₀ : 0≤outgoingMax (Q := Q) :=
        (upperSize_pos y).le.trans ((outgoing_ge_size y).trans (value_le_max outgoing y))
      exact (mul_le_mul hf.2 hg.2 hy h₀).trans (hBound.trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hMaxF (by norm_num)) hMaxG hN₀ (by positivity)))
    · have hNeg : |outgoingShift z y|≤2*z*G := by
        rw [abs_of_neg (lt_of_not_ge hy)]
        linarith [hg.1]
      exact (mul_le_mul hAF hNeg (abs_nonneg _) hF₀).trans
        (by nlinarith [mul_nonneg (show 0≤4/9-2*z by linarith) (mul_nonneg hF₀ hG₀)])
  · have hNeg : |incomingShift z x|≤2*z*F := by
      rw [abs_of_neg (lt_of_not_ge hx)]
      linarith [hf.1]
    exact (mul_le_mul hNeg hAG (abs_nonneg _) (by positivity)).trans
      (by nlinarith [mul_nonneg (show 0≤4/9-2*z by linarith) (mul_nonneg hF₀ hG₀)])

end Saf.OrderedWitness
