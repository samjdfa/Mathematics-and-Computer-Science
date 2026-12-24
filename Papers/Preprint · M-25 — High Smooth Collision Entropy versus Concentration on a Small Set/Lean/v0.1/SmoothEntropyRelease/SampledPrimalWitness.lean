import SmoothEntropyRelease.SeparatedSampleBudget
import SmoothEntropyRelease.InformationTails

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

variable {X : Type*} [Fintype X]

def drawMean {k : ℕ} (s : Fin k → X) (f : X → ℝ) := (∑ i, f (s i))/(k : ℝ)

theorem drawMean_le_of_pointwise {k : ℕ} (s : Fin k → X) (f g : X → ℝ)
    (h : ∀ i, f (s i) ≤ g (s i)) : drawMean s f ≤ drawMean s g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem drawMean_affine {k : ℕ} (hk : 0 < k) (s : Fin k → X) (f g : X → ℝ) (a b c : ℝ) :
    drawMean s (fun x => a*f x+b*g x+c) = a*drawMean s f+b*drawMean s g+c := by
  simp only [drawMean,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [show (k:ℝ) ≠ 0 by exact_mod_cast hk.ne'] <;> ring

theorem drawMean_tails (p f : X → ℝ) (hp : probability p) {k : ℕ} (hk : 0 < k)
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ B) :
    let μ := ∑ x, p x*f x
    let ξ := Real.exp (-(k:ℝ)*δ^2/8)
    finiteEventMass (tensorLaw p) (fun s : Fin k → X => μ+B*δ/4 < drawMean s f) ≤ ξ ∧
      finiteEventMass (tensorLaw p) (fun s : Fin k → X => drawMean s f < μ-B*δ/4) ≤ ξ := by
  intro μ ξ
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have ha : 0 < B*δ/4 := by positivity
  have he : -2*(k:ℝ)*(B*δ/4)^2/B^2 = -(k:ℝ)*δ^2/8 := by field_simp [hB.ne']; ring
  constructor
  · simpa only [finiteEventMass,drawMean,lt_div_iff₀ hk',totalInformation,mul_comm (μ+_),he,μ,ξ]
      using product_upper_information_tail p f hp k hB ha hf
  · simpa only [finiteEventMass,drawMean,div_lt_iff₀ hk',totalInformation,mul_comm (μ-_),he,μ,ξ]
      using product_lower_information_tail p f hp k hB ha hf

theorem circuit_observable_mean {N m : ℕ} (C : BitStrings N → BitStrings m)
    (f : BitStrings m → ℝ) :
    (∑ s, uniformLaw _ s*f (C s)) = ∑ x, circuitLaw C x*f x := by
  simp only [circuitLaw,pushLaw,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

/-- Cap the common mass of a high-promise witness at H. Its quadratic
cost per sample lies in [0,H]. The extra mass discarded by the cap
is bounded by the collision mass divided by 4H. -/
theorem bounded_primal_witness (p q : X → ℝ) (hp : probability p) (hq : probability q)
    {ρ τ δ : ℝ} (hTV : totalVariationMass p q ≤ ρ) (hcol : collisionMass q ≤ τ/2)
    (hτ : 0 < τ) (hδ : 0 < δ) :
    let H := τ/δ
    ∃ E D : X → ℝ,
      (∀ x, 0 ≤ E x ∧ E x ≤ H) ∧ (∀ x, 0 ≤ D x ∧ D x ≤ 1) ∧
      (∑ x, p x * E x) ≤ τ/2 ∧ (∑ x, p x * D x) ≤ ρ+δ/8 ∧
      ∀ x, 0 < p x → ∀ u, 0 < u →
        u*sampledScore (p x/u) ≤ E x + 2*u*D x := by
  intro H
  have hH : 0 < H := div_pos hτ hδ
  let r (x : X) := min (p x) (q x)
  let a (x : X) := min (r x) H
  let E (x : X) := (a x)^2 / p x
  let D (x : X) := 1-a x/p x
  have hr (x) : 0 ≤ r x := le_min (hp.1 x) (hq.1 x)
  have ha (x) : 0 ≤ a x := le_min (hr x) hH.le
  have hap (x) : a x ≤ p x := (min_le_left _ _).trans (min_le_left _ _)
  have haq (x) : a x ≤ q x := (min_le_left _ _).trans (min_le_right _ _)
  have ze (x) (hz : p x=0) : a x = 0 := le_antisymm ((hap x).trans_eq hz) (ha x)
  have henergy (x) : p x*E x = (a x)^2 := by
    by_cases hz : p x=0
    · simp [E,hz,ze x hz]
    · dsimp [E]; field_simp
  have hdef (x) : p x*D x = p x-a x := by
    by_cases hz : p x=0
    · simp [D,hz,ze x hz]
    · dsimp [D]; field_simp
  have hloss (x) : r x-a x ≤ (q x)^2/(4*H) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*H)).mpr
    rcases le_total (r x) H with h | h
    · simp [a,min_eq_left h,sq_nonneg]
    · rw [show a x=H from min_eq_right h]
      have hs := pow_le_pow_left₀ (hr x) (min_le_right (p x) (q x)) 2
      nlinarith only [sq_nonneg (r x-2*H),hs]
  refine ⟨E,D,?_,?_,?_,?_,?_⟩
  · intro x
    refine ⟨div_nonneg (sq_nonneg _) (hp.1 _),?_⟩
    by_cases hz : p x = 0
    · simpa [E,hz] using hH.le
    · apply (div_le_iff₀ (lt_of_le_of_ne (hp.1 _) (Ne.symm hz))).mpr
      have hh : a x ≤ H := min_le_right _ _
      nlinarith only [mul_le_mul hh (hap x) (ha x) hH.le]
  · intro x
    refine ⟨sub_nonneg.mpr ?_,sub_le_self _ (div_nonneg (ha x) (hp.1 _))⟩
    by_cases hz : p x = 0
    · simp [hz]
    · exact (div_le_one (lt_of_le_of_ne (hp.1 _) (Ne.symm hz))).mpr (hap _)
  · simp_rw [henergy]
    exact (sum_le_sum fun x _ => pow_le_pow_left₀ (ha x) (haq x) 2).trans hcol
  · have h := sum_le_sum (s := (univ : Finset X)) (fun x _ => hloss x)
    rw [sum_sub_distrib,← sum_div] at h
    have ho : (∑ x, r x) = 1-totalVariationMass p q := overlap_mass hp.2 hq.2
    have hfrac : collisionMass q / (4*H) ≤ δ/8 := by
      apply (div_le_iff₀ (by positivity : 0 < 4*H)).mpr
      convert hcol using 1
      dsimp [H]; field_simp [hδ.ne'] <;> ring
    change (∑ x, r x)-(∑ x, a x) ≤ collisionMass q/(4*H) at h
    simp_rw [hdef,sum_sub_distrib,hp.2]
    linarith
  · intro x hpx u hu
    have hc := trim_coordinate (p x) u (a x) (hap x)
    have hs := sampled_coordinate hpx.le hu
    have h1 := henergy x
    have h2 := hdef x
    apply (mul_le_mul_left hpx).mp
    nlinarith only [hc,hs,h1,congrArg (fun z : ℝ => 2*u*z) h2]

end
end SmoothEntropyRelease
