import MMS.AnyPrice
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace MMS.Paper

/-- Weighted proper bundles certify affordability at every normalized
price vector. Each good may have total fractional usage at most one. -/
theorem fractional_affordability {G : Type*} [Fintype G] [DecidableEq G]
    (patterns : Finset (Finset G)) (x : Finset G → ℝ) (r : ℝ)
    (hr : 0 < r) (hx : ∀ B ∈ patterns, 0 ≤ x B)
    (hsum : (∑ B ∈ patterns, x B) = r)
    (hload : ∀ g : G, (∑ B ∈ patterns with g ∈ B, x B) ≤ 1)
    (price : G → ℝ) (hp : ∀ g, 0 ≤ price g) (ht : (∑ g, price g) = 1) :
    ∃ B ∈ patterns, 0 < x B ∧ (∑ g ∈ B, price g) ≤ 1/r := by
  classical
  have hcost : (∑ B ∈ patterns, x B * ∑ g ∈ B, price g) ≤ 1 := by
    have he : (∑ B ∈ patterns, x B * ∑ g ∈ B, price g) =
        ∑ g : G, price g * (∑ B ∈ patterns with g ∈ B, x B) := by
      simp only [Finset.mul_sum]
      have h₁ (B : Finset G) : (∑ g ∈ B, x B * price g) =
          ∑ g : G, if g ∈ B then x B * price g else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext g
        simp
      simp only [h₁]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro B _
      by_cases h : g ∈ B <;> simp [h,mul_comm]
    rw [he,← ht]
    exact Finset.sum_le_sum (fun g _ => by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hload g) (hp g))
  by_contra H
  have hgt (B) (hB : B ∈ patterns) (hpos : 0 < x B) :
      1/r < ∑ g ∈ B, price g := lt_of_not_ge (fun h => H ⟨B,hB,hpos,h⟩)
  have hle (B) (hB : B ∈ patterns) : x B * (1/r) ≤ x B * (∑ g ∈ B, price g) := by
    by_cases h : 0 < x B
    · exact mul_le_mul_of_nonneg_left (hgt B hB h).le h.le
    · have hz : x B = 0 := le_antisymm (le_of_not_gt h) (hx B hB)
      simp [hz]
  have hex : ∃ B ∈ patterns, 0 < x B := by
    by_contra hn
    apply hr.ne'
    rw [← hsum]
    apply Finset.sum_eq_zero
    intro B hB
    exact le_antisymm (le_of_not_gt (fun hp => hn ⟨B,hB,hp⟩)) (hx B hB)
  obtain ⟨B,hB,hb⟩ := hex
  have hlt := Finset.sum_lt_sum hle ⟨B,hB,mul_lt_mul_of_pos_left (hgt B hB hb) hb⟩
  rw [← Finset.sum_mul,hsum,mul_one_div_cancel hr.ne'] at hlt
  exact (not_lt_of_ge hcost) hlt

theorem logStar_mono : Monotone logStar := by
  intro a b hab
  by_contra H
  have hlt : logStar b < logStar a := lt_of_not_ge H
  have hlow := (spec a).2 _ hlt
  have hup := (spec b).1
  omega

/-- Largest integer strictly below x, with the one-unit rounding
interval used for the strict unassigned-budget condition. -/
theorem integer_strictly_below (x : ℝ) (hx : 1 < x) :
    ∃ r : ℕ, x-1 ≤ (r:ℝ) ∧ (r:ℝ) < x := by
  let r := ⌈x⌉₊-1
  have hc : x ≤ (⌈x⌉₊:ℝ) := Nat.le_ceil x
  have hp : 1 ≤ ⌈x⌉₊ := by
    by_contra H
    have he : ⌈x⌉₊ = 0 := by omega
    rw [he] at hc
    norm_num at hc
    linarith
  have hr : r+1 = ⌈x⌉₊ := Nat.sub_add_cancel hp
  have hrc : (r:ℝ)+1 = (⌈x⌉₊:ℝ) := by exact_mod_cast hr
  refine ⟨r,by linarith,?_⟩
  by_contra H
  have h := Nat.ceil_le.mpr (le_of_not_gt H)
  omega

/-- For sufficiently large iterated logarithm, choose the equal
budget obstruction with an explicit constant in the upper estimate.
The unassigned fraction is strictly larger than delta. -/
theorem anyPrice_gap_parameters (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1/2)
    (hbig : 4004 ≤ logStar ⌈1/δ⌉₊) :
    ∃ n h : ℕ, 2 ≤ n ∧
      6 ≤ logStar (n+h) ∧ 1332*h < logStar (n+h)-3 ∧
      (n:ℝ)/((n+h:ℕ):ℝ) < 1-δ ∧
      1/((n+h:ℕ):ℝ) ≤ 2664*δ/(logStar ⌈1/δ⌉₊ : ℝ) := by
  let T := logStar ⌈1/δ⌉₊
  let h := (T-4)/1332
  have hh : 3 ≤ h := by dsimp [h,T] at *; omega
  have hhR : (3:ℝ) ≤ h := by exact_mod_cast hh
  have hx : 1 < (h:ℝ)/δ := (lt_div_iff₀ hδ).mpr (by linarith)
  obtain ⟨r,hrL,hrU⟩ := integer_strictly_below ((h:ℝ)/δ) hx
  have hr₂ : (2:ℝ)*(h:ℝ)-1 < r := by
    have hH : 0 < (h:ℝ) := by linarith
    have h₁ : (2:ℝ)*(h:ℝ) < (h:ℝ)/δ := (lt_div_iff₀ hδ).mpr (by nlinarith)
    linarith
  have hn : 2 ≤ r-h := by
    have hnat : (r:ℝ) + 1 > 2*(h:ℝ) := by linarith
    have hcast : 2*h < r+1 := by exact_mod_cast hnat
    omega
  have hrs : r-h+h = r := Nat.sub_add_cancel (by omega)
  have hrpos : 0 < (r:ℝ) := by linarith
  have hratioL : (h:ℝ)-δ ≤ (r:ℝ)*δ := by
    have hm := mul_le_mul_of_nonneg_right hrL hδ.le
    rw [sub_mul,div_mul_cancel₀ _ hδ.ne',one_mul] at hm
    exact hm
  have hceil : ⌈1/δ⌉₊ ≤ r := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hδ).mpr
    linarith
  have hlog := logStar_mono hceil
  have hhb : 1332*h ≤ T-4 := by dsimp [h]; omega
  have hT : T ≤ 1332*h+1335 := by dsimp [h]; omega
  have hT' : (T:ℝ) ≤ 1332*(h:ℝ)+1335 := by exact_mod_cast hT
  have hfrac := (lt_div_iff₀ hδ).mp hrU
  refine ⟨r-h,h,hn,?_,?_,?_,?_⟩
  · rw [hrs]
    omega
  · rw [hrs]
    omega
  · rw [hrs, Nat.cast_sub (by omega : h ≤ r)]
    apply (div_lt_iff₀ hrpos).mpr
    nlinarith
  · rw [hrs]
    have hTp : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
    have hhT : (T:ℝ) ≤ 2664*((h:ℝ)-δ) := by linarith
    apply (div_le_div_iff₀ hrpos hTp).mpr
    nlinarith [mul_le_mul_of_nonneg_left hratioL (by norm_num : (0:ℝ) ≤ 2664)]

end MMS.Paper
