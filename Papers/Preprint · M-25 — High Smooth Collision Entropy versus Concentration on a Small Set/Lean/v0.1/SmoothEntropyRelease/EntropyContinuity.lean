import SmoothEntropyRelease.FiniteCoupling

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

def entropyTerm (x : ℝ) : ℝ := -(x * Real.log x)

def binaryEntropy (x : ℝ) : ℝ := (entropyTerm x + entropyTerm (1 - x)) / Real.log 2

private theorem entropyTerm_zero : entropyTerm 0 = 0 := by simp [entropyTerm]

private theorem entropyTerm_logo {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) :
    x * Real.log (x / s) = -entropyTerm x - x * Real.log s := by
  by_cases h : x = 0
  · simp [h, entropyTerm]
  · rw [Real.log_div h hs.ne', mul_sub]
    simp [entropyTerm]

private theorem entropy_mass_upper {X : Type*} [Fintype X] (A : Finset X) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) :
    (∑ x ∈ A, entropyTerm (p x)) ≤
      entropyTerm (groupMass A p) + groupMass A p * Real.log (A.card : ℝ) := by
  by_cases he : A.Nonempty
  · have hc : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr he
    have h := log_sum_group A p (fun _ => 1) hp (fun _ => zero_lt_one)
      (by simpa [groupMass] using hc)
    have hterm (x : X) : p x * Real.log (p x / 1) = -entropyTerm (p x) := by simp [entropyTerm]
    have hA : 0 ≤ groupMass A p := sum_nonneg fun x _ => hp x
    simp only [show groupMass A (fun _ => 1) = (A.card : ℝ) by simp [groupMass],
      entropyTerm_logo hA hc, hterm, sum_neg_distrib] at h
    linarith
  · simp [not_nonempty_iff_eq_empty.mp he, groupMass, entropyTerm_zero]

/-- Disintegration cannot lower entropy below that of the marginal.
The proof is valid for unnormalized rows as well. -/
private theorem entropy_mass_lower {X : Type*} [Fintype X] (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    entropyTerm (∑ x, p x) ≤ ∑ x, entropyTerm (p x) := by
  let s := ∑ x, p x
  have h (x : X) : -(p x * Real.log s) ≤ entropyTerm (p x) := by
    by_cases he : p x = 0
    · simp [he, entropyTerm_zero]
    · have hx : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm he)
      have hle : p x ≤ s := single_le_sum (s := univ) (fun y _ => hp y) (mem_univ x)
      exact neg_le_neg (mul_le_mul_of_nonneg_left (Real.log_le_log hx hle) hx.le)
  have hi := sum_le_sum (s := (univ : Finset X)) (fun x _ => h x)
  simpa [sum_neg_distrib, ← sum_mul, s, entropyTerm] using hi

/-- Log-sum with a reference law that may vanish where the numerator
also vanishes. Zero coordinates can be removed before applying it. -/
private theorem entropy_log_sum_dominated {X : Type*} [Fintype X] (a c : X → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hac : ∀ x, a x ≤ c x) :
    (∑ x, a x) * Real.log ((∑ x, a x) / (∑ x, c x)) ≤
      ∑ x, a x * Real.log (a x / c x) := by
  let A := univ.filter fun x => 0 < c x
  let c' := fun x => if 0 < c x then c x else 1
  have each (x : X) (hx : x ∉ A) : a x = 0 ∧ c x = 0 := by
    have hc : c x ≤ 0 := by simpa [A, not_lt] using hx
    exact ⟨le_antisymm ((hac x).trans hc) (ha x), le_antisymm hc ((ha x).trans (hac x))⟩
  by_cases hA : A.Nonempty
  · have hc' (x : X) : 0 < c' x := by dsimp [c']; split <;> positivity
    have hpos : 0 < groupMass A c' := by
      obtain ⟨x, hx⟩ := hA
      exact sum_pos' (fun y _ => (hc' y).le) ⟨x, hx, hc' x⟩
    have full (f : X → ℝ) (hz : ∀ x ∉ A, f x = 0) :
        (∑ x ∈ A, f x) = ∑ x, f x := by
      exact sum_subset (subset_univ A) (fun x _ hx => (hz x hx).symm)
    have h₁ : groupMass A a = ∑ x, a x := full a fun x hx => (each x hx).1
    have h₂ : groupMass A c' = ∑ x, c x := by
      unfold groupMass
      rw [← full c (fun x hx => (each x hx).2)]
      apply sum_congr rfl
      intro x hx
      simp [c', (mem_filter.mp hx).2]
    have h₃ : (∑ x ∈ A, a x * Real.log (a x / c' x)) =
        ∑ x, a x * Real.log (a x / c x) := by
      rw [← full (fun x => a x * Real.log (a x / c x)) (fun x hx => by simp [(each x hx).1])]
      apply sum_congr rfl
      intro x hx
      simp [c', (mem_filter.mp hx).2]
    have h := log_sum_group A a c' ha hc' hpos
    rwa [h₁, h₂, h₃] at h
  · have he (x : X) : a x = 0 := (each x (fun hx => hA ⟨x, hx⟩)).1
    simp [he]

private theorem entropy_flag_loss {X : Type*} [Fintype X] (a b : X → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) :
    (∑ x, entropyTerm (a x) + entropyTerm (b x) - entropyTerm (a x + b x)) ≤
      entropyTerm (∑ x, a x) + entropyTerm (∑ x, b x) - entropyTerm ((∑ x, a x) + ∑ x, b x) := by
  have formula (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      entropyTerm u + entropyTerm v - entropyTerm (u + v) =
        -(u * Real.log (u / (u + v)) + v * Real.log (v / (u + v))) := by
    by_cases h : u + v = 0
    · have hu0 : u = 0 := by linarith
      have hv0 : v = 0 := by linarith
      simp [hu0, hv0, entropyTerm_zero]
    · have hs : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm h)
      rw [entropyTerm_logo hu hs, entropyTerm_logo hv hs]
      unfold entropyTerm
      ring
  have h₁ := entropy_log_sum_dominated a (fun x => a x + b x) ha
    (fun x => le_add_of_nonneg_right (hb x))
  have h₂ := entropy_log_sum_dominated b (fun x => a x + b x) hb
    (fun x => le_add_of_nonneg_left (ha x))
  rw [sum_add_distrib] at h₁ h₂
  simp_rw [formula _ _ (ha _) (hb _)]
  rw [formula _ _ (sum_nonneg fun x _ => ha x) (sum_nonneg fun x _ => hb x)]
  rw [sum_neg_distrib, sum_add_distrib]
  linarith

/-- The finite coupling entropy bound with the exact alphabet factor
D-1. Each off-diagonal column has D-1 possible entries. -/
theorem coupling_shannon_bound {X : Type*} [Fintype X] [DecidableEq X]
    {p q : X → ℝ} {J : X → X → ℝ}
    (hp : probability p) (hq : probability q) (hJ : IsCoupling p q J) :
    shannonEntropy p - shannonEntropy q ≤
      binaryEntropy (couplingMismatch J) +
        couplingMismatch J * Real.logb 2 (Fintype.card X - 1 : ℕ) := by
  let a := fun y => J y y
  let b := fun y => ∑ x ∈ (univ : Finset X).erase y, J x y
  let δ := couplingMismatch J
  let L := Real.log ((Fintype.card X - 1 : ℕ) : ℝ)
  have hA (y : X) : 0 ≤ a y := hJ.1 _ _
  have hB (y : X) : 0 ≤ b y := sum_nonneg fun x _ => hJ.1 x y
  have col (y : X) : a y + b y = q y := by
    rw [← hJ.2.2 y, ← sum_erase_add (s := (univ : Finset X)) _ (mem_univ y)]
    exact add_comm _ _
  have hdiag : (∑ y, a y) = 1 - δ := by
    rw [couplingMismatch_eq hp hJ]
    dsimp [a]
    ring
  have hoff : (∑ y, b y) = δ := by
    have he := sum_congr (s := (univ : Finset X)) rfl (fun y _ => col y)
    rw [sum_add_distrib, hdiag, hq.2] at he
    linarith
  have joint_lower : (∑ x, entropyTerm (p x)) ≤ ∑ y, ∑ x, entropyTerm (J x y) := by
    rw [sum_comm]
    apply sum_le_sum
    intro x _
    rw [← hJ.2.1 x]
    exact entropy_mass_lower (J x) (hJ.1 x)
  have upper_point (y : X) :
      (∑ x, entropyTerm (J x y)) ≤ entropyTerm (a y) + entropyTerm (b y) + b y * L := by
    have ht := entropy_mass_upper (univ.erase y) (fun x => J x y) (fun x => hJ.1 x y)
    rw [card_erase_of_mem (mem_univ y), card_univ] at ht
    change _ ≤ entropyTerm (b y) + b y * L at ht
    rw [← sum_erase_add (s := (univ : Finset X)) _ (mem_univ y)]
    change _ + entropyTerm (a y) ≤ _
    linarith
  have joint_upper := sum_le_sum (s := (univ : Finset X)) (fun y _ => upper_point y)
  simp only [sum_add_distrib, ← sum_mul] at joint_upper
  rw [hoff] at joint_upper
  have flags := entropy_flag_loss a b hA hB
  simp only [sum_sub_distrib, sum_add_distrib, col, hdiag, hoff] at flags
  have hz : 1 - δ + δ = 1 := by ring
  rw [hz, show entropyTerm 1 = 0 by simp [entropyTerm], sub_zero] at flags
  have hmain : (∑ x, entropyTerm (p x)) - (∑ x, entropyTerm (q x)) ≤
      entropyTerm δ + entropyTerm (1 - δ) + δ * L := by
    linarith only [joint_lower, joint_upper, flags]
  have bits (r : X → ℝ) : shannonEntropy r = (∑ x, entropyTerm (r x)) / Real.log 2 := by
    rw [shannon_cost_identity]
    simp [entropyTerm, sum_neg_distrib]
  rw [bits, bits, ← sub_div, binaryEntropy]
  unfold Real.logb
  change _ ≤ _ + δ * (L / Real.log 2)
  rw [mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hmain (Real.log_pos (by norm_num)).le

theorem shannon_variation_continuity {X : Type*} [Fintype X] [DecidableEq X]
    {p q : X → ℝ} (hp : probability p) (hq : probability q) :
    |shannonEntropy p - shannonEntropy q| ≤
      binaryEntropy (totalVariationMass p q) +
        totalVariationMass p q * Real.logb 2 (Fintype.card X - 1 : ℕ) := by
  obtain ⟨hJ, hd⟩ := overlapCoupling_spec hp hq
  obtain ⟨hJ', hd'⟩ := overlapCoupling_spec hq hp
  have e : totalVariationMass q p = totalVariationMass p q := by
    unfold totalVariationMass
    congr 1
    exact sum_congr rfl fun x _ => abs_sub_comm _ _
  have a := coupling_shannon_bound hp hq hJ
  have b := coupling_shannon_bound hq hp hJ'
  rw [hd] at a
  rw [hd', e] at b
  exact abs_le.mpr ⟨by linarith only [b], a⟩

end
end SmoothEntropyRelease
