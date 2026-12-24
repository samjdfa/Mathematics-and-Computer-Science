import SmoothEntropyRelease.TrimmedCollision

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

def atomLaw (zero : X) (a : ℝ) : X → ℝ := twoGroup {zero} a

def uniformHeight (X : Type*) [Fintype X] : ℝ := 1 / (Fintype.card X : ℝ)

def flagMixture (zero : X) (w : ℝ) (x : X) : ℝ :=
  (if x = zero then w else 0) + (1 - w) * uniformHeight X

private theorem atom_complement_card (zero : X) :
    ({zero}ᶜ : Finset X).card = Fintype.card X - 1 := by simp [card_compl]

private theorem atomLaw_anchor (zero : X) (a : ℝ) : atomLaw zero a zero = a := by
  simp [atomLaw, twoGroup]

private theorem uniform_level {L : ℝ} (hL : 0 < L) (x : ℝ) :
    groupCollision 1 L x -
      groupCollision 1 L (1 / (1 + L)) =
        (1 + L) / L * (x - 1 / (1 + L)) ^ 2 := by
  unfold groupCollision
  field_simp [hL.ne', show 1 + L ≠ 0 by linarith] <;> ring

theorem collision_increasing_away {L b x : ℝ} (hL : 0 < L)
    (hb : 1 / (1 + L) ≤ b) (hx : b ≤ x) :
    groupCollision 1 L b ≤ groupCollision 1 L x := by
  have hs := pow_le_pow_left₀ (sub_nonneg.mpr hb) (sub_le_sub_right hx (1 / (1 + L))) 2
  have hp := mul_le_mul_of_nonneg_left hs (show 0 ≤ (1 + L) / L by positivity)
  rw [← uniform_level hL b, ← uniform_level hL x] at hp
  linarith

/-- The distinguished-label optimizer is exactly the larger of the
uniform mass and the original atom mass minus the variation radius. -/
theorem distinguished_optimizer (zero : X) {a ρ : ℝ}
    (hD : 2 ≤ Fintype.card X) (ha : uniformHeight X ≤ a) (ha1 : a ≤ 1)
    (hρ : 0 ≤ ρ) :
    let b := max (uniformHeight X) (a - ρ)
    IsSmoothMinimum (atomLaw zero a) ρ (atomLaw zero b) ∧
      collisionMass (atomLaw zero b) = b ^ 2 + (1 - b) ^ 2 / ((Fintype.card X : ℝ) - 1) := by
  let L : ℝ := (({zero}ᶜ : Finset X).card : ℝ)
  have hCL : 0 < ({zero}ᶜ : Finset X).card := by rw [atom_complement_card]; omega
  have hL : 0 < L := by exact_mod_cast hCL
  have hcard : (Fintype.card X : ℝ) = 1 + L := by
    have he := sum_compl_add_sum ({zero} : Finset X) (fun _ => (1 : ℝ))
    dsimp [L]
    simp at he ⊢
    linarith
  have hU : uniformHeight X = 1 / (1 + L) := by unfold uniformHeight; rw [hcard]
  let b := max (uniformHeight X) (a - ρ)
  have hU0 : 0 ≤ uniformHeight X := by rw [hU]; positivity
  have hb0 : 0 ≤ b := hU0.trans (le_max_left _ _)
  have hbA : b ≤ a := max_le ha (sub_le_self _ hρ)
  have hba : a - b ≤ ρ := by
    have h := le_max_right (uniformHeight X) (a - ρ)
    linarith
  have hp : probability (atomLaw zero a) :=
    twoGroup_probability {zero} (hU0.trans ha) ha1 (by simp) hCL
  have hq : probability (atomLaw zero b) :=
    twoGroup_probability {zero} hb0 (hbA.trans ha1) (by simp) hCL
  have hdist := twoGroup_variation ({zero} : Finset X) hbA (by simp) hCL
  have hcollision : collisionMass (atomLaw zero b) = groupCollision 1 L b := by
    simpa [atomLaw, L] using twoGroup_collision ({zero} : Finset X) b (by simp) hCL
  refine ⟨⟨hq.1, hq.2, hdist.trans_le hba, ?_⟩, ?_⟩
  · intro y hy hs hTV
    have hv := (group_mass_le_variation ({zero} : Finset X) hp ⟨hy, hs⟩).trans hTV
    have hmass : a - ρ ≤ groupMass ({zero} : Finset X) y := by
      simp only [groupMass, sum_singleton, atomLaw_anchor] at hv
      unfold groupMass
      simp only [sum_singleton]
      linarith
    have hCS : groupCollision 1 L (groupMass ({zero} : Finset X) y) ≤ collisionMass y := by
      simpa [L] using joint_group_collision_bound ({zero} : Finset X) y ⟨hy, hs⟩ (by simp) hCL
    rw [hcollision]
    apply le_trans _ hCS
    by_cases hsmooth : a - ρ ≤ uniformHeight X
    · change groupCollision 1 L (max (uniformHeight X) (a - ρ)) ≤ _
      rw [max_eq_left hsmooth, hU]
      have h := uniform_level hL (groupMass ({zero} : Finset X) y)
      have hp := mul_nonneg (show 0 ≤ (1 + L) / L by positivity)
        (sq_nonneg (groupMass ({zero} : Finset X) y - 1 / (1 + L)))
      linarith
    · change groupCollision 1 L (max (uniformHeight X) (a - ρ)) ≤ _
      have hs' := le_of_not_ge hsmooth
      rw [max_eq_right hs']
      exact collision_increasing_away hL (hU ▸ hs') hmass
  · rw [hcollision]
    unfold groupCollision
    rw [div_one, hcard]
    ring_nf

theorem flagMixture_probability (zero : X) {w : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    probability (flagMixture zero w) := by
  have hD : (Fintype.card X : ℝ) ≠ 0 := by
    letI : Nonempty X := ⟨zero⟩
    positivity
  refine ⟨?_, ?_⟩
  · intro x
    unfold flagMixture
    apply add_nonneg
    · split <;> linarith
    · exact mul_nonneg (sub_nonneg.mpr hw1) (by unfold uniformHeight; positivity)
  · unfold flagMixture uniformHeight
    rw [sum_add_distrib]
    simp only [sum_ite_eq', mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
    field_simp [hD] <;> ring

theorem flagMixture_full_support (zero : X) {w : ℝ} (hw : 0 ≤ w) (hw1 : w < 1) :
    ∀ x, 0 < flagMixture zero w x := by
  letI : Nonempty X := ⟨zero⟩
  intro x
  unfold flagMixture
  have hp : 0 < (1 - w) * uniformHeight X :=
    mul_pos (sub_pos.mpr hw1) (by unfold uniformHeight; positivity)
  split <;> linarith

/-- The exact variation expenditure of smoothing the majority
construction to uniform, including the tie case. -/
theorem flagMixture_variation (zero : X) {w : ℝ} (hw : 0 ≤ w) :
    totalVariationMass (flagMixture zero w) (fun _ => uniformHeight X) =
      w * (1 - uniformHeight X) := by
  letI : Nonempty X := ⟨zero⟩
  have hD : (Fintype.card X : ℝ) ≠ 0 := by positivity
  have hU : 0 ≤ uniformHeight X := by unfold uniformHeight; positivity
  have hU1 : uniformHeight X ≤ 1 := by
    unfold uniformHeight
    apply (div_le_iff₀ (by positivity : 0 < (Fintype.card X : ℝ))).2
    have : 1 ≤ Fintype.card X := Fintype.card_pos
    exact_mod_cast this
  have term (x : X) : |uniformHeight X - flagMixture zero w x| =
      (if x = zero then w * (1 - uniformHeight X) else w * uniformHeight X) := by
    by_cases hx : x = zero
    · simp only [flagMixture, if_pos hx]
      have hn : uniformHeight X - (w + (1 - w) * uniformHeight X) ≤ 0 := by
        nlinarith only [mul_nonneg hw (sub_nonneg.mpr hU1)]
      rw [abs_of_nonpos hn]
      ring
    · simp only [flagMixture, if_neg hx, zero_add]
      have hn : 0 ≤ uniformHeight X - (1 - w) * uniformHeight X := by
        nlinarith only [mul_nonneg hw hU]
      rw [abs_of_nonneg hn]
      ring
  unfold totalVariationMass
  simp_rw [term]
  have hs := sum_compl_add_sum ({zero} : Finset X)
    (fun x => if x = zero then w * (1 - uniformHeight X) else w * uniformHeight X)
  rw [← hs]
  have hconst :
      (∑ x ∈ ({zero}ᶜ : Finset X),
        if x = zero then w * (1 - uniformHeight X) else w * uniformHeight X) =
        ∑ _x ∈ ({zero}ᶜ : Finset X), w * uniformHeight X := by
    apply sum_congr rfl
    intro x hx
    simp [mem_compl.mp hx]
  rw [hconst, sum_singleton, if_pos rfl, sum_const, nsmul_eq_mul, atom_complement_card]
  rw [Nat.cast_sub (show 1 ≤ Fintype.card X from Fintype.card_pos)]
  unfold uniformHeight
  field_simp [hD] <;> ring

/-- Low-side residue of the majority construction, valid for both
radii. The statement only charges the flag weight of the atom. -/
theorem majority_atom_residue (zero : X) {ε p gap radius : ℝ}
    (hε : 0 ≤ ε) (hp : 1 / 2 + gap ≤ p) (hw : 2 * ε * p ≤ 1)
    (hw0 : 0 ≤ 2 * ε * p) (hr : radius ≤ ε * (1 + gap))
    {q : X → ℝ} (hq : probability q)
    (close : totalVariationMass (flagMixture zero (2 * ε * p)) q ≤ radius) :
    ε * gap ≤ q zero := by
  have h := group_mass_le_variation ({zero} : Finset X)
    (flagMixture_probability zero hw0 hw) hq
  have hbound := h.trans (close.trans hr)
  simp only [groupMass, sum_singleton, flagMixture, if_pos rfl] at hbound
  have hnon : 0 ≤ (1 - 2 * ε * p) * uniformHeight X :=
    mul_nonneg (sub_nonneg.mpr hw) (by unfold uniformHeight; positivity)
  nlinarith only [hbound, hnon, mul_nonneg hε (sub_nonneg.mpr hp)]

end
end SmoothEntropyRelease
