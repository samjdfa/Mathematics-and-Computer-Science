import SmoothEntropyRelease.CensoredRanks

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

private theorem censored_tensor_ratio {M k : ℕ} (last j : Fin M) (hj : j≤last)
    {c : ℝ} (hc : 0<c) (y : Fin k → Option (Fin j.val)) :
    let q := 1-(j:ℝ)/M
    let μ := pushLaw (censorRank j) (uniformLaw (Fin M))
    let ν := pushLaw (censorRank j) (tiltRankLaw last c)
    tensorLaw ν y = tensorLaw μ y * ((1+c/q)^hiddenCount y/(1+c)^k) := by
  intro q μ ν
  have h (i : Fin k) : ν (y i) = μ (y i) * ((if y i=none then 1+c/q else 1)/(1+c)) :=
    push_tilt_censor last j hj hc _
  simp only [tensorLaw,h,prod_mul_distrib,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [← prod_filter,prod_const]
  rfl

theorem negative_rank_massart {M k : ℕ} (hk : 0<k) {ε : ℝ} (hε : 0<ε) :
    finiteEventMass (tensorLaw (n := k) (uniformLaw (Fin M))) (negativeRankCrossing ε) ≤
      Real.exp (-2*(k:ℝ)*ε^2) := by
  classical
  cases M with
  | zero =>
    simp [negativeRankCrossing,finiteEventMass,(Real.exp_pos _).le]
  | succ m =>
    let M := m+1
    let last := Fin.last m
    let μ := uniformLaw (Fin M)
    have hμ : probability μ := uniformLaw_probability _
    obtain ⟨c,hc,htilt⟩ := exists_rank_likelihood_tilt hε
    let ν := tiltRankLaw last c
    have hν : probability ν := tiltRankLaw_probability last hc
    have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    let K := Real.exp (2*(k:ℝ)*ε^2)
    have hK : 0 < K := Real.exp_pos _
    have per (j : Fin M) :
        finiteEventMass (tensorLaw μ) (rankFirst (k := k) ε j)*K ≤
          finiteEventMass (tensorLaw ν) (rankFirst (k := k) ε j) := by
      let q := 1-(j:ℝ)/M
      have hM : 0<(M:ℝ) := by exact_mod_cast Nat.succ_pos m
      have hq : 0<q := sub_pos.mpr ((div_lt_one hM).mpr (by exact_mod_cast j.isLt))
      let f := censorRank j
      let E := censoredFirst (k := k) ε j
      have trans (p : Fin M → ℝ) :
          finiteEventMass (tensorLaw p) (rankFirst (k := k) ε j) =
            finiteEventMass (tensorLaw (pushLaw f p)) E := by
        rw [← tensor_event_push]
        congr 1
        funext s
        exact propext (rankFirst_censor ε j s).symm
      rw [trans,trans,finiteEventMass,finiteEventMass,sum_mul]
      apply sum_le_sum
      intro y _
      by_cases he : E y
      · rw [if_pos he,if_pos he,censored_tensor_ratio last j (Fin.le_last _) hc y]
        apply mul_le_mul_of_nonneg_left _
          ((tensor_probability (pushLaw_probability _ hμ) k).1 y)
        have hfrac := hiddenCount_fraction y hk
        have hdev : ε < (j:ℝ)/M-censoredCDF y j.val := he.1
        have hy : q+ε ≤ (hiddenCount y:ℝ)/(k:ℝ) := by dsimp [q]; linarith
        have hl := mul_le_mul_of_nonneg_left (htilt q _ hq hy) hk'.le
        have hcancel : (k:ℝ)*((hiddenCount y:ℝ)/(k:ℝ))=hiddenCount y := by field_simp
        have hlog : 2*(k:ℝ)*ε^2 ≤ (hiddenCount y:ℝ)*Real.log (1+c/q) -
            (k:ℝ)*Real.log (1+c) := by
          rw [mul_sub,← mul_assoc,hcancel] at hl
          linarith
        have h := Real.exp_le_exp.mpr hlog
        rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_nat_mul,
          Real.exp_log (by positivity : 0<1+c/q),Real.exp_log (by positivity : 0<1+c)] at h
        exact h
      · simp [he]
    have bound : finiteEventMass (tensorLaw (n := k) μ) (negativeRankCrossing ε)*K ≤ 1 := by
      rw [negative_first_sum,sum_mul]
      apply (sum_le_sum (fun j _ => per j)).trans
      rw [← negative_first_sum]
      calc
        _ ≤ ∑ s : Fin k → Fin M, tensorLaw ν s := by
          apply sum_le_sum
          intro s _
          split
          · rfl
          · exact (tensor_probability hν k).1 _
        _ = 1 := (tensor_probability hν k).2
    have hr := (le_div_iff₀ hK).mpr bound
    rw [show -2*(k:ℝ)*ε^2 = -(2*(k:ℝ)*ε^2) by ring,Real.exp_neg,← one_div]
    exact hr

private theorem upper_reflected_negative {M k : ℕ} (hM : 0<M) (hk : 0<k) {ε : ℝ}
    (hε : 0<ε) (s : Fin k → Fin M) :
    upperRankCrossing ε s → negativeRankCrossing ε (reverseRanks s) := by
  rintro ⟨j,hj,hh⟩
  have hpos : 0 < j := by
    by_contra! hz
    have h₀ : j=0 := by omega
    simp [h₀,rankCDF] at hh
    linarith
  let l : Fin M := ⟨M-j,by omega⟩
  refine ⟨l,?_⟩
  change ε < ((M-j : ℕ):ℝ)/M-rankCDF (reverseRanks s) (M-j)
  rw [rankCDF_reverse hk hj,Nat.cast_sub hj,sub_div,div_self (by exact_mod_cast hM.ne')]
  linarith

theorem upper_rank_massart {M k : ℕ} (hM : 0<M) (hk : 0<k) {ε : ℝ} (hε : 0<ε) :
    finiteEventMass (tensorLaw (n := k) (uniformLaw (Fin M))) (upperRankCrossing ε) ≤
      Real.exp (-2*(k:ℝ)*ε^2) := by
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let r : Fin M ≃ Fin M := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  let μ := tensorLaw (n := k) (uniformLaw (Fin M))
  calc
    _ ≤ finiteEventMass μ (fun s => negativeRankCrossing ε (reverseRanks s)) :=
      sampleEvent_subset _ (tensor_probability (uniformLaw_probability _) k).1
        (upper_reflected_negative hM hk hε)
    _ = finiteEventMass μ (negativeRankCrossing ε) := uniform_tape_transport r k _
    _ ≤ _ := negative_rank_massart hk hε

theorem uniform_rank_DKW {M k : ℕ} (hM : 0<M) (hk : 0<k) {ε : ℝ} (hε : 0<ε) :
    finiteEventMass (tensorLaw (n := k) (uniformLaw (Fin M)))
      (fun s => ∃ j ≤ M, ε < rankCDFError s j) ≤ 2*Real.exp (-2*(k:ℝ)*ε^2) := by
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let μ := tensorLaw (n := k) (uniformLaw (Fin M))
  let E := upperRankCrossing (M := M) (k := k) ε
  let r : Fin M ≃ Fin M := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  have hmass : finiteEventMass μ (fun s => E (reverseRanks s))=finiteEventMass μ E :=
    uniform_tape_transport r k E
  have hu := upper_rank_massart hM hk hε
  calc
    _ ≤ finiteEventMass μ (fun s => E s ∨ E (reverseRanks s)) :=
      sampleEvent_subset _ (tensor_probability (uniformLaw_probability _) k).1
        (fun s => (rank_two_sided_crossing hM hk ε s).mp)
    _ ≤ _ := by
      have hh := sampleEvent_union μ (tensor_probability (uniformLaw_probability _) k).1
        E (fun s => E (reverseRanks s))
      rw [hmass] at hh
      change finiteEventMass μ E ≤ _ at hu
      linarith

theorem sampled_mass_DKW {N m k : ℕ} (C : BitStrings N → BitStrings m) (hk : 0<k)
    {δ : ℝ} (hδ : 0<δ) :
    finiteEventMass (tensorLaw (uniformLaw (BitStrings N))) (massCDFBad (k := k) C δ) ≤
      2*Real.exp (-(k:ℝ)*δ^2/8) := by
  have hu := upper_rank_massart (M := Fintype.card (BitStrings N)) Fintype.card_pos hk
    (show 0<δ/4 by positivity)
  apply (massCDFBad_le_twice_upper C hk δ).trans
  rw [show -(k:ℝ)*δ^2/8 = -2*(k:ℝ)*(δ/4)^2 by ring]
  exact mul_le_mul_of_nonneg_left hu (by norm_num)

end
end SmoothEntropyRelease
