import SmoothEntropyRelease.SerialMarkedDecision

namespace SmoothEntropyRelease

open scoped Classical

noncomputable section

def pairMatch {N m : ℕ} (C : GateSampler N m) : BitCount :=
  ⟨N+N,fun u => let s := splitPath N N u; decide (C.result s.1=C.result s.2)⟩

theorem pairMatch_count {N m : ℕ} (C : GateSampler N m) :
    (pairMatch C).count=Fintype.card (CollisionPaths C.result) := by
  let E := splitPath N N
  let f : (pairMatch C).accepting ≃ CollisionPaths C.result :=
    E.subtypeEquiv (by intro x; simp [BitCount.accepting,pairMatch,E])
  exact Fintype.card_congr f

def zeroRadiusGap {N m : ℕ} (C : GateSampler N m) (t : ℕ) : SignedPaths :=
  ⟨(BitCount.const t (2^t)).both (pairMatch C),BitCount.const (N+N) (2^(N+N))⟩

theorem zeroRadiusGap_sign {N m : ℕ} (C : GateSampler N m) (t : ℕ) :
    0<(zeroRadiusGap C t).value ↔ 1/(2:ℝ)^t<collisionMass (circuitLaw C.result) := by
  have hp := pushLaw_probability C.result (uniformLaw_probability _)
  have hm := smooth_minimum_zero (circuitLaw C.result) hp.1 hp.2
  rw [←fiberCount_law] at hm
  have h := radius_zero_pair_test C.result t _ hm
  rw [fiberCount_law] at h
  rw [h]
  simp only [SignedPaths.value,zeroRadiusGap,BitCount.both_count,BitCount.const_count le_rfl,pairMatch_count,
    BitStrings,Fintype.card_pi,Fintype.card_fin,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hc : Fintype.card F₂=2 := by decide
  simp only [hc,pow_add,pow_two,sub_pos]
  exact_mod_cast Iff.rfl

def endpointPaths {N m : ℕ} (oracle : List Bool → Bool) (C : GateSampler N m) (c d t : ℕ) :
    SignedPaths :=
  if t=m then SignedPaths.natural 1 else if c=d then SignedPaths.natural 0
  else if c=0 then zeroRadiusGap C t else serialLowPaths oracle C c d t

theorem endpointPaths_sign {N m c d t : ℕ} (C : GateSampler N m) (hd : 0<d) (hcd : c≤d) (ht : t≤m) :
    let P := endpointPaths satAnswer C c d t
    let p := circuitLaw C.result
    let ρ := (c:ℝ)/d
    let τ := 1/(2:ℝ)^t
    (collisionPromiseLow p ρ τ → 0<P.value) ∧ (collisionPromiseHigh p ρ τ → P.value≤0) := by
  intro P p ρ τ
  have hp : probability p := pushLaw_probability C.result (uniformLaw_probability _)
  have hcard : Fintype.card (BitStrings m)=2^m := by simp [BitStrings,Fintype.card_pi]
  have hτ : 0<τ := by dsimp [τ]; positivity
  by_cases htm : t=m
  · have hz : ¬collisionPromiseHigh p ρ τ := by
      rintro ⟨q,hq,_,hc⟩
      exact final_threshold_high_impossible hcard q hq (by simpa [τ,htm] using hc)
    simp [P,endpointPaths,htm,hz,SignedPaths.natural_value]
  have ht' := lt_of_le_of_ne ht htm
  by_cases he : c=d
  · have hr : ρ=1 := by dsimp [ρ]; rw [he]; exact div_self (by exact_mod_cast hd.ne')
    have hz : ¬collisionPromiseLow p ρ τ := by
      rintro h
      obtain ⟨q,hq,hv,hcoll⟩ := radius_one_high ht' hcard p hp
      have hh := h q hq (hr ▸ hv)
      change collisionMass q≤τ/2 at hcoll
      linarith
    simp [P,endpointPaths,htm,he,hz,SignedPaths.natural_value]
  by_cases hzero : c=0
  · have hr : ρ=0 := by simp [ρ,hzero]
    have hP : P=zeroRadiusGap C t := by simp [P,endpointPaths,htm,he,hzero]
    rw [hP,hr]
    constructor
    · intro h
      apply (zeroRadiusGap_sign C t).mpr
      have hh := h p hp (by simp [totalVariationMass])
      change τ<collisionMass p
      linarith
    · rintro ⟨q,hq,hv,hcoll⟩
      have hh := eq_of_variation_le_zero hv
      apply le_of_not_gt
      intro h
      have hs := (zeroRadiusGap_sign C t).mp h
      change τ<collisionMass p at hs
      rw [hh] at hcoll
      linarith
  · simpa only [P,endpointPaths,if_neg htm,if_neg he,if_neg hzero,p,τ,ρ] using
      serialLowPaths_decides C (Nat.pos_of_ne_zero hzero) (lt_of_le_of_ne hcd he) ht'

/-- One strict-majority procedure for the full promised ordering of
radii. HIGH is the accepting side, including ties in the low gap. -/
def serialHighPaths {N m : ℕ} (C : GateSampler N m) (c d t : ℕ) :=
  (SignedPaths.natural 1).sharedPlus (endpointPaths satAnswer C c d t).flip

theorem serial_high_decision {N m c d t : ℕ} (C : GateSampler N m)
    (hd : 0<d) (hcd : c≤d) (ht : t≤m) {lowRadius : ℝ} (hr : (c:ℝ)/d≤lowRadius) :
    let P := serialHighPaths C c d t
    let K := P.balance.strictMajority
    let τ := 1/(2:ℝ)^t
    (collisionPromiseHigh (circuitLaw C.result) ((c:ℝ)/d) τ → 2^P.width<K.count) ∧
    (collisionPromiseLow (circuitLaw C.result) lowRadius τ → K.count≤2^P.width) := by
  intro P K τ
  obtain ⟨lo,hi⟩ := endpointPaths_sign C hd hcd ht
  have hsign : 2^P.width<K.count ↔ 0<P.value := by
    simpa only [SignedPaths.balance_value] using SignedPaths.strictMajority_iff_same_width P.balance rfl
  have hv : P.value=1-(endpointPaths satAnswer C c d t).value := by
    simp [P,serialHighPaths,SignedPaths.sharedPlus_value,SignedPaths.flip_value,
      SignedPaths.natural_value,sub_eq_add_neg]
  constructor
  · intro h
    apply hsign.mpr
    rw [hv]
    have := hi h
    omega
  · intro h
    have hh := lo (fun q hq hv => h q hq (hv.trans hr))
    apply le_of_not_gt
    intro hbad
    have hh' := hsign.mp hbad
    omega

end
end SmoothEntropyRelease
