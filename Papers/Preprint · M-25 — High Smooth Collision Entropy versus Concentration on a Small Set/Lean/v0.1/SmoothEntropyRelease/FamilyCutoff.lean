import SmoothEntropyRelease.MarkedOraclePaths
import SmoothEntropyRelease.DistinguishedOrders
import SmoothEntropyRelease.SharpRankTail

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

/-- Position zero represents the passing lower sentinel; position S+2
represents the failing upper sentinel. P is the test for accepting high. -/
def cutoffReject (S : ℕ) (P : ℕ → Bool) (i : ℕ) : Bool :=
  if i=0 then false else if S+1<i then true else !(P (i-1))

def cutoffPadding (N : ℕ) (P : ℕ → Bool) :=
  (firstTrueSearch (cutoffReject (2^N) P) (N+2) 0 (2^N+2)).1

theorem cutoff_padding_spec (N : ℕ) (P : ℕ → Bool) {h : ℕ} (hh : h≤2^N) :
    ((∀ j ≤ h, P j=true) → h<cutoffPadding N P) ∧
    ((∀ j, h≤j → j≤2^N → P j=false) → cutoffPadding N P≤h) := by
  let S := 2^N
  let reject := cutoffReject S P
  let e := firstTrueSearch reject (N+2) 0 (S+2)
  have hs : 0<S := by unfold S; positivity
  have hw : S+2-0≤2^(N+2) := by rw [pow_add]; change S+2-0≤S*4; omega
  have hb := firstTrueSearch_spec reject (N+2) 0 (S+2)
    (by simp [reject,cutoffReject]) (by simp [reject,cutoffReject]) (by omega) hw
  change 0≤e.1 ∧ e.2≤S+2 ∧ e.2=e.1+1 ∧ reject e.1=false ∧ reject e.2=true at hb
  obtain ⟨_,hu,he,hl,hr⟩ := hb
  change ((_ → h<e.1) ∧ (_ → e.1≤h))
  constructor
  · intro pass
    by_contra! hle
    have hP := pass e.1 hle
    simp [reject,cutoffReject,he,show ¬ S+1<e.1+1 by omega,hP] at hr
  · intro fail
    by_contra! hlt
    have hP := fail (e.1-1) (by omega) (by omega)
    simp [reject,cutoffReject,show e.1≠0 by omega,show ¬ S+1<e.1 by omega,hP] at hl

def familyTrial (D S t : ℕ) (ρ : ℚ) (h : ℕ) : Bool :=
  let b := max (1/(D:ℚ)) ((h:ℚ)/S-ρ)
  decide (b^2+(1-b)^2/((D:ℚ)-1)≤1/(2:ℚ)^t)

theorem familyTrial_spec (D S t : ℕ) (ρ : ℚ) (h : ℕ) :
    familyTrial D S t ρ h=true ↔
      let b := max (1/(D:ℝ)) ((h:ℝ)/S-(ρ:ℝ))
      b^2+(1-b)^2/((D:ℝ)-1)≤1/(2:ℝ)^t := by
  unfold familyTrial
  rw [decide_eq_true_eq]
  exact_mod_cast Iff.rfl

theorem familyTrial_down {D S t : ℕ} (hD : 2≤D) (ρ : ℚ) {i j : ℕ} (hij : i≤j)
    (hj : familyTrial D S t ρ j=true) : familyTrial D S t ρ i=true := by
  let b (h : ℕ) := max (1/(D:ℝ)) ((h:ℝ)/S-(ρ:ℝ))
  have hmono : b i≤b j := max_le_max_left _ (sub_le_sub_right
    (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)) _)
  have hd : (0:ℝ)<D-1 := sub_pos.mpr (by exact_mod_cast (show 1<D by omega))
  have hf (h) : 1/(1+((D:ℝ)-1)) ≤ b h := by
    rw [show 1+((D:ℝ)-1)=(D:ℝ) by ring]
    exact le_max_left _ _
  have h := collision_increasing_away hd (hf i) hmono
  rw [familyTrial_spec] at hj ⊢
  apply le_trans _ hj
  simpa [groupCollision,b] using h

def familyMajority {N m : ℕ} (C : BitStrings N → BitStrings m) (x : BitStrings m) (padding : ℕ) :
    BitCount :=
  if padding≤2^N then (seedMatchPaths C x).invert.sharedEither (BitCount.const N padding)
  else ⟨1+N,fun _ => true⟩

theorem familyMajority_spec {N m : ℕ} (C : BitStrings N → BitStrings m) (x : BitStrings m)
    (padding : ℕ) :
    (familyMajority C x padding).width=1+N ∧
      (2^N < (familyMajority C x padding).count ↔ fiberCount C x < padding) := by
  by_cases h : padding≤2^N
  · rw [familyMajority,if_pos h]
    refine ⟨by simp [BitCount.sharedEither,BitCount.invert,seedMatchPaths,BitCount.const],?_⟩
    rw [BitCount.sharedEither_count,BitCount.const_count h]
    have hv := (seedMatchPaths C x).invert_count
    rw [seedMatchPaths_count] at hv
    change _+fiberCount C x=2^N at hv
    omega
  · rw [familyMajority,if_neg h]
    refine ⟨rfl,?_⟩
    have hcnt : fiberCount C x ≤ 2^N := by
      simpa [BitStrings,Fintype.card_pi,F₂] using
        (card_le_univ ((univ : Finset (BitStrings N)).filter fun s => C s=x))
    have hcount : (⟨1+N,fun _ => true⟩ : BitCount).count = 2^(1+N) := by
      simp [BitCount.count,BitCount.accepting,BitStrings,Fintype.card_pi,F₂]
    rw [hcount,pow_add]
    have hpos : 0<(2:ℕ)^N := by positivity
    constructor <;> intro <;> omega

/-- The same strict-majority extension applies to all oracle outputs.
Agreement with both promise sides uses the actual distinguished-label
law only in the proof, never as a test inside the machine. -/
theorem collision_family_majority {N m t : ℕ} (C : BitStrings N → BitStrings m)
    (x : BitStrings m) (hm : 0<m) (ρY ρN : ℚ) (hy : 0≤ρY) (hyn : ρY≤ρN)
    (hfamily : circuitLaw C=atomLaw x (circuitLaw C x))
    (ha : uniformHeight (BitStrings m)≤circuitLaw C x) :
    let ρ := (ρY+ρN)/2
    let padding := cutoffPadding N (familyTrial (2^m) (2^N) t ρ)
    let machine := familyMajority C x padding
    machine.width=1+N ∧
      (collisionPromiseHigh (circuitLaw C) (ρY:ℝ) (1/(2:ℝ)^t) → 2^N<machine.count) ∧
      (collisionPromiseLow (circuitLaw C) (ρN:ℝ) (1/(2:ℝ)^t) → machine.count≤2^N) := by
  intro ρ padding machine
  let D := 2^m
  let S := 2^N
  let h := fiberCount C x
  let P := familyTrial D S t ρ
  have hD : Fintype.card (BitStrings m)=D := by simp [D,BitStrings,Fintype.card_pi,F₂]
  have hS : Fintype.card (BitStrings N)=S := by simp [S,BitStrings,Fintype.card_pi,F₂]
  have hd : 2≤D := by
    change 2^1≤2^m
    exact pow_le_pow_right₀ (by decide) hm
  have hh : h≤S := by simpa [h,←hS] using card_le_univ ((univ : Finset (BitStrings N)).filter fun s => C s=x)
  have he : (h:ℝ)/S=circuitLaw C x := by simpa [h,hS] using congrFun (fiberCount_law C) x
  have hp := pushLaw_probability C (uniformLaw_probability (BitStrings N))
  have h1 : circuitLaw C x≤1 := (single_le_sum (fun y _ => hp.1 y) (mem_univ x)).trans_eq hp.2
  have hmid : (ρY:ℝ)≤(ρ:ℝ) ∧ (ρ:ℝ)≤(ρN:ℝ) := by
    have hz : (ρY:ℝ)≤(ρN:ℝ) := by exact_mod_cast hyn
    dsimp [ρ]; push_cast; constructor <;> linarith
  have hopt := distinguished_optimizer x (by rwa [hD]) ha h1
    ((show (0:ℝ)≤(ρY:ℝ) by exact_mod_cast hy).trans hmid.1)
  let b := max (uniformHeight (BitStrings m)) (circuitLaw C x-(ρ:ℝ))
  let q := atomLaw x b
  have hmin : IsSmoothMinimum (circuitLaw C) (ρ:ℝ) q := by
    exact Eq.mpr (congrArg (fun p => IsSmoothMinimum p (ρ:ℝ) q) hfamily) hopt.1
  have htest : P h=true ↔ collisionMass q≤1/(2:ℝ)^t := by
    rw [familyTrial_spec,hopt.2]
    simp only [he,uniformHeight,hD]
  have hs := cutoff_padding_spec N P hh
  have hmch := familyMajority_spec C x padding
  refine ⟨hmch.1,?_,?_⟩
  · rintro ⟨a,hpa,htv,hhi⟩
    have hcol := (hmin.2.2.2 a hpa.1 hpa.2 (htv.trans hmid.1)).trans hhi
    have hτ : 0<1/(2:ℝ)^t := by positivity
    have hpass := htest.mpr (hcol.trans (by linarith))
    exact hmch.2.mpr (hs.1 (fun j hj => familyTrial_down hd ρ hj hpass))
  · intro hlo
    have hcol := hlo q ⟨hmin.1,hmin.2.1⟩ (hmin.2.2.1.trans hmid.2)
    have hn : P h≠true := by
      intro hp
      have hle := htest.mp hp
      have hτ : 0<1/(2:ℝ)^t := by positivity
      linarith
    have hpad := hs.2 (fun j hj _ => by
      cases he' : P j
      · rfl
      · exact (hn (familyTrial_down hd ρ hj he')).elim)
    exact le_of_not_gt (fun hlt => (not_lt_of_ge hpad) (hmch.2.mp hlt))

end
end SmoothEntropyRelease
