import SmoothEntropyRelease.EncodedFiberEstimator
import SmoothEntropyRelease.SampledPromiseEndpoints

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

def oracleRationalMass {N m n : ℕ} (answer : List Bool → Bool) (C : GateSampler N m)
    (B fuel : ℕ) (x : BitStrings m) (z : BitStrings (fiberTapeBits N n)) : ℚ :=
  min 1 ((runFiberEstimator answer C x B fuel (fiberTapeEncoding N n z):ℚ)/(2:ℚ)^N)

theorem oracleRationalMass_cast {N m n B fuel : ℕ} (C : GateSampler N m) (hn : 0<n)
    (hf : 8*B+1≤2^fuel) (x : BitStrings m) (z : BitStrings (fiberTapeBits N n)) :
    (oracleRationalMass fiberAnswer C B fuel x z:ℝ)=probabilityEstimate (B := B) C.result hn x z := by
  simp [oracleRationalMass,probabilityEstimate,runFiberEstimator_spec C x B fuel hn hf]

def rationalScore (z : ℚ) := if z≤1 then z else 2-1/z

theorem rationalScore_cast (z : ℚ) : (rationalScore z:ℝ)=sampledScore (z:ℝ) := by
  by_cases h : z≤1
  · simp [rationalScore,sampledScore,h,show (z:ℝ)≤1 by exact_mod_cast h]
  · simp [rationalScore,sampledScore,h,show ¬(z:ℝ)≤1 by exact_mod_cast h]

def rationalEmpirical {k : ℕ} (v : Fin k → ℚ) (ρ u : ℚ) :=
  u*((∑ i, rationalScore (v i/u))/(k:ℚ)-2*ρ)

theorem rationalEmpirical_cast {k : ℕ} (v : Fin k → ℚ) (ρ u : ℚ) :
    (rationalEmpirical v ρ u:ℝ)=empiricalDual (fun i => (v i:ℝ)) (ρ:ℝ) (u:ℝ) := by
  simp [rationalEmpirical,empiricalDual,rationalScore_cast]

def scanDualGrid {k : ℕ} (d m t : ℕ) (ρ : ℚ) (v : Fin k → ℚ) : Bool :=
  (List.range (2*(m+(d.log2+1))+1)).any fun j =>
    let prior := (2/3:ℚ)^(j-1)
    (decide (j=0 ∨ 1/((d:ℚ)*2^m)<prior)) &&
      decide (1/(2:ℚ)^t<rationalEmpirical v ρ ((2/3:ℚ)^j))

theorem scanDualGrid_spec {k d m t : ℕ} (hd : 0<d) (ρ : ℚ) (v : Fin k → ℚ)
    (stop : ∃ j : ℕ, (2/3:ℝ)^j≤1/((d:ℝ)*2^m)) :
    scanDualGrid d m t ρ v=true ↔ ∃ j<gridLength (2/3) _ stop,
      1/(2:ℝ)^t<empiricalDual (fun i => (v i:ℝ)) (ρ:ℝ) ((2/3:ℝ)^j) := by
  let bound := 2*(m+(d.log2+1))+1
  have hL : gridLength (2/3) _ stop≤bound :=
    first_grid_bound (c := 2) (by norm_num) (by norm_num) hd (Nat.lt_two_pow_succ_log2 d).le stop
  have hkeep (j : ℕ) : j<gridLength (2/3) _ stop ↔
      j=0 ∨ 1/((d:ℚ)*2^m)<(2/3:ℚ)^(j-1) := by
    cases j with
    | zero => simp [gridLength]
    | succ j =>
      simp only [gridLength,Nat.succ_lt_succ_iff,Nat.succ_ne_zero,false_or,Nat.succ_sub_one]
      have he : j<Nat.find stop ↔ 1/((d:ℝ)*2^m)<(2/3:ℝ)^j := by
        constructor
        · intro h
          exact lt_of_not_ge (Nat.find_min stop h)
        · intro h
          by_contra! hj
          have hp := pow_le_pow_of_le_one (by norm_num : 0≤(2/3:ℝ)) (by norm_num) hj
          exact (not_le_of_gt h) (hp.trans (Nat.find_spec stop))
      rw [he]
      exact_mod_cast Iff.rfl
  have hcmp (j : ℕ) : 1/(2:ℚ)^t<rationalEmpirical v ρ ((2/3:ℚ)^j) ↔
      1/(2:ℝ)^t<empiricalDual (fun i => (v i:ℝ)) (ρ:ℝ) ((2/3:ℝ)^j) := by
    have h := rationalEmpirical_cast v ρ ((2/3:ℚ)^j)
    push_cast at h
    rw [←h]
    exact_mod_cast Iff.rfl
  simp only [scanDualGrid,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,←hkeep,hcmp]
  constructor
  · rintro ⟨j,_,hj,hv⟩; exact ⟨j,hj,hv⟩
  · rintro ⟨j,hj,hv⟩; exact ⟨j,hj.trans_le hL,hj,hv⟩

def sampledOracleLow {N m n k : ℕ} (answer : List Bool → Bool) (C : GateSampler N m)
    (B fuel d t : ℕ) (mid : ℚ) (s : SampledDecisionTape N (fiberTapeBits N n) k) : Bool :=
  let v := fun i => oracleRationalMass answer C B fuel (C.result (s.1 i)) (s.2 i)
  scanDualGrid d m t mid v

/-- The low decision is an explicit Boolean function of circuit samples,
hash coins and encoded oracle replies. Only the proof refers to real
empirical distribution functions. -/
theorem sampledOracleLow_error {N m c d t : ℕ} (C : GateSampler N m)
    (hc : 0<c) (hcd : c<d) (ht : t<m) (Y : ℚ) (hy : 0≤Y) (hsep : (Y:ℝ)<(c:ℝ)/d)
    {ζ : ℝ} (hz : 0<ζ) (hz' : ζ<1/2) :
    let δ := (c:ℝ)/d-(Y:ℝ)
    let k := separatedOuterDraws δ ζ
    let β := ζ/(2*(k:ℝ))
    let n := fiberRepetitions N β
    let B := fiberSamplingB (δ/4)
    let fuel := (8*B+1).log2+1
    let low := sampledOracleLow (n := n) (k := k) fiberAnswer C B fuel d t ((Y+(c:ℚ)/d)/2)
    let τ := 1/(2:ℝ)^t
    (collisionPromiseHigh (circuitLaw C.result) (Y:ℝ) τ →
      finiteEventMass sampledDecisionLaw (fun s => low s=true)≤ζ) ∧
    (collisionPromiseLow (circuitLaw C.result) ((c:ℝ)/d) τ →
      finiteEventMass sampledDecisionLaw (fun s => low s=false)≤ζ) := by
  intro δ k β n B fuel low τ
  have hd : 0<d := hc.trans hcd
  have hY : (0:ℝ)≤Y := by exact_mod_cast hy
  have hδ : 0<δ := sub_pos.mpr hsep
  have hρ1 : (c:ℝ)/d<1 := (div_lt_one (by exact_mod_cast hd)).mpr (by exact_mod_cast hcd)
  have hλ : δ/4≤1 := by dsimp [δ]; linarith
  obtain ⟨hk,hk'⟩ := separated_outer_tail_budget hδ hz hz'
  obtain ⟨hb,hb',hβ⟩ := sample_confidence_split hk hz hz'
  have hn : 0<n := by dsimp [n,fiberRepetitions]; omega
  have hfu : 8*B+1≤2^fuel := (Nat.lt_two_pow_succ_log2 _).le
  let estimate := probabilityEstimate (B := B) C.result hn
  have hest (x : BitStrings m) : badCoins (uniformLaw _) (circuitLaw C.result x) (1+δ/4)
      (estimate x) ≤ β := by
    rw [←fiberCount_law C.result]
    exact probabilityEstimate_badCoins C.result (by positivity : 0<δ/4) hλ hb hb' x
  have hcDF := (sampled_mass_DKW (k := k) C.result hk hδ).trans hk'
  obtain ⟨L,stop,rfl,high,lowBound⟩ := separated_sampled_decision C.result hk hc hcd ht estimate
    hY hsep hcDF hest
  let event := fun s : SampledDecisionTape N (fiberTapeBits N n) k =>
    ∃ j<gridLength (2/3) _ stop, τ<empiricalDual (fun i => estimate (C.result (s.1 i)) (s.2 i))
      (((Y:ℝ)+(c:ℝ)/d)/2) ((2/3:ℝ)^j)
  have he (s) : low s=true ↔ event s := by
    unfold low sampledOracleLow
    rw [scanDualGrid_spec hd _ _ stop]
    simp [event,estimate,oracleRationalMass_cast C hn hfu,τ]
  constructor
  · intro h
    simp_rw [he]
    exact (high h).trans (by linarith only [hβ])
  · intro h
    have hn' (s) : low s=false ↔ ¬event s := by rw [Bool.eq_false_iff,he]
    simp_rw [hn']
    exact (lowBound h).trans (by linarith only [hβ])

end
end SmoothEntropyRelease
