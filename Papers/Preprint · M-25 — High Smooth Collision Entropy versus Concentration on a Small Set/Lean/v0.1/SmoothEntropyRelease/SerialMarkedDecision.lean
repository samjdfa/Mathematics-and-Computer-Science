import SmoothEntropyRelease.BinarySampleDecision
import SmoothEntropyRelease.MajorityPathCost

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

def markLevels (d m : ℕ) :=
  ((range (6*(m+(d.log2+1))+1)).filter fun j =>
    j=0 ∨ 9^(j-1)<d*2^m*8^(j-1)).card

theorem markLevels_eq {d m : ℕ} (hd : 0<d)
    (h : ∃ j : ℕ, (8/9:ℝ)^j ≤ 1/((d:ℝ)*2^m)) :
    markLevels d m=gridLength (8/9) _ h := by
  let L := gridLength (8/9) _ h
  have cap : L≤6*(m+(d.log2+1))+1 := first_grid_bound (by norm_num) (by norm_num)
    hd (Nat.lt_two_pow_succ_log2 d).le h
  have keep (i : ℕ) : i<L ↔ i=0 ∨ 9^(i-1)<d*2^m*8^(i-1) := by
    cases i with
    | zero => simp [L,gridLength]
    | succ j =>
      change j+1<Nat.find h+1 ↔ _
      simp only [Nat.add_lt_add_iff_right,Nat.succ_ne_zero,false_or,Nat.succ_sub_one]
      have he : j<Nat.find h ↔ 1/((d:ℝ)*2^m)<(8/9:ℝ)^j := by
        constructor
        · intro hj; exact lt_of_not_ge (Nat.find_min h hj)
        · intro hh
          by_contra! hk
          have hl := pow_le_pow_of_le_one (by norm_num : 0≤(8/9:ℝ)) (by norm_num) hk
          exact hh.not_ge (hl.trans (Nat.find_spec h))
      rw [he,div_pow,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
      have hh : (8:ℝ)^j*((d:ℝ)*2^m)=(d:ℝ)*2^m*8^j := by ring
      rw [hh]; exact_mod_cast Iff.rfl
  have he : ((range (6*(m+(d.log2+1))+1)).filter fun j =>
      j=0 ∨ 9^(j-1)<d*2^m*8^(j-1))=range L := by
    ext j; simp only [mem_filter,mem_range,←keep]; omega
  rw [markLevels,he,card_range]

def markRepeats (N m : ℕ) := integerRepeats N (64*(2^m)^2)

noncomputable section

def serialMark {N m : ℕ} (oracle : List Bool → Bool) (C : GateSampler N m) (j : ℕ)
    (x : BitStrings m) (z : BitStrings (fiberTapeBits N (markRepeats N m))) : Bool :=
  let v := (estimatorTranscript (oracle ∘ toSATBits) C x 8192 17 (fiberTapeEncoding _ _ z)).1
  decide (8^(j+1)*2^N ≤ min v (2^N)*9^(j+1))

theorem serialMark_spec {N m : ℕ} (C : GateSampler N m) (j : ℕ) (x : BitStrings m)
    (z : BitStrings (fiberTapeBits N (markRepeats N m))) :
    let hn : 0<markRepeats N m := by dsimp [markRepeats,integerRepeats]; omega
    serialMark satAnswer C j x z=true ↔ (8/9:ℝ)^j/(9/8)≤probabilityEstimate (B := 8192) C.result hn x z := by
  intro hn
  let v := truncatedFiberEstimate (B := 8192) (labeledFiber C.result x) hn (fiberTapeEncoding _ _ z)
  have ho : satAnswer ∘ toSATBits=askSAT := by rw [askSAT_eq]; exact funext satAnswer_toSATBits
  simp only [serialMark,ho,estimatorTranscript_sat C x hn (by decide : 8*8192+1≤2^17),decide_eq_true_eq]
  change 8^(j+1)*2^N ≤ min v (2^N)*9^(j+1) ↔
    (8/9:ℝ)^j/(9/8) ≤ min 1 ((v:ℝ)/2^N)
  have hm : min 1 ((v:ℝ)/2^N)=((min v (2^N):ℕ):ℝ)/2^N := by
    by_cases h : v≤2^N
    · have hl : (v:ℝ)/2^N≤1 := (div_le_one (by positivity)).mpr (by exact_mod_cast h)
      simp [min_eq_right hl,min_eq_left h]
    · have hl : 1≤(v:ℝ)/2^N := (one_le_div (by positivity)).mpr (by exact_mod_cast (le_of_not_ge h))
      simp [min_eq_left hl,min_eq_right (le_of_not_ge h)]
  rw [hm,show (8/9:ℝ)^j/(9/8)=(8/9:ℝ)^(j+1) by rw [pow_succ]; ring,div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

def markedBranches {N m : ℕ} (oracle : List Bool → Bool) (C : GateSampler N m) (c d t : ℕ)
    (i : Fin (markLevels d m)) :=
  oracleMarkedPaths C.result (serialMark oracle C i.val) (8^i.val) (9^i.val) c d t

def serialLowPaths {N m : ℕ} (oracle : List Bool → Bool) (C : GateSampler N m) (c d t : ℕ) :=
  let g := markedBranches oracle C c d t
  let w := univ.sup fun i => (g i).width
  majorityPaths (w+2) ((4*markLevels d m).log2+1) g

theorem serialLowPaths_decides {N m c d t : ℕ} (C : GateSampler N m)
    (hc : 0<c) (hcd : c<d) (ht : t<m) :
    let P := serialLowPaths satAnswer C c d t
    let τ := 1/(2:ℝ)^t
    let ρ := (c:ℝ)/d
    (collisionPromiseLow (circuitLaw C.result) ρ τ → 0<P.value) ∧
    (collisionPromiseHigh (circuitLaw C.result) ρ τ → P.value≤0) := by
  intro P τ ρ
  let n := markRepeats N m
  have hn : 0<n := by dsimp [n,markRepeats,integerRepeats]; omega
  have hodd : n%2=1 := by dsimp [n,markRepeats,integerRepeats]; omega
  let est := probabilityEstimate (B := 8192) C.result hn
  let μ := uniformLaw (BitStrings (fiberTapeBits N n))
  let p := circuitLaw C.result
  have hd := hc.trans hcd
  have hρ : 0<ρ := div_pos (by exact_mod_cast hc) (by exact_mod_cast hd)
  have hp : probability p := pushLaw_probability _ (uniformLaw_probability _)
  have hcard : Fintype.card (BitStrings m)=2^m := by simp [BitStrings,Fintype.card_pi]
  have hb (x) : badCoins μ (p x) (9/8) (est x)≤1/(64*(Fintype.card (BitStrings m):ℝ)^2) := by
    have h := probabilityEstimate_tail C.result hn hodd (by decide : 0<8192)
      (by norm_num : (0:ℝ)<1/8) (by norm_num) (by norm_num) x
    rw [show (fiberCount C.result x:ℝ)/Fintype.card (BitStrings N)=p x from
      congrFun (fiberCount_law C.result) x] at h
    norm_num at h
    apply h.trans
    simpa [hcard,n,markRepeats] using integerRepeats_tail N (64*(2^m)^2) (by positivity)
  have hcap : 1/(Fintype.card (BitStrings m):ℝ)≤τ/2 := by
    rw [hcard]; push_cast
    have ht' : t+1≤m := ht
    change 1/(2:ℝ)^m≤1/(2:ℝ)^t/2
    rw [div_div,←pow_succ]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ht')
  obtain ⟨q,hq⟩ := collision_optimizer_exists p hp hρ
  obtain ⟨L,_,⟨stop,hL⟩,high,low⟩ :=
    marked_grid_decision_exact p q hp.1 hp.2 μ est (uniformLaw_probability _).1
      (uniformLaw_probability _).2 hcard hc hcd (Nat.lt_two_pow_succ_log2 d).le
      (by dsimp [τ]; positivity) hcap hq hb
  have hsize : markLevels d m=L := (markLevels_eq hd stop).trans hL.symm
  let g := markedBranches satAnswer C c d t
  let w := univ.sup fun i => (g i).width
  have hpos : 0<markLevels d m := by rw [markLevels_eq hd stop]; exact Nat.succ_pos _
  have htst := (majorityPaths_correct hpos (w+2) _ g
    (majority_signed_path_bound g (fun i => le_sup (mem_univ i))) (Nat.lt_two_pow_succ_log2 _).le).1
  have mark (i : Fin (markLevels d m)) :
      0<(g i).value ↔ τ<oracleDual p ρ ((8/9:ℝ)^i.val) (9/8) μ est := by
    have he : serialMark satAnswer C i.val=(fun x z => decide (((8:ℝ)^i.val/(9:ℝ)^i.val)/(9/8)≤est x z)) := by
      funext x z
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,serialMark_spec,est,div_pow]
    have hh := marked_path_strict_sign C.result est (8^i.val) (9^i.val) c d t (by positivity) hd
    dsimp only at hh
    rw [fiberCount_law] at hh
    change 0<(oracleMarkedPaths C.result (serialMark satAnswer C i.val) _ _ c d t).value ↔ _
    rw [he]
    simpa [τ,p,ρ,μ,div_pow] using hh
  change (collisionPromiseLow p ρ τ → 0<(majorityPaths (w+2) _ g).value) ∧
    (collisionPromiseHigh p ρ τ → (majorityPaths (w+2) _ g).value≤0)
  constructor
  · intro hl
    obtain ⟨i,hi,hs⟩ := low (hl q ⟨hq.1,hq.2.1⟩ hq.2.2.1)
    exact htst.mpr ⟨⟨i,hsize.symm ▸ hi⟩,(mark _).mpr hs⟩
  · rintro ⟨v,hv,htv,hm⟩
    have hh := high ((hq.2.2.2 v hv.1 hv.2 htv).trans hm)
    apply le_of_not_gt
    intro h
    obtain ⟨i,hi⟩ := htst.mp h
    exact (hh i.val (hsize ▸ i.isLt)).not_gt ((mark i).mp hi)

theorem serial_strict_majority {N m c d t : ℕ} (C : GateSampler N m) (hc : 0<c)
    (hcd : c<d) (ht : t<m) :
    let P := serialLowPaths satAnswer C c d t
    let K := P.balance.strictMajority
    let τ := 1/(2:ℝ)^t
    let ρ := (c:ℝ)/d
    (collisionPromiseLow (circuitLaw C.result) ρ τ → 2^P.width<K.count) ∧
    (collisionPromiseHigh (circuitLaw C.result) ρ τ → K.count≤2^P.width) := by
  intro P K τ ρ
  obtain ⟨lo,hi⟩ := serialLowPaths_decides C hc hcd ht
  have h : 2^P.width<K.count ↔ 0<P.value := by
    simpa only [SignedPaths.balance_value] using SignedPaths.strictMajority_iff_same_width P.balance rfl
  exact ⟨fun hl => h.mpr (lo hl),fun hh => le_of_not_gt (fun hk => (hi hh).not_gt (h.mp hk))⟩

end
end SmoothEntropyRelease
