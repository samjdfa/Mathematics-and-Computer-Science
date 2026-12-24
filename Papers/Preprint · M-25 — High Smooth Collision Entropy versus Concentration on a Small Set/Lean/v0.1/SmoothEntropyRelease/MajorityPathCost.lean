import SmoothEntropyRelease.RankBridgeCount
import SmoothEntropyRelease.MajorityPathClosure

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

theorem SignedPaths.natural_width {a w : ℕ} (h : a ≤ 2^w) :
    (SignedPaths.natural a).width ≤ w := by
  change max (binaryCeiling a) 0 ≤ w
  exact max_le (Nat.find_min' _ h) (Nat.zero_le _)

theorem SignedPaths.flip_width (P : SignedPaths) : P.flip.width = P.width := by
  simp [SignedPaths.flip,SignedPaths.width,max_comm]

theorem SignedPaths.sharedPlus_width (P Q : SignedPaths) :
    (P.sharedPlus Q).width ≤ 1+max P.width Q.width := by
  unfold SignedPaths.width SignedPaths.sharedPlus BitCount.sharedEither
  simp only
  omega

theorem SignedPaths.sum_width (n w : ℕ) (f : Fin n → SignedPaths) (h : ∀ i, (f i).width ≤ w) :
    (SignedPaths.sum n f).width ≤ w+n := by
  induction n with
  | zero =>
      exact (SignedPaths.natural_width (show (0 : ℕ) ≤ 2^0 by decide)).trans (Nat.zero_le _)
  | succ n ih =>
      rw [SignedPaths.sum]
      have hu := SignedPaths.sharedPlus_width (f 0) (SignedPaths.sum n fun i => f i.succ)
      have hv := ih (fun i => f i.succ) (fun i => h i.succ)
      have hf := h 0
      omega

theorem SignedPaths.product_width (n w : ℕ) (f : Fin n → SignedPaths)
    (h : ∀ i, (f i).width ≤ w) :
    (SignedPaths.product n f).width ≤ n*(w+1) := by
  induction n with
  | zero => exact SignedPaths.natural_width (show (1 : ℕ) ≤ 2^0 by decide)
  | succ n ih =>
      rw [SignedPaths.product,Nat.succ_mul]
      have hu := SignedPaths.sharedTimes_width (f 0) (SignedPaths.product n fun i => f i.succ)
      have hv := ih (fun i => f i.succ) (fun i => h i.succ)
      have hf := h 0
      omega

theorem SignedPaths.power_width (P : SignedPaths) (r : ℕ) :
    (P.power r).width ≤ r*(P.width+1) :=
  SignedPaths.product_width r P.width _ (fun _ => le_rfl)

theorem shiftedGapPaths_width (P : SignedPaths) : (shiftedGapPaths P).width ≤ P.width+3 := by
  have h2 := SignedPaths.natural_width (show (2 : ℕ) ≤ 2^1 by decide)
  have h1 := SignedPaths.natural_width (show (1 : ℕ) ≤ 2^0 by decide)
  have hh := SignedPaths.sharedTimes_width (SignedPaths.natural 2) P
  have ht := SignedPaths.sharedPlus_width ((SignedPaths.natural 2).sharedTimes P)
    ((SignedPaths.natural 1).flip)
  rw [SignedPaths.flip_width] at ht
  unfold shiftedGapPaths
  omega

theorem signProductPaths_width (b : ℕ) (P : SignedPaths) :
    (signProductPaths b P).width ≤ (b+1)*(2*(P.width+b+2)+1) := by
  unfold signProductPaths
  apply SignedPaths.product_width
  intro j
  have hconst := SignedPaths.natural_width (show 2^j.val ≤ 2^j.val from le_rfl)
  have hplus := SignedPaths.sharedPlus_width P (SignedPaths.natural (2^j.val))
  have hp := SignedPaths.power_width (P.sharedPlus (SignedPaths.natural (2^j.val))) 2
  have hj := j.isLt
  omega

/-- The explicit disjunction construction consumes a polynomial
number of additional nondeterministic bits, even when its signed
products are nested. -/
theorem majorityPaths_width_bound {k : ℕ} (b r w : ℕ) (g : Fin k → SignedPaths)
    (hw : ∀ i, (g i).width ≤ w) :
    let H := (b+1)*(2*(w+b+5)+1)
    let J := r*(H+1)
    (majorityPaths b r g).width ≤ 4+J+k*(J+3) := by
  intro H J
  let z := fun i => shiftedGapPaths (g i)
  let A := fun i => (signProductPaths b (z i)).power r
  let D := fun i => (A i).sharedPlus ((signProductPaths b (z i).flip).power r)
  have hz (i : Fin k) : (z i).width ≤ w+3 :=
    (shiftedGapPaths_width _).trans (Nat.add_le_add_right (hw i) _)
  have haCore (P : SignedPaths) (h : P.width ≤ w+3) :
      ((signProductPaths b P).power r).width ≤ J := by
    have hmain := signProductPaths_width b P
    have hH : (signProductPaths b P).width ≤ H := by
      apply hmain.trans
      dsimp [H]
      gcongr
      omega
    exact (SignedPaths.power_width _ _).trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_right hH 1))
  have ha (i : Fin k) : (A i).width ≤ J := haCore _ (hz i)
  have hd (i : Fin k) : (D i).width ≤ J+1 := by
    have hh := SignedPaths.sharedPlus_width (A i) ((signProductPaths b (z i).flip).power r)
    have hp := haCore (z i).flip (by rw [SignedPaths.flip_width]; exact hz i)
    unfold D
    have h := ha i
    omega
  let G := fun i : Fin k =>
    (A i).sharedTimes (SignedPaths.product k fun j => if j=i then SignedPaths.natural 1 else D j)
  have hg (i : Fin k) : (G i).width ≤ 1+J+k*(J+2) := by
    have hb : (SignedPaths.product k (fun j => if j=i then SignedPaths.natural 1 else D j)).width ≤
        k*(J+2) := by
      apply SignedPaths.product_width k (J+1)
      intro j
      by_cases hij : j=i
      · rw [if_pos hij]
        exact (SignedPaths.natural_width (show (1 : ℕ) ≤ 2^0 by decide)).trans (Nat.zero_le _)
      · rw [if_neg hij]
        exact hd j
    unfold G
    exact (SignedPaths.sharedTimes_width _ _).trans (by have h := ha i; omega)
  have hs := SignedPaths.sum_width k (1+J+k*(J+2)) G hg
  have hD := SignedPaths.product_width k (J+1) D hd
  have htwo := SignedPaths.natural_width (show (2 : ℕ) ≤ 2^1 by decide)
  have hp := SignedPaths.sharedTimes_width (SignedPaths.natural 2) (SignedPaths.sum k G)
  have hfull := SignedPaths.sharedPlus_width
    ((SignedPaths.natural 2).sharedTimes (SignedPaths.sum k G)) (SignedPaths.product k D).flip
  rw [SignedPaths.flip_width] at hfull
  change (((SignedPaths.natural 2).sharedTimes (SignedPaths.sum k G)).sharedPlus
    (SignedPaths.product k D).flip).width ≤ _
  rw [Nat.mul_add k J 3,Nat.mul_add k J 2] at *
  omega

/-- Equalize the positive and negative widths without changing the
integer. One further fair bit implements its strict sign test. -/
def SignedPaths.balance (P : SignedPaths) : SignedPaths :=
  ⟨P.pos.pad (le_max_left _ _),P.neg.pad (le_max_right _ _)⟩

theorem SignedPaths.balance_value (P : SignedPaths) : P.balance.value = P.value := by
  simp [SignedPaths.balance,SignedPaths.value,BitCount.pad_count]

theorem signed_paths_realizes_strict_majority (P : SignedPaths) :
    ∃ C : BitCount, C.width = P.width+1 ∧ (2^P.width < C.count ↔ 0 < P.value) := by
  refine ⟨P.balance.strictMajority,by
    simp [SignedPaths.strictMajority,SignedPaths.balance,BitCount.sharedEither,BitCount.pad,Nat.add_comm],?_⟩
  simpa only [SignedPaths.balance_value] using
    SignedPaths.strictMajority_iff_same_width P.balance (by rfl)

end
end SmoothEntropyRelease
