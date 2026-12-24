import SmoothEntropyRelease.DecisionEndpoints
import SmoothEntropyRelease.RankCDFExtrema

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

def BitCount.guard (P : BitCount) (b : Bool) : BitCount :=
  ⟨P.width,fun x => b && P.test x⟩

theorem BitCount.guard_count (P : BitCount) (b : Bool) :
    (P.guard b).count = if b then P.count else 0 := by
  cases b
  · simp [BitCount.guard,BitCount.count,BitCount.accepting,Fintype.card_subtype]
  · rfl

def BitCount.indexed {a : ℕ} (w : ℕ) (f : BitStrings a → BitCount)
    (hw : ∀ x, (f x).width = w) : BitCount :=
  ⟨a+w, fun z =>
    let p := splitPath a w z
    (f p.1).test (fun i => p.2 (i.cast (hw p.1)))⟩

theorem BitCount.indexed_count {a : ℕ} (w : ℕ) (f : BitStrings a → BitCount)
    (hw : ∀ x, (f x).width = w) :
    (BitCount.indexed w f hw).count = ∑ x, (f x).count := by
  let e := splitPath a w
  let E : (BitCount.indexed w f hw).accepting ≃ Σ x : BitStrings a, (f x).accepting :=
    { toFun := fun z => ⟨(e z.val).1,⟨fun i => (e z.val).2 (i.cast (hw (e z.val).1)),z.property⟩⟩
      invFun := fun z =>
        ⟨e.symm (z.1,fun i => z.2.val (i.cast (hw z.1).symm)),by
          change (f (e (e.symm (z.1,fun i => z.2.val (i.cast (hw z.1).symm)))).1).test _ = true
          rw [e.apply_symm_apply]
          exact z.2.property⟩
      left_inv := by
        intro z
        apply Subtype.ext
        exact e.symm_apply_apply z.val
      right_inv := by rintro ⟨x,z⟩; simp }
  rw [BitCount.count,Fintype.card_congr E,Fintype.card_sigma]
  rfl

def seedMatchPaths {N m : ℕ} (C : BitStrings N → BitStrings m) (x : BitStrings m) : BitCount :=
  ⟨N, fun z => decide (C z = x)⟩

theorem seedMatchPaths_count {N m : ℕ} (C : BitStrings N → BitStrings m) (x : BitStrings m) :
    (seedMatchPaths C x).count = fiberCount C x := by
  simp [seedMatchPaths,BitCount.count,BitCount.accepting,Fintype.card_subtype,fiberCount]

def BitCount.multiplicity (a : ℕ) : BitCount := BitCount.const (binaryCeiling a) a

theorem BitCount.multiplicity_count (a : ℕ) : (BitCount.multiplicity a).count = a :=
  BitCount.const_count (Nat.find_spec _)

def oracleMarkedPaths {N m z : ℕ} (C : BitStrings N → BitStrings m)
    (M : BitStrings m → BitStrings z → Bool) (a b c d t : ℕ) : SignedPaths :=
  let S := 2^N
  let R := 2^z
  let L₀ := oracleCoeff0 b d t
  let L₁ := oracleCoeff1 a b d t S
  let L₂ := oracleCoeff2 a d t S
  let K := oracleConstant a b c t R S d
  let ix := splitPath m z
  let P₀ := BitCount.indexed (N+N+binaryCeiling L₀) (fun u =>
    (((seedMatchPaths C (ix u).1).both (seedMatchPaths C (ix u).1)).both
      (BitCount.multiplicity L₀)).guard (!(M (ix u).1 (ix u).2))) (fun _ => rfl)
  let P₁ := BitCount.indexed (N+binaryCeiling L₁) (fun u =>
    ((seedMatchPaths C (ix u).1).both (BitCount.multiplicity L₁)).guard
      (M (ix u).1 (ix u).2)) (fun _ => rfl)
  let P₂ := BitCount.indexed (binaryCeiling L₂) (fun u =>
    (BitCount.multiplicity L₂).guard (M (ix u).1 (ix u).2)) (fun _ => rfl)
  ⟨P₀.sharedEither P₁,P₂.sharedEither (BitCount.multiplicity K)⟩

theorem oracleMarkedPaths_value {N m z : ℕ} (C : BitStrings N → BitStrings m)
    (M : BitStrings m → BitStrings z → Bool) (a b c d t : ℕ) :
    (oracleMarkedPaths C M a b c d t).value = oracleIntegerGap C M a b c d t := by
  let e := splitPath m z
  have hsum (f : BitStrings m → BitStrings z → ℕ) :
      (∑ x : BitStrings (m+z), f (e x).1 (e x).2) = ∑ x, ∑ y, f x y := by
    rw [← Fintype.sum_prod_type]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hSeed : Fintype.card (BitStrings N) = 2^N := by simp [BitStrings,Fintype.card_pi]
  have hCoins : Fintype.card (BitStrings z) = 2^z := by simp [BitStrings,Fintype.card_pi]
  unfold oracleMarkedPaths SignedPaths.value oracleIntegerGap
  simp only [BitCount.sharedEither_count,BitCount.indexed_count,BitCount.guard_count,
    BitCount.both_count,seedMatchPaths_count,BitCount.multiplicity_count,hSeed,hCoins]
  rw [hsum,hsum,hsum]
  push_cast [apply_ite]
  rw [← sub_sub_eq_sub_add,← sum_add_distrib,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  cases hy : M x y <;> simp [hy] <;> ring

theorem marked_path_strict_sign {N m z : ℕ} (C : BitStrings N → BitStrings m)
    (estimate : BitStrings m → BitStrings z → ℝ) (a b c d t : ℕ)
    (hb : 0 < b) (hd : 0 < d) :
    let M := fun x z => decide (((a : ℝ)/b)/(9/8) ≤ estimate x z)
    0 < (oracleMarkedPaths C M a b c d t).value ↔
      1/(2 : ℝ)^t < oracleDual
        (fun x => (fiberCount C x : ℝ)/Fintype.card (BitStrings N))
        ((c : ℝ)/d) ((a : ℝ)/b) (9/8) (uniformLaw (BitStrings z)) estimate := by
  intro M
  rw [oracleMarkedPaths_value,oracle_dual_expansion]
  exact oracle_integer_gap_sign C M _ _ _ _ _ hb hd

/-- The entire rational-height grid uses the exact marked path tests.
Both the existential low decision and its complement are strict
majority signs of concrete finite bit-path computations. -/
theorem marked_grid_path_signs {N m z : ℕ} (C : BitStrings N → BitStrings m)
    (estimate : BitStrings m → BitStrings z → ℝ) (L c d t : ℕ) (hL : 0 < L) (hd : 0 < d) :
    let p (x : BitStrings m) := (fiberCount C x : ℝ)/Fintype.card (BitStrings N)
    let g (i : Fin L) := oracleMarkedPaths C
      (fun x z => decide (((8/9 : ℝ)^i.val)/(9/8) ≤ estimate x z))
      (8^i.val) (9^i.val) c d t
    ∃ A B : SignedPaths,
      (0 < A.value ↔ ∃ i : Fin L, 1/(2 : ℝ)^t <
        oracleDual p ((c : ℝ)/d) ((8/9 : ℝ)^i.val) (9/8) (uniformLaw (BitStrings z)) estimate) ∧
      (0 < B.value ↔ ∀ i : Fin L, oracleDual p ((c : ℝ)/d) ((8/9 : ℝ)^i.val) (9/8)
        (uniformLaw (BitStrings z)) estimate ≤ 1/(2 : ℝ)^t) := by
  intro p g
  let w := (univ : Finset (Fin L)).sup fun i => (g i).width
  let r := binaryCeiling (4*L)
  let A := majorityPaths (w+2) r g
  have hw (i : Fin L) : (g i).width ≤ w := le_sup (mem_univ i)
  have hr : 4*L ≤ 2^r := Nat.find_spec _
  obtain ⟨hA,hB⟩ := majorityPaths_correct hL (w+2) r g
    (majority_signed_path_bound g hw) hr
  have hsign (i : Fin L) :
      0 < (g i).value ↔ 1/(2 : ℝ)^t <
        oracleDual p ((c : ℝ)/d) ((8/9 : ℝ)^i.val) (9/8)
          (uniformLaw (BitStrings z)) estimate := by
    have he : (((8^i.val : ℕ) : ℝ) / ((9^i.val : ℕ) : ℝ)) = (8/9 : ℝ)^i.val := by
      push_cast
      rw [div_pow]
    simpa [g,p,he] using marked_path_strict_sign C estimate (8^i.val) (9^i.val) c d t
      (by positivity) hd
  refine ⟨A,(SignedPaths.natural 1).sharedPlus A.flip,?_ ,?_⟩
  · exact hA.trans (exists_congr hsign)
  · exact hB.trans (forall_congr' fun i => by linarith only [hsign i])

end
end SmoothEntropyRelease
