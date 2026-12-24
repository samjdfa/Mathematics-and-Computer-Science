import P1_PrescribedSubsets.Proofs.OrbitReplay

namespace BasisExchange.P1.BinaryTypes.FiveTrades

open Finset

private def labelDigits : Labels ≃ Fin 15 × Fin 15 where
  toFun a := (labelLeft a,labelRight a)
  invFun p := ⟨15*p.1.val+p.2.val,by have := p.1.isLt; have := p.2.isLt; omega⟩
  left_inv a := by apply Fin.ext; simp [labelLeft,labelRight]; omega
  right_inv p := by
    apply Prod.ext <;> apply Fin.ext <;> simp [labelLeft,labelRight]
    · have := p.2.isLt
      omega
    · have := p.2.isLt
      omega

private def wordPermuteNat (σ : Equiv.Perm (Fin 4)) (s : Fin 15) : ℕ :=
  ∑ j : Fin 4, if (s.val+1).testBit (σ.symm j).val then 2^j.val else 0

private theorem wordPermuteNat_range :
    ∀ σ s, 0 < wordPermuteNat σ s ∧ wordPermuteNat σ s ≤ 15 := by decide +kernel

private def wordPermute (σ : Equiv.Perm (Fin 4)) (s : Fin 15) : Fin 15 :=
  ⟨wordPermuteNat σ s-1,by have := (wordPermuteNat_range σ s).2; omega⟩

private theorem wordPermute_apply :
    ∀ σ s j, word4 (wordPermute σ s) j = word4 s (σ.symm j) := by decide +kernel

private def wordPermutation (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 15) where
  toFun := wordPermute σ
  invFun := wordPermute σ.symm
  left_inv s := word4_injective (funext fun j => by simp [wordPermute_apply])
  right_inv s := word4_injective (funext fun j => by simp [wordPermute_apply])

private def coordinatePermutation (σ : Equiv.Perm (Fin 4)) : Equiv.Perm CoordinateSet :=
  (canonicalCoordinates.symm.trans σ).trans canonicalCoordinates

private abbrev Relabeling := Equiv.Perm (Fin 4) × Bool

private def residueAction (g : Relabeling) : Equiv.Perm (Fin 15 × Fin 15) :=
  let a := (wordPermutation g.1).prodCongr (wordPermutation g.1)
  if g.2 then a.trans (Equiv.prodComm _ _) else a

private def labelAction (g : Relabeling) : Equiv.Perm Labels :=
  (labelDigits.trans (residueAction g)).trans labelDigits.symm

private def relabelingSymmetry (g : Relabeling) : PoolSymmetry CoordinateSet :=
  let a := permutationPoolSymmetry (coordinatePermutation g.1)
  if g.2 then a.trans swappingPoolSymmetry else a

private theorem coordinatePermutation_read (σ : Equiv.Perm (Fin 4)) (j : CoordinateSet) :
    canonicalCoordinates.symm ((coordinatePermutation σ).symm j) =
      σ.symm (canonicalCoordinates.symm j) := by simp [coordinatePermutation]

private theorem labelAction_spec (g : Relabeling) (p : Labels) :
    decodeLabel (labelAction g p) = (relabelingSymmetry g).pairs (decodeLabel p) := by
  have h (σ : Equiv.Perm (Fin 4)) (s : Fin 15) (j : CoordinateSet) :
      word4 (wordPermutation σ s) (canonicalCoordinates.symm j) =
        word4 s (canonicalCoordinates.symm ((coordinatePermutation σ).symm j)) := by
    change word4 (wordPermute σ s) (canonicalCoordinates.symm j) = _
    rw [wordPermute_apply,coordinatePermutation_read]
  have hD (g : Relabeling) :
      labelDigits (labelAction g p) = residueAction g (labelDigits p) :=
    labelDigits.apply_symm_apply _
  rcases g with ⟨σ,b⟩
  have heq := hD (σ,b)
  cases b <;> apply Prod.ext <;> funext j
  all_goals
    change word4 _ (canonicalCoordinates.symm j) = _
    first | rw [show labelLeft (labelAction _ p) = _ from congrArg Prod.fst heq]
          | rw [show labelRight (labelAction _ p) = _ from congrArg Prod.snd heq]
    simpa [residueAction,labelDigits,relabelingSymmetry,PoolSymmetry.trans,permutationPoolSymmetry,
      swappingPoolSymmetry,permutePair,Function.comp_apply] using h σ _ j

private def pairIndex : Labels × Labels ≃ Fin (225*225) where
  toFun p := ⟨p.1.val*225+p.2.val,by
    have := p.1.isLt
    have := p.2.isLt
    omega⟩
  invFun i := (⟨i.val/225,by have := i.isLt; omega⟩,⟨i.val%225,by omega⟩)
  left_inv p := by apply Prod.ext <;> apply Fin.ext <;> simp <;> (have := p.2.isLt; omega)
  right_inv i := by apply Fin.ext; simp; omega

private def transformedKey (a b : Labels) (g : Relabeling) : Fin (225*225) :=
  pairIndex (labelAction g a,labelAction g b)

private def lowestAction (a b : Labels) : Relabeling :=
  (Finset.univ : Finset Relabeling).toList.foldl
    (fun g h => if transformedKey a b h < transformedKey a b g then h else g)
    (Equiv.refl _,false)

private def actionTable : Labels → Labels → Relabeling :=
  memoRows fun a => memoRows (lowestAction a)

private def chosenKey (a b : Labels) : Fin (225*225) :=
  transformedKey a b (actionTable a b)

private def representativeKeys : List (Fin (225*225)) :=
  ((Finset.univ : Finset (Labels × Labels)).image (fun p => chosenKey p.1 p.2)).toList

private theorem chosenKey_mem (a b : Labels) : chosenKey a b ∈ representativeKeys := by
  exact Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨(a,b),Finset.mem_univ _,rfl⟩)

private def memberIndex {T : Type} [DecidableEq T] (t : T) :
    (S : List T) → t ∈ S → Fin S.length
  | [], h => False.elim (by simpa using h)
  | x::S, h =>
    if he : t = x then ⟨0,by simp⟩
    else (memberIndex t S ((List.mem_cons.mp h).resolve_left he)).succ

private theorem memberIndex_get {T : Type} [DecidableEq T] (t : T) (S : List T)
    (h : t ∈ S) : S.get (memberIndex t S h) = t := by
  induction S with
  | nil => simp at h
  | cons x S ih =>
    by_cases he : t = x
    · simp [memberIndex,he]
    · simpa [memberIndex,he] using ih ((List.mem_cons.mp h).resolve_left he)

private def normalIndex (a b : Labels) : Fin representativeKeys.length :=
  memberIndex (chosenKey a b) representativeKeys (chosenKey_mem a b)

private theorem lookup_normal (a b : Labels) :
    pairIndex.symm (representativeKeys.get (normalIndex a b)) =
      (labelAction (actionTable a b) a,labelAction (actionTable a b) b) := by
  rw [normalIndex,memberIndex_get,chosenKey,transformedKey,pairIndex.symm_apply_apply]

/-- Coordinate relabeling and pair interchange share every third-label
row whose first two labels lie in the same ordered-pair orbit. -/
def concretePrefixOrbits : PrefixOrbits decodeLabel representativeKeys.length where
  representative i := pairIndex.symm (representativeKeys.get i)
  index := normalIndex
  action a b := labelAction (actionTable a b)
  symmetry a b := relabelingSymmetry (actionTable a b)
  acts a b d := labelAction_spec (actionTable a b) d
  first a b := (congrArg Prod.fst (lookup_normal a b)).symm
  second a b := (congrArg Prod.snd (lookup_normal a b)).symm

end BasisExchange.P1.BinaryTypes.FiveTrades
