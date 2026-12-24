import RB_RandomBases.Proofs.ConcreteAlgorithm

namespace BasisExchange.RB

open Fintype
open scoped BigOperators
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}

abbrev EncodedBasis (K : Type) [Field K] (n : ℕ) := OrderedBasis K (Rows (Fin n) K) n

def basisColumns (X : EncodedBasis K n) : Matrix (Fin n) (Fin n) K :=
  fun i j => X.vector j i

def matrixProductArray (P Q : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  let data := Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n => (P*Q) i j
  fun i j => data[i.val]'(by simp [data,i.isLt])[j.val]'(by simp [data,j.isLt])

theorem matrixProductArray_eq (P Q : Matrix (Fin n) (Fin n) K) : matrixProductArray P Q = P*Q := by
  ext i j
  simp [matrixProductArray]

def coordinateSetup (A B : Matrix (Fin n) (Fin n) K) :
    Option ((Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) × ℕ) := do
  let (Ai,wa) ← inverseFromPivots A
  let P := matrixProductArray Ai B
  let (Pi,wp) ← inverseFromPivots P
  pure ((P,Pi.transpose),wa+wp+2*n^3)

private theorem coordinates_product (X Y : EncodedBasis K n) :
    basisColumns X * (orderedBasisPairs X Y).val.1 = basisColumns Y := by
  ext i j
  let a := X.symm (Y.vector j)
  have ha : (∑ l, a l • unitRow l) = a := by
    funext z
    simp [unitRow,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite,eq_comm]
  have hb := congrFun (congrArg X ha) i
  rw [map_sum,X.apply_symm_apply] at hb
  simp only [matrixProductArray_eq,Matrix.mul_apply,basisColumns,paired_basis_left]
  simpa [OrderedBasis.vector,a,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm] using hb

theorem coordinateSetup_ordered (X Y : EncodedBasis K n) :
    ∃ work, coordinateSetup (basisColumns X) (basisColumns Y) = some ((orderedBasisPairs X Y).val,work) ∧
      work ≤ 4*n+6*n^2+14*n^3 := by
  let I : EncodedBasis K n := LinearEquiv.refl _ _
  have he : basisColumns X = (orderedBasisPairs I X).val.1 := by
    ext i j
    rw [paired_basis_left]
    rfl
  have hX := (rowSynthesis_pair_injective _ _ (orderedBasisPairs I X).property).1
  obtain ⟨Ai,wA,hInv,hAi,hwa⟩ := inverseFromPivots_computes (basisColumns X) (by
    rw [he]
    exact hX)
  let P := (orderedBasisPairs X Y).val.1
  let Q := (orderedBasisPairs X Y).val.2
  have hP : matrixProductArray Ai (basisColumns Y) = P := by
    rw [matrixProductArray_eq,← coordinates_product X Y,← Matrix.mul_assoc,hAi,Matrix.one_mul]
  have hPinj := (rowSynthesis_pair_injective P Q (orderedBasisPairs X Y).property).1
  obtain ⟨Pi,wP,hInvP,hPi,hwp⟩ := inverseFromPivots_computes P hPinj
  have hQ : Pi.transpose = Q := by
    have heq : Pi = Q.transpose := by
      calc
        Pi = Pi*(P*Q.transpose) := by rw [(orderedBasisPairs X Y).property,Matrix.mul_one]
        _ = Q.transpose := by rw [← Matrix.mul_assoc,hPi,Matrix.one_mul]
    rw [heq,Matrix.transpose_transpose]
  refine ⟨wA+wP+2*n^3,?_,by omega⟩
  simp [coordinateSetup,hInv,hP,hInvP,hQ,P,Q]

theorem coordinateSetup_agrees (X Y : EncodedBasis K n) {B work}
    (h : coordinateSetup (basisColumns X) (basisColumns Y) = some (B,work)) :
    B = (orderedBasisPairs X Y).val ∧ work ≤ 4*n+6*n^2+14*n^3 := by
  obtain ⟨w,hw,hb⟩ := coordinateSetup_ordered X Y
  have he := Option.some.inj (h.symm.trans hw)
  exact ⟨congrArg Prod.fst he,(congrArg Prod.snd he).symm ▸ hb⟩

/-- The encoded-input version computes the two coordinate matrices before
searching for the reserve and executing the three pivot phases. -/
def encodedExchange (A : FieldEnumeration K) (hn : 0 < n) (X Y : EncodedBasis K n) :
    Option (Equiv.Perm (Fin n) × ℕ) := by
  match h : coordinateSetup (basisColumns X) (basisColumns Y) with
  | none => exact none
  | some (B,w) =>
    let P : Sample n K := ⟨B,(coordinateSetup_agrees X Y h).1.symm ▸ (orderedBasisPairs X Y).property⟩
    exact (searchedSerial A hn P).map fun r => (r.1,w+r.2)

theorem encodedExchange_eq (A : FieldEnumeration K) (hn : 0 < n) (X Y : EncodedBasis K n) :
    ∃ w ≤ 4*n+6*n^2+14*n^3,
      encodedExchange A hn X Y = (searchedSerial A hn (orderedBasisPairs X Y)).map
        (fun r => (r.1,w+r.2)) := by
  obtain ⟨w,hw,hb⟩ := coordinateSetup_ordered X Y
  refine ⟨w,hb,?_⟩
  simp [encodedExchange,hw]

/-- The manuscript's algorithm from raw coordinates, with validity on
both original holdings and a field-uniform cubic arithmetic budget. -/
theorem random_encoded_bases_exchange (A : FieldEnumeration K) (hn : 0 < n)
    (X : EncodedBasis K n) :
    (∀ Y o work, encodedExchange A hn X Y = some (o,work) →
      OrderedSerialExchange X Y o ∧ work ≤ 41*n^3) ∧
    uniformProbability (EncodedBasis K n) (fun Y => encodedExchange A hn X Y = none) ≤
      (5001+1000/(10*Real.log 2))*(1+Real.log n)*targetRate n := by
  obtain ⟨hSure,hProb⟩ := searchedSerial_valid_and_probable A hn
  refine ⟨?_,?_⟩
  · intro Y o work h
    obtain ⟨w,hw,he⟩ := encodedExchange_eq A hn X Y
    rw [he] at h
    cases hr : searchedSerial A hn (orderedBasisPairs X Y) with
    | none => simp [hr] at h
    | some r =>
      have heq : (r.1,w+r.2) = (o,work) := by simpa [hr] using h
      obtain ⟨hc,hcost⟩ := hSure _ r.1 r.2 (by simpa using hr)
      have hn2 : n^2 ≤ n^3 := by
        simpa [pow_succ,mul_comm] using Nat.mul_le_mul_left (n^2) (Nat.succ_le_of_lt hn)
      have hn1 : n ≤ n^2 := by
        simpa [pow_two,mul_comm] using Nat.mul_le_mul_left n (Nat.succ_le_of_lt hn)
      have hw' := congrArg Prod.snd heq
      dsimp only at hw'
      exact ⟨fullSerialCuts_orderedBases X Y o ((congrArg Prod.fst heq) ▸ hc),by omega⟩
  · have he : (fun Y : EncodedBasis K n => encodedExchange A hn X Y = none) =
        (fun Y => searchedSerial A hn (orderedBasisPairs X Y) = none) := by
      funext Y
      obtain ⟨w,_,hw⟩ := encodedExchange_eq A hn X Y
      rw [hw,Option.map_eq_none_iff]
    rw [he,uniformProbability_equiv (orderedBasisPairs X)]
    exact hProb

end
end BasisExchange.RB
