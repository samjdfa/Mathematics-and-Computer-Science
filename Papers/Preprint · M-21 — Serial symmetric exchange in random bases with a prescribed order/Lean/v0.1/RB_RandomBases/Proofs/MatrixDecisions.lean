import RB_RandomBases.Proofs.ExposedHistories
import RB_RandomBases.Proofs.GreedyRule
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The concrete ordinary and release decisions on revealed rows. -/
namespace BasisExchange.RB

open scoped Classical

noncomputable section

variable {K : Type} [Field K] [Fintype K] {n : ℕ}

/-- A prefix lists the chosen original column labels in row order. -/
def prefixColumnAt (chosen : List (Fin n)) (i : Fin n) : Option (Fin n) :=
  chosen[i.val]?

/-- The selected-row and selected-column minor with an identity on
rows that are still unrevealed. -/
def paddedCut (P : Matrix (Fin n) (Fin n) K) (chosen : List (Fin n)) :
    Matrix (Fin n) (Fin n) K := fun i j =>
  match prefixColumnAt chosen i, prefixColumnAt chosen j with
  | some _, some z => P i z
  | none, none => if i = j then 1 else 0
  | _, _ => 0

theorem paddedCut_congr {P Q : Matrix (Fin n) (Fin n) K} {c : List (Fin n)}
    (h : ∀ i : Fin n, i.val < c.length → P i = Q i) :
    paddedCut P c = paddedCut Q c := by
  ext i j
  cases hi : prefixColumnAt c i <;> cases hj : prefixColumnAt c j <;>
    simp only [paddedCut,hi,hj]
  rename_i a b
  have hh : i.val < c.length := by
    by_contra hn
    have hnone : prefixColumnAt c i = none := by
      exact List.getElem?_eq_none (by omega)
    rw [hnone] at hi
    contradiction
  exact congrFun (h i hh) b

def matrixEligible (P : PairedMatrices (Fin n) K) (chosen : List (Fin n)) (j : Fin n) : Bool :=
  decide (Function.Bijective (rowSynthesis (paddedCut P.val.1 (chosen ++ [j]))) ∧
    Function.Bijective (rowSynthesis (paddedCut P.val.2 (chosen ++ [j]))))

theorem matrixEligible_congr {P Q : PairedMatrices (Fin n) K} (chosen : List (Fin n))
    (h : ∀ i : Fin n, i.val ≤ chosen.length →
      P.val.1 i = Q.val.1 i ∧ P.val.2 i = Q.val.2 i) (j : Fin n) :
    matrixEligible P chosen j = matrixEligible Q chosen j := by
  unfold matrixEligible
  have hleft := paddedCut_congr (P := P.val.1) (Q := Q.val.1) (c := chosen ++ [j])
    (fun i hi => (h i (by simpa using hi)).1)
  have hright := paddedCut_congr (P := P.val.2) (Q := Q.val.2) (c := chosen ++ [j])
    (fun i hi => (h i (by simpa using hi)).2)
  rw [hleft,hright]

def matrixOrdinaryTurn (P : PairedMatrices (Fin n) K) (chosen : List (Fin n))
    (ordinary spare : Finset (Fin n)) : OrdinaryTurn (Fin n) :=
  ordinaryTurn (ordinary \ chosen.toFinset) (spare \ chosen.toFinset) (matrixEligible P chosen)

/-- The release phase selects the least eligible label among all
remaining columns, including the protected columns. -/
def matrixReleaseTurn (P : PairedMatrices (Fin n) K) (chosen : List (Fin n)) :
    Option (Fin n) :=
  firstLabel ((Finset.univ \ chosen.toFinset).filter fun j => matrixEligible P chosen j = true)

theorem matrixOrdinaryTurn_congr {P Q : PairedMatrices (Fin n) K}
    (chosen : List (Fin n)) (ordinary spare : Finset (Fin n))
    (h : ∀ i : Fin n, i.val ≤ chosen.length → P.val.1 i = Q.val.1 i ∧ P.val.2 i = Q.val.2 i) :
    matrixOrdinaryTurn P chosen ordinary spare = matrixOrdinaryTurn Q chosen ordinary spare := by
  unfold matrixOrdinaryTurn
  rw [show matrixEligible P chosen = matrixEligible Q chosen from
    funext (matrixEligible_congr chosen h)]

/-- Fuel bounds the number of assigned rows. A return of some prefix
means the algorithm consumed all ordinary columns. -/
def matrixOrdinaryPhase (P : PairedMatrices (Fin n) K) (ordinary spare : Finset (Fin n)) :
    ℕ → List (Fin n) → Option (List (Fin n))
  | 0, chosen => if ordinary ⊆ chosen.toFinset then some chosen else none
  | k+1, chosen =>
      match matrixOrdinaryTurn P chosen ordinary spare with
      | .done => some chosen
      | .failed => none
      | .useOrdinary j | .useSpare j =>
          matrixOrdinaryPhase P ordinary spare k (chosen ++ [j])

theorem matrixOrdinaryPhase_congr {P Q : PairedMatrices (Fin n) K} (ordinary spare : Finset (Fin n))
    (k : ℕ) (chosen : List (Fin n))
    (h : ∀ i : Fin n, i.val < chosen.length+k → P.val.1 i = Q.val.1 i ∧ P.val.2 i = Q.val.2 i) :
    matrixOrdinaryPhase P ordinary spare k chosen = matrixOrdinaryPhase Q ordinary spare k chosen := by
  induction k generalizing chosen with
  | zero => rfl
  | succ k ih =>
    rw [matrixOrdinaryPhase,matrixOrdinaryPhase,matrixOrdinaryTurn_congr chosen ordinary spare
      (fun i hi => h i (by omega))]
    cases matrixOrdinaryTurn Q chosen ordinary spare with
    | done => rfl
    | failed => rfl
    | useOrdinary j => exact ih _ (fun i hi => h i (by simpa [Nat.add_right_comm] using hi))
    | useSpare j => exact ih _ (fun i hi => h i (by simpa [Nat.add_right_comm] using hi))

/-- Every recorded choice is unused and eligible for the actual
enlarged pair of cuts. This applies also to spare choices. -/
theorem matrixOrdinaryTurn_uses_eligible (P : PairedMatrices (Fin n) K)
    (ordinary spare : Finset (Fin n)) (chosen : List (Fin n)) (j : Fin n) :
    (matrixOrdinaryTurn P chosen ordinary spare = .useOrdinary j ∨
      matrixOrdinaryTurn P chosen ordinary spare = .useSpare j) →
      j ∉ chosen.toFinset ∧ matrixEligible P chosen j = true := by
  rintro (h | h)
  · have hp := ordinaryTurn_ordinary h
    exact ⟨(Finset.mem_sdiff.mp hp.1).2,hp.2.1⟩
  · have hp := ordinaryTurn_spare h
    exact ⟨(Finset.mem_sdiff.mp hp.1).2,hp.2.1⟩

def LegalMatrixPrefix (P : PairedMatrices (Fin n) K) (chosen : List (Fin n)) : Prop :=
  chosen.Nodup ∧ ∀ k < chosen.length,
    matrixEligible P (chosen.take k) chosen[k] = true

theorem legalMatrixPrefix_append {P : PairedMatrices (Fin n) K}
    {chosen : List (Fin n)} {j : Fin n} (h : LegalMatrixPrefix P chosen)
    (hj : j ∉ chosen.toFinset) (he : matrixEligible P chosen j = true) :
    LegalMatrixPrefix P (chosen ++ [j]) := by
  constructor
  · exact List.nodup_append.mpr ⟨h.1,by simp,by
      intro a ha b hb hab
      have hb' : b = j := by simpa using hb
      exact hj (List.mem_toFinset.mpr (hab.trans hb' ▸ ha))⟩
  · intro k hk
    by_cases hl : k < chosen.length
    · simpa [List.take_append_of_le_length hl.le,List.getElem_append_left hl] using h.2 k hl
    · have hK : k = chosen.length := by simpa using (show k = chosen.length by
        simp only [List.length_append,List.length_singleton] at hk
        omega)
      subst k
      simpa using he

theorem matrixOrdinaryPhase_legal {P : PairedMatrices (Fin n) K}
    (ordinary spare : Finset (Fin n)) (k : ℕ) {chosen full : List (Fin n)}
    (hchosen : LegalMatrixPrefix P chosen)
    (h : matrixOrdinaryPhase P ordinary spare k chosen = some full) :
    LegalMatrixPrefix P full := by
  induction k generalizing chosen with
  | zero =>
    by_cases hs : ordinary ⊆ chosen.toFinset
    · simp only [matrixOrdinaryPhase,if_pos hs,Option.some.injEq] at h
      exact h ▸ hchosen
    · simp [matrixOrdinaryPhase,hs] at h
  | succ k ih =>
    rw [matrixOrdinaryPhase] at h
    cases ht : matrixOrdinaryTurn P chosen ordinary spare with
    | done =>
        rw [ht,Option.some.injEq] at h
        exact h ▸ hchosen
    | failed => simp [ht] at h
    | useOrdinary j =>
        obtain ⟨hj,he⟩ := matrixOrdinaryTurn_uses_eligible P ordinary spare chosen j (Or.inl ht)
        exact ih (legalMatrixPrefix_append hchosen hj he) (by simpa only [ht] using h)
    | useSpare j =>
        obtain ⟨hj,he⟩ := matrixOrdinaryTurn_uses_eligible P ordinary spare chosen j (Or.inr ht)
        exact ih (legalMatrixPrefix_append hchosen hj he) (by simpa only [ht] using h)

/-- The second phase consumes the indicated number of middle rows. -/
def matrixReleasePhase (P : PairedMatrices (Fin n) K) :
    ℕ → List (Fin n) → Option (List (Fin n))
  | 0, chosen => some chosen
  | k+1, chosen =>
      (matrixReleaseTurn P chosen).bind fun j => matrixReleasePhase P k (chosen ++ [j])

theorem matrixReleasePhase_legal {P : PairedMatrices (Fin n) K}
    (k : ℕ) {chosen full : List (Fin n)} (hchosen : LegalMatrixPrefix P chosen)
    (h : matrixReleasePhase P k chosen = some full) : LegalMatrixPrefix P full := by
  induction k generalizing chosen with
  | zero =>
    simp only [matrixReleasePhase,Option.some.injEq] at h
    exact h ▸ hchosen
  | succ k ih =>
    rw [matrixReleasePhase] at h
    cases ht : matrixReleaseTurn P chosen with
    | none => simp [ht] at h
    | some j =>
      have hm := Finset.mem_filter.mp (firstLabel_mem ht)
      have hn := (Finset.mem_sdiff.mp hm.1).2
      exact ih (legalMatrixPrefix_append hchosen hn hm.2) (by simpa only [ht,Option.some_bind] using h)

end
end BasisExchange.RB
