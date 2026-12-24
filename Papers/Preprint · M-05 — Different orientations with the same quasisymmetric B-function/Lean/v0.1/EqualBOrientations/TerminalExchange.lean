import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace EqualBOrientations

open scoped BigOperators

/-- The pullback of the manuscript's move on the square of root positions. -/
def rootPull (low : Fin 4 → Bool) : Fin 4 → Fin 4 :=
  if low 0 = true ∧ low 2 = true then ![2, 1, 0, 3]
  else if low 1 = true ∧ low 3 = true then ![0, 3, 2, 1]
  else if low 0 = false ∧ low 1 = false then ![1, 0, 2, 3]
  else if low 2 = false ∧ low 3 = false then ![0, 1, 3, 2]
  else if low 0 = true then ![1, 3, 0, 2]
  else ![2, 0, 3, 1]

theorem rootPull_reverses (low : Fin 4 → Bool) (i : Fin 4) :
    rootPull low (rootPull (low ∘ rootPull low) i) = i := by
  revert low i
  decide

section Weights

variable {Q A : Type*} [CommSemiring A]

/-- The four factors on the terminal arcs, with root positions as in the
two-by-two square. -/
def terminalWeight (M : Q → Q → A) (s t : Q) (f : Fin 4 → Q) : A :=
  M (f 1) s * M (f 3) s * (M (f 2) t * M (f 3) t)

theorem terminalWeight_rootPull (M : Q → Q → A) (s t : Q)
    (low : Q → Bool) (f : Fin 4 → Q)
    (ht : ∀ c d, low c = true → low d = true → M c t = M d t)
    (hs : ∀ c d, low c = false → low d = false → M c s = M d s) :
    terminalWeight M s t (f ∘ rootPull (low ∘ f)) = terminalWeight M s t f := by
  by_cases h02 : low (f 0) = true ∧ low (f 2) = true
  · simp [terminalWeight, rootPull, Function.comp_def, h02, ht _ _ h02.1 h02.2]
  by_cases h13 : low (f 1) = true ∧ low (f 3) = true
  · simp [terminalWeight, rootPull, Function.comp_def, h02, h13, ht _ _ h13.1 h13.2] <;> ac_rfl
  by_cases h01 : low (f 0) = false ∧ low (f 1) = false
  · simp [terminalWeight, rootPull, Function.comp_def, h02, h13, h01, hs _ _ h01.1 h01.2]
  by_cases h23 : low (f 2) = false ∧ low (f 3) = false
  · simp [terminalWeight, rootPull, Function.comp_def, h02, h13, h01, h23, hs _ _ h23.1 h23.2] <;> ring
  by_cases h0 : low (f 0) = true
  · have h2 : low (f 2) = false := by cases h : low (f 2) <;> simp_all
    have h3 : low (f 3) = true := by cases h : low (f 3) <;> simp_all
    have h1 : low (f 1) = false := by cases h : low (f 1) <;> simp_all
    simp [terminalWeight, rootPull, Function.comp_def, h02, h13, h01, h23, h0, h1, h2, h3,
      hs _ _ h2 h1, ht _ _ h0 h3] <;> ring
  · have h0' : low (f 0) = false := by cases h : low (f 0) <;> simp_all
    have h1 : low (f 1) = true := by cases h : low (f 1) <;> simp_all
    have h3 : low (f 3) = false := by cases h : low (f 3) <;> simp_all
    have h2 : low (f 2) = true := by cases h : low (f 2) <;> simp_all
    simp [terminalWeight, rootPull, Function.comp_def, h02, h13, h01, h23, h0', h1, h2, h3,
      hs _ _ h0' h3, ht _ _ h1 h2] <;> ring

/-- Interchanging the two bits by the fixed transposition interchanges
which terminal uses each factor. -/
theorem terminalWeight_swapBits (M : Q → Q → A) (s t : Q) (f : Fin 4 → Q) :
    terminalWeight M t s (f ∘ (![0, 2, 1, 3] : Fin 4 → Fin 4)) =
      terminalWeight M s t f := by
  simp [terminalWeight, Function.comp_def] <;> ac_rfl

open Finset

/-- Simultaneous exchange of the two left and the two right terminal colors
gives the equality for the pair of three-arc joins. -/
theorem threeJoin_partition_eq [Fintype Q] (F G M : Q → Q → A)
    (hF : ∀ i j, F i j = F j i) (hG : ∀ k l, G k l = G l k) :
    (∑ p : (Q × Q) × (Q × Q),
      F p.1.1 p.1.2 * G p.2.1 p.2.2 * M p.2.1 p.1.1 *
        M p.2.2 p.1.2 * M p.2.2 p.1.1) =
    (∑ p : (Q × Q) × (Q × Q),
      F p.1.1 p.1.2 * G p.2.1 p.2.2 * M p.2.1 p.1.1 *
        M p.2.2 p.1.2 * M p.2.1 p.1.2) := by
  let e : (Q × Q) × (Q × Q) ≃ (Q × Q) × (Q × Q) :=
    Equiv.prodCongr (Equiv.prodComm Q Q) (Equiv.prodComm Q Q)
  apply Fintype.sum_equiv e
  intro p
  change _ = F p.1.2 p.1.1 * G p.2.2 p.2.1 * M p.2.2 p.1.2 *
    M p.2.1 p.1.1 * M p.2.2 p.1.1
  rw [← hF p.1.1 p.1.2, ← hG p.2.1 p.2.2]
  ac_rfl

end Weights

/-- Pair the antisymmetric summands of the one-arc difference. The
conditioned sum only needs symmetry for colors with unequal arc weights. -/
theorem oneArc_partition_eq {Q A : Type*} [Fintype Q] [CommSemiring A]
    (F M : Q → Q → A)
    (symm : ∀ s t, M s t ≠ M t s → F s t = F t s) :
    (∑ p : Q × Q, F p.1 p.2 * M p.1 p.2) =
      ∑ p : Q × Q, F p.1 p.2 * M p.2 p.1 := by
  classical
  -- Pairs with equal arc weights contribute the same term individually.
  -- On the other pairs the coordinate exchange is weight preserving.
  let exchange (p : Q × Q) : Q × Q :=
    if M p.1 p.2 = M p.2 p.1 then p else (p.2, p.1)
  have inv (p : Q × Q) : exchange (exchange p) = p := by
    rcases p with ⟨x, y⟩
    by_cases h : M x y = M y x
    · simp [exchange, h]
    · simp [exchange, h, Ne.symm h]
  let e : Q × Q ≃ Q × Q := ⟨exchange, exchange, inv, inv⟩
  apply Fintype.sum_equiv e
  intro p
  by_cases h : M p.1 p.2 = M p.2 p.1
  · simp [e, exchange, h]
  · simp [e, exchange, h, symm _ _ h]

end EqualBOrientations
