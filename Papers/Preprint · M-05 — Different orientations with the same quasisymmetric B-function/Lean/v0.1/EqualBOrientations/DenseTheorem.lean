import EqualBOrientations.DensePartition
import Mathlib.Algebra.MvPolynomial.Basic

namespace EqualBOrientations

open Finset

noncomputable section
open scoped Classical

/-- Finite-alphabet truncation of the full B-series. Each palette size
has its own independent vertex-color variables and the two arc variables. -/
def finiteB {V : Type*} [Fintype V] (arc : V → V → Bool) (q : ℕ) :
    MvPolynomial (Fin q ⊕ Bool) ℕ :=
  colorPartition arc
    (comparisonWeight (MvPolynomial.X (.inr false)) (MvPolynomial.X (.inr true)))
    (fun c : Fin q => MvPolynomial.X (.inl c))

theorem dense_finiteB_eq {r s : ℕ} (d e : Fin r → Bool) (q : ℕ) :
    finiteB (denseArc (s := s) d) q = finiteB (denseArc (s := s) e) q := by
  unfold finiteB
  apply dense_partition_eq
  exact reverse_comparison_arc _ _

/-- A deletion disconnects the retained graph if the retained set
can be partitioned into two nonempty anticomplete sets. -/
def Separates {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Bool)
    (deleted : Finset V) : Prop :=
  ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
    A ∪ B = deletedᶜ ∧ ∀ a ∈ A, ∀ b ∈ B, adj a b = false

theorem dense_minimum_deletion {r s : ℕ} (d : Fin r → Bool) (hr : 2 ≤ r) :
    (∀ deleted : Finset (DenseVertex r s), Separates (denseAdj d) deleted →
      21 * r + s - 19 ≤ deleted.card) ∧
    (∃ deleted : Finset (DenseVertex r s), Separates (denseAdj d) deleted ∧
      deleted.card = 21 * r + s - 19) := by
  obtain ⟨bound, ⟨A, B, ha, hb, hd, hcut, hcard⟩⟩ := dense_max_separated (s := s) d hr
  constructor
  · intro del hd'
    obtain ⟨C, D, hc, he, hdis, hcover, hsep⟩ := hd'
    have hCD := bound C D hc he hdis hsep
    have hstate := congrArg Finset.card hcover
    rw [card_union_of_disjoint hdis, card_compl, dense_card] at hstate
    omega
  · refine ⟨(A ∪ B)ᶜ, ⟨A, B, ha, hb, hd, compl_compl _, hcut⟩, ?_⟩
    rw [card_compl, card_union_of_disjoint hd, dense_card, hcard]

/-- The dense-family main theorem with its precise vertex count,
minimum cut, acyclicity, finite B-truncations, and distinction even
up to reversal. The number of independent choices is exactly (2^r). -/
theorem many_orientations (n : ℕ) (hn : 42 ≤ n) :
    let r := n / 21
    let s := n % 21
    Fintype.card (DenseVertex r s) = n ∧
    Fintype.card (Fin r → Bool) = 2 ^ r ∧
    (∀ d : Fin r → Bool, ∀ deleted : Finset (DenseVertex r s),
      Separates (denseAdj d) deleted → n - 19 ≤ deleted.card) ∧
    (∀ d : Fin r → Bool, ∃ deleted : Finset (DenseVertex r s),
      Separates (denseAdj d) deleted ∧ deleted.card = n - 19) ∧
    (∀ d : Fin r → Bool, ∀ e : Equiv.Perm (DenseVertex r s),
      (∀ x y, denseAdj d (e x) (e y) = denseAdj d x y) → ∀ x, e x = x) ∧
    (∀ d : Fin r → Bool, ∀ x : DenseVertex r s,
      ¬ Relation.TransGen (fun a b => denseArc d a b = true) x x) ∧
    (∀ (d f : Fin r → Bool) (q : ℕ), finiteB (denseArc (s := s) d) q =
      finiteB (denseArc (s := s) f) q) ∧
    (∀ (d f : Fin r → Bool) (e : Equiv.Perm (DenseVertex r s)),
      ((∀ x y, denseArc d (e x) (e y) = denseArc f x y) → d = f) ∧
      ¬ (∀ x y, denseArc d (e x) (e y) = denseArc f y x)) := by
  intro r s
  have hrs : 21 * r + s = n := Nat.div_add_mod n 21
  have hr : 2 ≤ r := by dsimp [r]; omega
  refine ⟨(dense_card r s).trans hrs, by simp [Fintype.card_pi], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d deleted hd
    rw [← hrs]
    exact (dense_minimum_deletion (s := s) d hr).1 deleted hd
  · intro d
    rw [← hrs]
    exact (dense_minimum_deletion (s := s) d hr).2
  · intro d e he
    exact dense_rigid d (by omega) e he
  · exact dense_no_cycle
  · exact dense_finiteB_eq
  · exact dense_distinct_up_to_reversal hr

end
end EqualBOrientations
