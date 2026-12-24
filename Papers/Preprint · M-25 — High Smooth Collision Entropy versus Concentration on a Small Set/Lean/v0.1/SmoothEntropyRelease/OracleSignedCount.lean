import SmoothEntropyRelease.FiberConfidence
import SmoothEntropyRelease.SignDisjunction

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

variable {Seed Label Coins : Type*} [Fintype Seed] [Fintype Label] [Fintype Coins]
  [DecidableEq Label]

def markedExpansion (p : Label → ℝ) (u ρ : ℝ) (M : Label → Coins → Bool) : ℝ :=
  (∑ x, ∑ z, (1 / (Fintype.card Coins : ℝ)) *
    (p x ^ 2 - if M x z then (p x - u) ^ 2 else 0)) - 2 * ρ * u

theorem oracle_dual_expansion [Nonempty Coins] (p : Label → ℝ) (u ρ γ : ℝ)
    (estimate : Label → Coins → ℝ) :
    oracleDual p ρ u γ (uniformLaw Coins) estimate =
      markedExpansion p u ρ (fun x z => decide (u / γ ≤ estimate x z)) := by
  have hnorm := (uniformLaw_probability Coins).2
  have h (x : Label) :
      p x ^ 2 - pos (p x - u) ^ 2 =
        ∑ z : Coins, uniformLaw Coins z * (p x ^ 2 - pos (p x - u) ^ 2) := by
    rw [← sum_mul, hnorm, one_mul]
  unfold oracleDual trimDual averagedMarkError markedExpansion
  rw [sub_sub_eq_sub_add, add_comm (2 * ρ * u), ← sub_sub_eq_sub_add, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [h x, ← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  unfold markError uniformLaw uniformHeight
  ring

def oracleCoeff0 (b d t : ℕ) : ℕ := b ^ 2 * d * 2 ^ t
def oracleCoeff1 (a b d t S : ℕ) : ℕ := 2 * a * b * d * 2 ^ t * S
def oracleCoeff2 (a d t S : ℕ) : ℕ := a ^ 2 * d * 2 ^ t * S ^ 2
def oracleConstant (a b c t R S d : ℕ) : ℕ :=
  (2 * a * b * c * 2 ^ t + b ^ 2 * d) * R * S ^ 2

def oracleIntegerGap (C : Seed → Label) (M : Label → Coins → Bool) (a b c d t : ℕ) : ℤ :=
  let S := Fintype.card Seed
  let R := Fintype.card Coins
  (∑ x, ∑ z : Coins,
    if M x z then (oracleCoeff1 a b d t S : ℤ) * fiberCount C x - oracleCoeff2 a d t S
    else (oracleCoeff0 b d t : ℤ) * fiberCount C x ^ 2) -
    oracleConstant a b c t R S d

/-- Clearing positive denominators gives the exact signed integer in
the oracle decision proof. All multiplicities use the true fibers. -/
theorem oracle_integer_gap_identity [Nonempty Seed] [Nonempty Coins]
    (C : Seed → Label) (M : Label → Coins → Bool) (a b c d t : ℕ) (hb : 0 < b) (hd : 0 < d) :
    let S := (Fintype.card Seed : ℝ)
    let R := (Fintype.card Coins : ℝ)
    let p (x : Label) := (fiberCount C x : ℝ) / S
    let u := (a : ℝ) / b
    let ρ := (c : ℝ) / d
    (oracleIntegerGap C M a b c d t : ℝ) =
      (oracleCoeff0 b d t : ℝ) * R * S ^ 2 *
        (markedExpansion p u ρ M - 1 / (2 : ℝ) ^ t) := by
  intro S R p u ρ
  let L := (oracleCoeff0 b d t : ℝ)
  have hS : S ≠ 0 := by dsimp [S]; positivity
  have hR : R ≠ 0 := by dsimp [R]; positivity
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have coeff (x : Label) (z : Coins) :
      ((if M x z then (oracleCoeff1 a b d t (Fintype.card Seed) : ℤ) * fiberCount C x -
        oracleCoeff2 a d t (Fintype.card Seed) else (oracleCoeff0 b d t : ℤ) * fiberCount C x ^ 2) : ℝ) =
        L * R * S ^ 2 * ((1 / R) * (p x ^ 2 - if M x z then (p x - u) ^ 2 else 0)) := by
    cases hm : M x z <;> simp only [hm, Bool.false_eq_true, if_false, if_true] <;>
      dsimp [L, oracleCoeff0, oracleCoeff1, oracleCoeff2, p, u, S, R] <;> push_cast <;>
      field_simp <;> ring
  have constant : (oracleConstant a b c t (Fintype.card Coins) (Fintype.card Seed) d : ℝ) =
      L * R * S ^ 2 * (2 * ρ * u + 1 / (2 : ℝ) ^ t) := by
    dsimp [oracleConstant, L, oracleCoeff0, ρ, u, R, S]
    push_cast
    field_simp
    ring
  change _ = L * R * S ^ 2 * _
  simp only [oracleIntegerGap, Int.cast_sub, Int.cast_sum, Int.cast_natCast]
  simp_rw [coeff, ← mul_sum]
  rw [constant]
  unfold markedExpansion
  change _ = L * R * S ^ 2 * _
  ring

theorem oracle_integer_gap_sign [Nonempty Seed] [Nonempty Coins]
    (C : Seed → Label) (M : Label → Coins → Bool) (a b c d t : ℕ) (hb : 0 < b) (hd : 0 < d) :
    0 < oracleIntegerGap C M a b c d t ↔
      1 / (2 : ℝ) ^ t < markedExpansion
        (fun x => (fiberCount C x : ℝ) / Fintype.card Seed) ((a : ℝ) / b) ((c : ℝ) / d) M := by
  have h := oracle_integer_gap_identity C M a b c d t hb hd
  have hpos : 0 < (oracleCoeff0 b d t : ℝ) * (Fintype.card Coins : ℝ) * (Fintype.card Seed : ℝ) ^ 2 := by
    simp only [oracleCoeff0, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    positivity
  exact (show 0 < oracleIntegerGap C M a b c d t ↔ (0 : ℝ) < oracleIntegerGap C M a b c d t by exact_mod_cast Iff.rfl).trans
    (by rw [h, mul_pos_iff_of_pos_left hpos, sub_pos])

abbrev UnmarkedCoinLabels (M : Label → Coins → Bool) := {p : Label × Coins // M p.1 p.2 = false}
abbrev MarkedCoinLabels (M : Label → Coins → Bool) := {p : Label × Coins // M p.1 p.2 = true}
abbrev FiberWitness (C : Seed → Label) (x : Label) := {z : Seed // C z = x}

abbrev OraclePositive (C : Seed → Label) (M : Label → Coins → Bool) (a b d t : ℕ) :=
  (Σ p : UnmarkedCoinLabels M, FiberWitness C p.val.1 × FiberWitness C p.val.1 × Fin (oracleCoeff0 b d t)) ⊕
  (Σ p : MarkedCoinLabels M, FiberWitness C p.val.1 × Fin (oracleCoeff1 a b d t (Fintype.card Seed)))

abbrev OracleNegative (M : Label → Coins → Bool) (a b c d t S : ℕ) :=
  (MarkedCoinLabels M × Fin (oracleCoeff2 a d t S)) ⊕
  Fin (oracleConstant a b c t (Fintype.card Coins) S d)

/-- Positive and negative configurations give the literal two
accepting-path counts. Fin coefficients implement retaining exactly
the guessed integers below the nonnegative multiplier. -/
theorem oracle_gap_as_path_counts (C : Seed → Label) (M : Label → Coins → Bool) (a b c d t : ℕ) :
    oracleIntegerGap C M a b c d t =
      (Fintype.card (OraclePositive C M a b d t) : ℤ) -
      (Fintype.card (OracleNegative M a b c d t (Fintype.card Seed)) : ℤ) := by
  have hc (x : Label) : Fintype.card (FiberWitness C x) = fiberCount C x := by
    simp [Fintype.card_subtype, FiberWitness, fiberCount]
  have split (f : Label × Coins → ℕ) (v : Bool) :
      (∑ p : {p : Label × Coins // M p.1 p.2 = v}, f p.val) =
        ∑ x, ∑ z, if M x z = v then f (x,z) else 0 := by
    rw [← Fintype.sum_prod_type, ← sum_filter]
    exact (Fintype.sum_subtype _ _ (fun _ => rfl)).symm
  simp only [OraclePositive, OracleNegative, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
    Fintype.card_fin, hc, Int.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow]
  have h0 := congrArg (fun x : ℕ => (x : ℤ))
    (split (fun p => fiberCount C p.1 * (fiberCount C p.1 * oracleCoeff0 b d t)) false)
  have h1 := congrArg (fun x : ℕ => (x : ℤ))
    (split (fun p => fiberCount C p.1 * oracleCoeff1 a b d t (Fintype.card Seed)) true)
  have h2 := congrArg (fun x : ℕ => (x : ℤ))
    (split (fun _ => oracleCoeff2 a d t (Fintype.card Seed)) true)
  push_cast at h0 h1 h2
  have cardMark : (Fintype.card (MarkedCoinLabels M) : ℤ) * oracleCoeff2 a d t (Fintype.card Seed) =
      ∑ p : MarkedCoinLabels M, (oracleCoeff2 a d t (Fintype.card Seed) : ℤ) := by simp
  rw [cardMark, h0, h1, h2]
  unfold oracleIntegerGap
  rw [← sub_sub_eq_sub_add, ← sum_sub_distrib, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  cases h : M x z <;> simp [h] <;> ring

end
end SmoothEntropyRelease
