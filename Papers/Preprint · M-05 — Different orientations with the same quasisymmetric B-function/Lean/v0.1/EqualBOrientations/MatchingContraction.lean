import EqualBOrientations.SeparatingTests

namespace EqualBOrientations

open Finset
open scoped BigOperators

section
variable {Q A : Type*} [Fintype Q] [CommSemiring A]

def pairAt (i : Fin 3) (b : Fin 2) : Fin 6 :=
  ⟨2 * i.val + b.val, by have hi := i.isLt; have hb := b.isLt; omega⟩

private theorem matching_pairAt : ∀ i b, matching (pairAt i b) = i := by decide

def localMatchingWeight (M : Q → Q → A) (L : Q → A) (a : Fin 4 → Q)
    (i : Fin 3) (x y : Q) : A :=
  ∏ b : Fin 2,
    (∑ c, L c * M (a (firstRoot (pairAt i b))) c *
      M (a (secondRoot (pairAt i b))) c * M x c) *
    (∑ c, L c * M (a (firstRoot (pairAt i b))) c *
      M (a (secondRoot (pairAt i b))) c * M x c * M y c)

private theorem pair_left_ne_right : ∀ p : Fin 6, firstRoot p ≠ secondRoot p := by decide

private theorem prod_two_marks {I : Type*} [Fintype I] [DecidableEq I]
    (x y : I) (hne : x ≠ y) (w : I → A) :
    (∏ j, if j = x ∨ j = y then w j else 1) = w x * w y := by
  have h (j : I) :
      (if j = x ∨ j = y then w j else 1) =
        (if j = x then w j else 1) * (if j = y then w j else 1) := by
    by_cases hx : j = x
    · subst j
      simp [hne]
    · by_cases hy : j = y <;> simp [hx,hy]
  simp_rw [h, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]

private theorem sink_X_contraction (M : Q → Q → A) (L : Q → A)
    (a : Fin 4 → Q) (b : Fin 3 → Q) (p : Fin 6) (c : Q) :
    sinkColorWeight M L (Sum.elim a b) (.inl p) c =
      L c * M (a (firstRoot p)) c * M (a (secondRoot p)) c * M (b (matching p)) c := by
  classical
  unfold sinkColorWeight
  rw [Fintype.prod_sum_type]
  simp only [frameArc, decide_eq_true_eq, Sum.elim_inl, Sum.elim_inr]
  rw [prod_two_marks _ _ (pair_left_ne_right p)]
  simp
  ac_rfl

private theorem sink_Y_contraction (M : Q → Q → A) (L : Q → A)
    (a : Fin 4 → Q) (b : Fin 3 → Q) (p : Fin 6) (c : Q) :
    sinkColorWeight M L (Sum.elim a b) (.inr p) c =
      L c * M (a (firstRoot p)) c * M (a (secondRoot p)) c *
        M (b (matching p)) c * M (b (matching p + 1)) c := by
  classical
  have hm : ∀ i : Fin 3, i ≠ i + 1 := by decide
  unfold sinkColorWeight
  rw [Fintype.prod_sum_type]
  simp only [frameArc, decide_eq_true_eq, Sum.elim_inl, Sum.elim_inr]
  rw [prod_two_marks _ _ (pair_left_ne_right p), prod_two_marks _ _ (hm _)]
  ac_rfl

private theorem prod_group_pairs (f : Fin 6 → A) :
    (∏ p, f p) = ∏ i : Fin 3, ∏ b : Fin 2, f (pairAt i b) := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, pairAt]
  rfl

/-- After the sinks are eliminated, the matching colors form a
three-cycle. Each edge factor depends on just the incident two colors. -/
theorem root_table_matching_cycle (M : Q → Q → A) (U C L : Q → A) (a : Fin 4 → Q) :
    rootEliminationTable M U C L a =
      (∏ i, U (a i)) *
        ∑ b : Fin 3 → Q, ∏ i : Fin 3,
          C (b i) * localMatchingWeight M L a i (b i) (b (i+1)) := by
  classical
  unfold rootEliminationTable
  congr 1
  apply sum_congr rfl
  intro b _
  rw [Fintype.prod_sum_type, ← prod_mul_distrib, prod_group_pairs]
  simp_rw [sink_X_contraction, sink_Y_contraction, matching_pairAt]
  unfold localMatchingWeight
  rw [prod_mul_distrib]

/-- The cyclic sum is the trace of the product of the three color
matrices, with arbitrary weights in a commutative semiring. -/
theorem matching_cycle_trace (w : Fin 3 → Q → Q → A) :
    (∑ b : Fin 3 → Q, ∏ i : Fin 3, w i (b i) (b (i+1))) =
      ∑ x : Q, ∑ y : Q, ∑ z : Q, w 0 x y * w 1 y z * w 2 z x := by
  classical
  let e : (Fin 3 → Q) ≃ Q × Q × Q :=
    { toFun := fun b => (b 0,b 1,b 2)
      invFun := fun p => ![p.1,p.2.1,p.2.2]
      left_inv := by intro b; funext i; fin_cases i <;> rfl
      right_inv := by intro p; rfl }
  calc
    _ = ∑ p : Q × Q × Q, w 0 p.1 p.2.1 * w 1 p.2.1 p.2.2 * w 2 p.2.2 p.1 := by
      apply Fintype.sum_equiv e
      intro b
      simp [e, Fin.prod_univ_succ, mul_assoc]
    _ = _ := by simp [Fintype.sum_prod_type]

end
end EqualBOrientations
