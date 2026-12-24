import EqualBOrientations.ColorElimination
import EqualBOrientations.JoinedPartition

namespace EqualBOrientations

open Finset
open scoped BigOperators Polynomial

def q6Comparison (c d : Fin 6) : Prop :=
  c = d ∨ (c = 0 ∧ (d = 1 ∨ d = 2)) ∨ (c = 3 ∧ (d = 1 ∨ d = 5))

instance (c d : Fin 6) : Decidable (q6Comparison c d) := by
  unfold q6Comparison
  infer_instance

theorem q6_reflexive : Reflexive q6Comparison := fun _ => Or.inl rfl

theorem q6_antisymmetric : Antisymmetric (Fin 6) q6Comparison := by decide

theorem q6_transitive : Transitive q6Comparison := by decide

def q6ForbiddenWeight (c d : Fin 6) : ℕ := if q6Comparison c d then 0 else 1

def q4Comparison (c d : Fin 4) : Prop := c = d ∨ (c.val < d.val ∧ d.val < 3)

instance (c d : Fin 4) : Decidable (q4Comparison c d) := by
  unfold q4Comparison
  infer_instance

def q4Interval (c d : Fin 4) : ℕ :=
  ((univ : Finset (Fin 4)).filter fun x => q4Comparison c x ∧ q4Comparison x d).card

def q4IntervalWeight (c d : Fin 4) : Polynomial ℕ := Polynomial.X ^ q4Interval c d

section
variable {V : Type*} [Fintype V]

noncomputable def forbiddenColorCount (arc : V → V → Bool) : ℕ :=
  open Classical in
  ((univ : Finset (V → Fin 6)).filter
    fun f => ∀ x y, arc x y = true → ¬ q6Comparison (f x) (f y)).card

theorem q6_partition_is_count (arc : V → V → Bool) :
    colorPartition arc q6ForbiddenWeight (fun _ _ => 1) = forbiddenColorCount arc := by
  classical
  unfold colorPartition forbiddenColorCount
  simp only [prod_const_one, one_mul, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply sum_congr rfl
  intro f _
  by_cases h : ∀ x y, arc x y = true → ¬ q6Comparison (f x) (f y)
  · rw [if_pos h]
    apply prod_eq_one
    intro x _
    apply prod_eq_one
    intro y _
    cases ha : arc x y
    · simp [ha]
    · simp [ha, q6ForbiddenWeight, h x y ha]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨x,y,ha,hq⟩ := h
    apply prod_eq_zero (mem_univ x)
    apply prod_eq_zero (mem_univ y)
    simp [ha, q6ForbiddenWeight, hq]

def q4ColorDegree (arc : V → V → Bool) (f : V → Fin 4) : ℕ :=
  ∑ x, ∑ y, if arc x y then q4Interval (f x) (f y) else 0

theorem q4_partition_coeff_is_count (arc : V → V → Bool) (k : ℕ) :
    (colorPartition arc q4IntervalWeight (fun _ _ => 1)).coeff k =
      ∑ f : V → Fin 4, if q4ColorDegree arc f = k then 1 else 0 := by
  classical
  unfold colorPartition
  simp only [prod_const_one, one_mul, Polynomial.finset_sum_coeff]
  apply sum_congr rfl
  intro f _
  have hf :
      (∏ x : V, ∏ y : V, if arc x y then q4IntervalWeight (f x) (f y) else 1) =
        Polynomial.X ^ q4ColorDegree arc f := by
    unfold q4ColorDegree
    rw [← Finset.prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro x _
    rw [← Finset.prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro y _
    cases h : arc x y <;> simp [h, q4IntervalWeight]
  rw [hf, Polynomial.coeff_X_pow]
  simp [eq_comm]

theorem q4_partition_coeff_bound (arc : V → V → Bool) (k : ℕ) :
    (colorPartition arc q4IntervalWeight (fun _ _ => 1)).coeff k ≤ 4 ^ Fintype.card V := by
  classical
  rw [q4_partition_coeff_is_count]
  calc
    _ ≤ ∑ _ : V → Fin 4, (1 : ℕ) := by
      apply sum_le_sum
      intro f _
      split_ifs <;> omega
    _ = _ := by simp [Fintype.card_fun]

end

private def flipHalfEquiv : JoinedVertex ≃ JoinedVertex where
  toFun := flipHalf
  invFun := flipHalf
  left_inv x := by rcases x with ⟨b,v⟩; cases b <;> rfl
  right_inv x := by rcases x with ⟨b,v⟩; cases b <;> rfl

/-- Both strict-avoidance counts on the actual joins reduce to the same four
terminal indices and two independently evaluated root tables. -/
theorem q6_join_counts :
    forbiddenColorCount joinedArc = matrixJoinedContribution q6ForbiddenWeight 1 1 false ∧
    forbiddenColorCount (fun x y => joinedArc y x) =
      matrixJoinedContribution q6ForbiddenWeight 1 1 true := by
  constructor
  · rw [← q6_partition_is_count]
    simpa [separatedWeight] using matrix_joined_partition_expansion q6ForbiddenWeight 1 1 false
  · rw [← q6_partition_is_count]
    have h := partition_equiv flipHalfEquiv (fun x y => joinedArc y x) joinedRenamedReverse
      (by intro x y; rcases x with ⟨a,x⟩; rcases y with ⟨b,y⟩; cases a <;> cases b <;> rfl)
      q6ForbiddenWeight (fun _ => 1)
    rw [h]
    simpa [separatedWeight] using matrix_joined_partition_expansion q6ForbiddenWeight 1 1 true

theorem q4_gadget_coeff_bound (d : Bool) (k : ℕ) :
    (colorPartition (gadgetArc d) q4IntervalWeight (fun _ _ => 1)).coeff k < 2 ^ 43 := by
  have h := q4_partition_coeff_bound (gadgetArc d) k
  have hc : Fintype.card GadgetVertex = 21 := by decide
  have hb : (4 : ℕ) ^ 21 < 2 ^ 43 := by norm_num
  exact (hc ▸ h).trans_lt hb

end EqualBOrientations
