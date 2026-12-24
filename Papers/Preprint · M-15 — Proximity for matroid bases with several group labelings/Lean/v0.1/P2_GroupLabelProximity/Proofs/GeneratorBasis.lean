import P2_GroupLabelProximity.Proofs.MinorSelection

namespace BasisExchange.P2

open Finset

variable {E S : Type}

def RationallyGenerated {n : ℕ} (a : Fin n → E → ℤ) (x : E → ℤ) : Prop :=
  ∃ c : Fin n → ℚ, ∀ e, (x e : ℚ) = rationalCombination a c e

theorem rational_add_column {n : ℕ} (a : Fin n → E → ℤ) (v : E → ℤ)
    (independent : ColumnIndependent (K := ℚ) (fun j e => (a j e : ℚ)))
    (outside : ¬ RationallyGenerated a v) :
    ColumnIndependent (K := ℚ) (fun j e => (Fin.cons v a j e : ℚ)) := by
  intro c vanishes
  by_cases h : c 0 = 0
  · let tail : Fin n → ℚ := fun j => c j.succ
    have zeros := independent tail (fun x => by
      have eq := vanishes x
      rw [Fin.sum_univ_succ] at eq
      simpa [h, tail] using eq)
    funext i
    cases i using Fin.cases
    · exact h
    · exact congrFun zeros _
  · exfalso
    apply outside
    refine ⟨fun j => - c j.succ / c 0, ?_⟩
    intro e
    have eq := vanishes e
    rw [Fin.sum_univ_succ] at eq
    change c 0 * (v e : ℚ) + ∑ j : Fin n, c j.succ * (a j e : ℚ) = 0 at eq
    have factor : rationalCombination a (fun j => -c j.succ / c 0) e =
        (-(c 0)⁻¹) * ∑ j : Fin n, c j.succ * (a j e : ℚ) := by
      rw [rationalCombination, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [div_eq_mul_inv]
      ring
    rw [factor, eq_neg_of_add_eq_zero_right eq]
    field_simp [h]

/-- Greedily select a rational basis from the actual integer generators.
The empty list, including the case of a zero span, is allowed. -/
theorem select_generator_basis (xs : List S) (vec : S → E → ℤ) :
    ∃ (n : ℕ) (B : Fin n → S), (∀ j, B j ∈ xs) ∧
      ColumnIndependent (K := ℚ) (fun j e => (vec (B j) e : ℚ)) ∧
      ∀ x ∈ xs, RationallyGenerated (fun j => vec (B j)) (vec x) := by
  classical
  induction xs with
  | nil =>
    exact ⟨0, Fin.elim0, Fin.elim0, fun c _ => funext fun j => Fin.elim0 j, by simp⟩
  | cons x xs ih =>
    obtain ⟨n, B, inside, independent, span⟩ := ih
    by_cases member : RationallyGenerated (fun j => vec (B j)) (vec x)
    · refine ⟨n, B, fun j => List.mem_cons_of_mem _ (inside j), independent, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | tail
      · exact member
      · exact span y tail
    · let B' := Fin.cons x B
      refine ⟨n + 1, B', ?_, rational_add_column _ _ independent member, ?_⟩
      · intro j
        cases j using Fin.cases
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (inside _)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | tail
        · refine ⟨Fin.cons 1 0, ?_⟩
          intro e
          simp [rationalCombination, Fin.sum_univ_succ, B']
        · obtain ⟨c, hc⟩ := span y tail
          refine ⟨Fin.cons 0 c, ?_⟩
          intro e
          rw [hc e]
          simp [rationalCombination, Fin.sum_univ_succ, B']

theorem rational_span_of_integer_span {n : ℕ} (a : Fin n → E → ℤ)
    {F : Set (E → ℤ)} (span : ∀ x ∈ F, RationallyGenerated a x)
    {x : E → ℤ} (mem : x ∈ Submodule.span ℤ F) : RationallyGenerated a x := by
  induction mem using Submodule.span_induction with
  | mem x hx => exact span x hx
  | zero => exact ⟨0, by simp [rationalCombination]⟩
  | add x y hx hy h₁ h₂ =>
    obtain ⟨c, hc⟩ := h₁
    obtain ⟨d, hd⟩ := h₂
    refine ⟨c + d, ?_⟩
    intro e
    simp only [Pi.add_apply, Int.cast_add, hc, hd, rationalCombination,
      add_mul, Finset.sum_add_distrib]
  | smul t x hx h =>
    obtain ⟨c, hc⟩ := h
    refine ⟨fun j => (t : ℚ) * c j, ?_⟩
    intro e
    simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_mul, hc, rationalCombination,
      Finset.mul_sum, mul_assoc]

end BasisExchange.P2
