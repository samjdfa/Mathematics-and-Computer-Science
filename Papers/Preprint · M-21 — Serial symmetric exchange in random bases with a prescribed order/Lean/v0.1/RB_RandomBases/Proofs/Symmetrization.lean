import RB_RandomBases.Proofs.Probability

/-! Averaging over the permutations of a fixed history in Lemma 2.2. -/
namespace BasisExchange.RB

open scoped BigOperators

section Averaging

variable {Ω T : Type} [Fintype Ω] [Fintype T]

/-- Summing a fixed observable over completions and changes of middle
basis counts each value once per change of basis. -/
theorem sum_over_completions (perm : T → Equiv.Perm Ω) (observable : Ω → ℝ) :
    (∑ ω, ∑ t, observable (perm t ω)) = (Fintype.card T : ℝ) * ∑ ω, observable ω := by
  rw [Finset.sum_comm]
  calc
    (∑ t, ∑ ω, observable (perm t ω)) = ∑ _ : T, ∑ ω, observable ω := by
      apply Finset.sum_congr rfl
      intro t _
      exact (perm t).sum_comp observable
    _ = _ := by simp

/-- A bound for the uniform middle-basis change at each fixed completion
also bounds the uniform conditional miss probability on the history. -/
theorem completion_probability_bound [Nonempty Ω] [Nonempty T]
    (perm : T → Equiv.Perm Ω) (miss : Ω → Prop) [DecidablePred miss] (bound : ℝ)
    (horbit : ∀ ω, (∑ t, if miss (perm t ω) then (1 : ℝ) else 0) /
      Fintype.card T ≤ bound) :
    (∑ ω, if miss ω then (1 : ℝ) else 0) / Fintype.card Ω ≤ bound := by
  classical
  have ht : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos (α := T)
  have hω : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hb : (∑ ω, ∑ t, if miss (perm t ω) then (1 : ℝ) else 0) ≤
      ∑ _ : Ω, bound * Fintype.card T := by
    exact Finset.sum_le_sum fun ω _ => (div_le_iff₀ ht).mp (horbit ω)
  rw [sum_over_completions perm (fun ω => if miss ω then (1 : ℝ) else 0)] at hb
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
  apply (div_le_iff₀ hω).mpr
  apply (mul_le_mul_right ht).mp
  calc
    (∑ ω, if miss ω then (1 : ℝ) else 0) * Fintype.card T =
        (Fintype.card T : ℝ) * ∑ ω, if miss ω then (1 : ℝ) else 0 := mul_comm _ _
    _ ≤ (Fintype.card Ω : ℝ) * (bound * Fintype.card T) := hb
    _ = bound * Fintype.card Ω * Fintype.card T := by ring

end Averaging

end BasisExchange.RB
