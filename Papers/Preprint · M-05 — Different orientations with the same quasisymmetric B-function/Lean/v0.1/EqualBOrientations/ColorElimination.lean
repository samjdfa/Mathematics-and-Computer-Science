import EqualBOrientations.DigonExtension

namespace EqualBOrientations

open Finset
open scoped BigOperators

section Elimination

variable {Q A : Type*} [Fintype Q] [CommSemiring A]

private def splitColorHead (Q : Type*) (n : ℕ) :
    (Fin (n + 1) → Q) ≃ Q × (Fin n → Q) where
  toFun f := (f 0, fun j => f j.succ)
  invFun w := Fin.cons w.1 w.2
  left_inv f := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp
  right_inv w := by
    rcases w with ⟨a, f⟩
    simp

private theorem sum_color_product_fin (n : ℕ) (weight : Fin n → Q → A) :
    (∑ f : Fin n → Q, ∏ j, weight j (f j)) = ∏ j, ∑ c, weight j c := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
      have h :
          (∑ f : Fin (n + 1) → Q, ∏ j, weight j (f j)) =
            ∑ q : Q × (Fin n → Q), weight 0 q.1 * ∏ j, weight j.succ (q.2 j) := by
        apply Fintype.sum_equiv (splitColorHead Q n)
        intro f
        rw [Fin.prod_univ_succ]
        rfl
      rw [h, Fintype.sum_prod_type, Fin.prod_univ_succ]
      simp_rw [← mul_sum, ih, ← sum_mul]

theorem sum_color_product {I : Type*} [Fintype I] (weight : I → Q → A) :
    (∑ f : I → Q, ∏ j, weight j (f j)) = ∏ j, ∑ c, weight j c := by
  classical
  let e := Fintype.equivFin I
  let S : (I → Q) ≃ (Fin (Fintype.card I) → Q) :=
    { toFun := fun f => f ∘ e.symm
      invFun := fun f => f ∘ e
      left_inv := by intro f; funext j; simp
      right_inv := by intro f; funext j; simp }
  have he :
      (∑ f : I → Q, ∏ j, weight j (f j)) =
        ∑ f : Fin (Fintype.card I) → Q, ∏ j, weight (e.symm j) (f j) := by
    apply Fintype.sum_equiv S
    intro f
    apply Fintype.prod_equiv e
    intro j
    simp [S]
  rw [he, sum_color_product_fin]
  exact (Fintype.prod_equiv e _ _ (by intro j; simp)).symm

def sinkColorWeight (M : Q → Q → A) (L : Q → A) (a : FrameSource → Q)
    (j : FrameSink) (c : Q) : A :=
  L c * ∏ i, if frameArc i j then M (a i) c else 1

/-- Eliminating every pair sink independently leaves one product on
the seven source colors. This is the exact finite recurrence used by
the separating tests, including arbitrary rather than chain weights. -/
theorem conditioned_eliminate_sinks (M : Q → Q → A) (U C L : Q → A) (s t : Q) :
    conditionedSum M U C L s t =
      ∑ a : FrameSource → Q,
        (∏ i, sourceWeight U C i (a i)) *
          (∏ j, ∑ c, sinkColorWeight M L a j c) *
          terminalWeight M s t (fun i => a (.inl i)) * L s * L t := by
  unfold conditionedSum
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  have hfactor (f : FrameSink → Q) :
      conditionedWeight M U C L s t (a, f) =
        ((∏ i, sourceWeight U C i (a i)) * terminalWeight M s t (fun i => a (.inl i)) * L s * L t) *
          ∏ j, sinkColorWeight M L a j (f j) := by
    unfold conditionedWeight frameWeight sinkColorWeight rootColors
    rw [prod_mul_distrib]
    have h : (∏ i : FrameSource, ∏ j : FrameSink, if frameArc i j then M (a i) (f j) else 1) =
        ∏ j : FrameSink, ∏ i : FrameSource, if frameArc i j then M (a i) (f j) else 1 := prod_comm
    simp only [Prod.fst, Prod.snd]
    rw [h]
    ac_rfl
  simp_rw [hfactor, ← mul_sum, sum_color_product]
  ac_rfl

private def sourceColorEquiv : (FrameSource → Q) ≃ (Fin 4 → Q) × (Fin 3 → Q) where
  toFun f := (f ∘ Sum.inl, f ∘ Sum.inr)
  invFun f := Sum.elim f.1 f.2
  left_inv f := by funext i; cases i <;> rfl
  right_inv f := by rcases f with ⟨a,c⟩; rfl

def rootEliminationTable (M : Q → Q → A) (U C L : Q → A) (a : Fin 4 → Q) : A :=
  (∏ i, U (a i)) *
    ∑ b : Fin 3 → Q, (∏ j, C (b j)) *
      ∏ s, ∑ c, sinkColorWeight M L (Sum.elim a b) s c

/-- The table of exterior weights is computed once for each root
tuple and reused for all ordered assignments of terminal colors. -/
theorem conditioned_root_table (M : Q → Q → A) (U C L : Q → A) (s t : Q) :
    conditionedSum M U C L s t =
      ∑ a : Fin 4 → Q, rootEliminationTable M U C L a * terminalWeight M s t a * L s * L t := by
  rw [conditioned_eliminate_sinks]
  have he :
      (∑ a : FrameSource → Q, (∏ i, sourceWeight U C i (a i)) *
        (∏ j, ∑ c, sinkColorWeight M L a j c) *
        terminalWeight M s t (fun i => a (.inl i)) * L s * L t) =
        ∑ p : (Fin 4 → Q) × (Fin 3 → Q),
          ((∏ j, U (p.1 j)) * ∏ j, C (p.2 j)) *
            (∏ j, ∑ c, sinkColorWeight M L (Sum.elim p.1 p.2) j c) *
            terminalWeight M s t p.1 * L s * L t := by
    apply Fintype.sum_equiv sourceColorEquiv
    intro f
    simp only [FrameSource, Fintype.prod_sum_type, sourceWeight]
    have hf : Sum.elim (sourceColorEquiv f).1 (sourceColorEquiv f).2 = f :=
      sourceColorEquiv.symm_apply_apply f
    rw [hf]
    rfl
  rw [he, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  unfold rootEliminationTable
  simp only [mul_sum, sum_mul]
  apply sum_congr rfl
  intro b _
  ac_rfl

end Elimination
end EqualBOrientations
