import P2_GroupLabelProximity.Proofs.CyclicCharacterization

namespace BasisExchange.P2

open Finset

variable {E : Type} [Fintype E] [DecidableEq E]

/-- A bounded finite search for a row that vanishes on the generators
but not on the proposed incidence vector. Indexing by Fin excludes
modulus zero and provides an explicit finite type of labelings. -/
def incidenceOutsideTest (r : ℕ) (B : Finset E) (F : Finset (Finset E)) : Bool :=
  decide (∃ m : Fin (2 * r ^ r), ∃ w : E → ZMod (m.val + 1),
    (∀ T ∈ F, (∑ e ∈ T, w e) = 0) ∧ (∑ e ∈ B, w e) ≠ 0)

private theorem labelEval_hom (G : Type) [AddCommGroup G] (w : E → G) :
    ∃ f : (E → ℤ) →+ G, ∀ T : Finset E, f (incidence T) = ∑ e ∈ T, w e := by
  let f : (E → ℤ) →+ G :=
    { toFun := labelEval w
      map_zero' := by simp [labelEval]
      map_add' := by intro a b; simp [labelEval, add_zsmul, sum_add_distrib] }
  exact ⟨f, labelEval_incidence w⟩

theorem incidenceOutsideTest_correct (ground B : Finset E) (r : ℕ)
    (hr : 0 < r) (hB : B.card = r) (subB : B ⊆ ground) (size : ground.card = 2 * r)
    (F : Finset (Finset E)) (family : ∀ T ∈ F, T ⊆ ground ∧ T.card = r) :
    incidenceOutsideTest r B F = true ↔
      incidence B ∉ Submodule.span ℤ (incidence '' (F : Set (Finset E))) := by
  rw [incidenceOutsideTest, decide_eq_true_eq]
  constructor
  · rintro ⟨m, w, vanish, detected⟩ belongs
    obtain ⟨f, eval⟩ := labelEval_hom _ w
    have killed : ∀ x ∈ Submodule.span ℤ (incidence '' (F : Set (Finset E))), f x = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨T, hT, rfl⟩ := hx
        exact (eval T).trans (vanish T hT)
      | zero => exact map_zero f
      | add x y hx hy px py => rw [map_add, px, py, add_zero]
      | smul a x hx px => rw [Int.smul_eq_zsmul, map_zsmul, px, zsmul_zero]
    exact detected ((eval B).symm.trans (killed _ belongs))
  · intro outside
    obtain ⟨m, ⟨p, a, prime, _, pow⟩, small, f, killed, detected⟩ :=
      bounded_incidence_separator ground B r hr hB subB size F family outside
    have pos : 0 < m := by rw [pow]; exact pow_pos prime.pos _
    let i : Fin (2 * r ^ r) := ⟨m - 1, by omega⟩
    have modEq : i.val + 1 = m := by dsimp [i]; omega
    refine ⟨i, ?_⟩
    rw [modEq]
    let w : E → ZMod m := fun e => f (incidence {e})
    have eval (T : Finset E) : ∑ e ∈ T, w e = f (incidence T) := by
      rw [← incidence_as_sum T, map_sum]
      rfl
    refine ⟨w, ?_, ?_⟩
    · intro T hT
      exact (eval T).trans (killed _ (Submodule.subset_span ⟨T, hT, rfl⟩))
    · exact fun h => detected ((eval B).symm.trans h)

/-- Test a whole coloring of an explicitly enumerated family. -/
def finiteColorTest {k : ℕ} (r : ℕ) (B : Finset E) (F : Finset (Finset E))
    (c : Finset E → Fin k) : Bool :=
  decide (∀ i : Fin k, incidenceOutsideTest r B (F.filter fun T => c T = i) = true)

theorem finiteColorTest_correct {k : ℕ} (ground B : Finset E) (r : ℕ)
    (hr : 0 < r) (hB : B.card = r) (subB : B ⊆ ground) (size : ground.card = 2 * r)
    (F : Finset (Finset E)) (family : ∀ T ∈ F, T ⊆ ground ∧ T.card = r)
    (c : Finset E → Fin k) :
    finiteColorTest r B F c = true ↔ ∀ i : Fin k,
      incidence B ∉ Submodule.span ℤ
        (incidence '' {T : Finset E | T ∈ F ∧ c T = i}) := by
  rw [finiteColorTest, decide_eq_true_eq]
  apply forall_congr'
  intro i
  have eq : ((F.filter fun T => c T = i : Finset (Finset E)) : Set (Finset E)) =
      {T | T ∈ F ∧ c T = i} := by ext T; simp
  rw [← eq]
  exact incidenceOutsideTest_correct ground B r hr hB subB size _
    (fun T hT => family T (mem_filter.mp hT).1)

end BasisExchange.P2
