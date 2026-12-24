import P1_PrescribedSubsets.Proofs.TemplateWalk

/-! The canonical Appendix A template gives the two-plane obstruction. -/
namespace BasisExchange.P1.BinaryTypes.FiveTrades

open Set Submodule Matroid Represented Coordinates Minors Serial Cut

noncomputable section
open scoped Classical

private def leftGenerators : Fin 2 → Coord4 := ![u34,u124]
private def rightGenerators : Fin 2 → Coord4 := ![v12,v134]

private theorem leftGenerators_indep : LinearIndependent F leftGenerators := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have h₀ := congrFun h 0
  have h₂ := congrFun h 2
  simp [leftGenerators, u34, u124, Finset.sum_apply, smul_eq_mul, Fin.sum_univ_succ] at h₀ h₂
  fin_cases i
  · exact h₂
  · exact h₀

private theorem rightGenerators_indep : LinearIndependent F rightGenerators := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  simp [rightGenerators, v12, v134, Finset.sum_apply, smul_eq_mul, Fin.sum_univ_succ] at h₁ h₂
  fin_cases i
  · exact h₁
  · exact h₂

variable {E : Type} {X : Set E}

private def transport (a : Fin 4 ≃ X) : Coord4 →ₗ[F] (X → F) :=
  LinearMap.pi fun j => LinearMap.proj (a.symm j)

private theorem transport_injective (a : Fin 4 ≃ X) : Function.Injective (transport a) := by
  intro u v h
  funext i
  have he := congrFun h (a i)
  simpa [transport] using he

def leftPlane (a : Fin 4 ≃ X) : Submodule F (X → F) :=
  span F (range (transport a ∘ leftGenerators))

def rightPlane (a : Fin 4 ≃ X) : Submodule F (X → F) :=
  span F (range (transport a ∘ rightGenerators))

theorem leftPlane_dim (a : Fin 4 ≃ X) : Module.finrank F (leftPlane a) = 2 := by
  have h := leftGenerators_indep.map' (transport a) (LinearMap.ker_eq_bot.mpr (transport_injective a))
  simpa [leftPlane] using finrank_span_eq_card h

theorem rightPlane_dim (a : Fin 4 ≃ X) : Module.finrank F (rightPlane a) = 2 := by
  have h := rightGenerators_indep.map' (transport a) (LinearMap.ker_eq_bot.mpr (transport_injective a))
  simpa [rightPlane] using finrank_span_eq_card h

private theorem u34_mem (a : Fin 4 ≃ X) : transport a u34 ∈ leftPlane a :=
  subset_span ⟨0,rfl⟩

private theorem u124_mem (a : Fin 4 ≃ X) : transport a u124 ∈ leftPlane a :=
  subset_span ⟨1,rfl⟩

private theorem u123_mem (a : Fin 4 ≃ X) : transport a u123 ∈ leftPlane a := by
  have he : u123 = u34 + u124 := by
    funext i
    fin_cases i <;> rfl
  rw [he, map_add]
  exact add_mem (u34_mem a) (u124_mem a)

private theorem v12_mem (a : Fin 4 ≃ X) : transport a v12 ∈ rightPlane a :=
  subset_span ⟨0,rfl⟩

private theorem v134_mem (a : Fin 4 ≃ X) : transport a v134 ∈ rightPlane a :=
  subset_span ⟨1,rfl⟩

private theorem v234_mem (a : Fin 4 ≃ X) : transport a v234 ∈ rightPlane a := by
  have he : v234 = v12 + v134 := by
    funext i
    fin_cases i <;> rfl
  rw [he, map_add]
  exact add_mem (v12_mem a) (v134_mem a)

theorem template_plane_condition (a : Fin 4 ≃ X) {p : Type4} (hp : p ∈ template) :
    (transport a p.1 ∈ leftPlane a ∨ transport a p.2 ∈ rightPlane a) ∧
      ∀ j, p.1 j ≠ 0 → p.2 j ≠ 0 →
        transport a p.1 ∈ leftPlane a ∧ transport a p.2 ∈ rightPlane a := by
  simp only [template, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst p
  all_goals
    constructor
    · simp [p₁, p₂, f₁, f₂, g₃, u34_mem, u124_mem, u123_mem, v12_mem, v134_mem, v234_mem]
    · intro j
      fin_cases j <;> simp [p₁, p₂, f₁, f₂, g₃, e, u34_mem, u124_mem, u123_mem,
        v12_mem, v134_mem, v234_mem, u34, u124, u123, v12, v134, v234]

variable {V : Type} [Fintype E] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {v : E → V} {A B : Set E} {f g : E → V →ₗ[F] F}

/-- The explicit template implies the matroid obstruction without any
finite-search hypothesis. -/
theorem separated_of_template
    (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hf : Coord F v A f) (hg : Coord F v B g) (hx : X ⊆ A \ B) (a : Fin 4 ≃ X)
    (ht : ∀ p ∈ readSupport v f g (fun i => (a i).val) A B, p ∈ template) :
    Separated (VM F v) A B X ∧ ¬ OrderedExchange (VM F v) A B X := by
  have hcard : X.ncard = 4 := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr a]
    simp
  apply Appendix.template_failure ha hb hf hg hx hcard
    (leftPlane a) (rightPlane a) (leftPlane_dim a) (rightPlane_dim a)
  intro b hb' hu hv
  let p := readType v f g (fun i => (a i).val) b
  have hU : transport a p.1 = out v f X b := by
    funext j
    change f (a (a.symm j)).val (v b) = _
    rw [a.apply_symm_apply]
    rfl
  have hV : transport a p.2 = row v g X b := by
    funext j
    change g b (v (a (a.symm j)).val) = _
    rw [a.apply_symm_apply]
    rfl
  have hmem : p ∈ readSupport v f g (fun i => (a i).val) A B := by
    refine ⟨b,hb',rfl,?_,?_⟩
    · intro he
      exact hu (hU.symm.trans (by rw [he, map_zero]))
    · intro he
      exact hv (hV.symm.trans (by rw [he, map_zero]))
  have hh := template_plane_condition a (ht p hmem)
  rw [hU,hV] at hh
  refine ⟨hh.1, ?_⟩
  intro j hj hk
  apply hh.2 (a.symm j)
  · simpa only [← hU] using hj
  · simpa only [← hV] using hk

end
end BasisExchange.P1.BinaryTypes.FiveTrades
