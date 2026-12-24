import P1_PrescribedSubsets.Proofs.FiveTrades
import Mathlib.Tactic.LinearCombination

/-! The two minor tests for each row of the five-trade table. -/
namespace BasisExchange.P1.BinaryTypes.FiveTrades

open Set Matroid Represented Coordinates Minors Serial

def prefix {n : ℕ} (hn : n ≤ 4) (i : Fin n) : Fin 4 :=
  ⟨i.val, i.isLt.trans_le hn⟩

def outputs {n : ℕ} (hn : n ≤ 4) (p : Fin n → Type4) (i j : Fin n) : F :=
  (p i).1 (prefix hn j)

def rows {n : ℕ} (hn : n ≤ 4) (p : Fin n → Type4) (i j : Fin n) : F :=
  (p i).2 (prefix hn j)

def trade₁ (d : Type4) : Fin 1 → Type4 := ![d]
def trade₂ (d : Type4) : Fin 2 → Type4 := ![d, p₁]
def trade₃ (d : Type4) : Fin 3 → Type4 := ![d, p₁, f₁]
def trade₄ : Fin 3 → Type4 := ![p₂, p₁, f₁]
def trade₅ : Fin 4 → Type4 := ![p₂, p₁, f₁, g₃]

def BothIndependent {n : ℕ} (hn : n ≤ 4) (p : Fin n → Type4) : Prop :=
  LinearIndependent F (outputs hn p) ∧ LinearIndependent F (rows hn p)

private theorem coeff_eq {n : ℕ} {a : Fin n → Fin n → F} {c : Fin n → F}
    (h : ∑ i, c i • a i = 0) (j : Fin n) : ∑ i, c i * a i j = 0 := by
  have hj := congrFun h j
  rw [Finset.sum_apply] at hj
  simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hj

theorem trade₁_independent {d : Type4} (hu : d.1 = u123 ∨ d.1 = u124)
    (hv : d.2 = v12 ∨ d.2 = v134) :
    BothIndependent (by decide) (trade₁ d) := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    rcases hu with hu | hu <;>
      simpa [outputs, prefix, trade₁, hu, u123, u124, Fin.sum_univ_succ] using coeff_eq hc 0
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    rcases hv with hv | hv <;>
      simpa [rows, prefix, trade₁, hv, v12, v134, Fin.sum_univ_succ] using coeff_eq hc 0

theorem trade₂_independent {d : Type4} (hu : d.1 = u123 ∨ d.1 = u124)
    (hv : d.2 = v12 ∨ d.2 = v134) :
    BothIndependent (by decide) (trade₂ d) := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h₀ : c 0 + c 1 = 0 := by
      rcases hu with hu | hu <;>
        simpa [outputs, prefix, trade₂, hu, u123, u124, p₁, e, Fin.sum_univ_succ] using coeff_eq hc 0
    have h₁ : c 0 = 0 := by
      rcases hu with hu | hu <;>
        simpa [outputs, prefix, trade₂, hu, u123, u124, p₁, e, Fin.sum_univ_succ] using coeff_eq hc 1
    fin_cases i
    · exact h₁
    · linear_combination h₀ - h₁
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h₀ : c 0 = 0 := by
      rcases hv with hv | hv <;>
        simpa [rows, prefix, trade₂, hv, v12, v134, p₁, v234, Fin.sum_univ_succ] using coeff_eq hc 0
    fin_cases i
    · exact h₀
    · have h₁ := coeff_eq hc 1
      rcases hv with hv | hv <;>
        simpa [rows, prefix, trade₂, hv, v12, v134, p₁, v234, Fin.sum_univ_succ, h₀] using h₁

theorem trade₃_independent {d : Type4} (hu : d.1 = u123 ∨ d.1 = u124)
    (hv : d.2 = v12 ∨ d.2 = v134) :
    BothIndependent (by decide) (trade₃ d) := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h₁ : c 0 = 0 := by
      rcases hu with hu | hu <;>
        simpa [outputs, prefix, trade₃, hu, u123, u124, p₁, f₁, e, u34,
          Fin.sum_univ_succ] using coeff_eq hc 1
    fin_cases i
    · exact h₁
    · rcases hu with hu | hu <;>
        simpa [outputs, prefix, trade₃, hu, u123, u124, p₁, f₁, e, u34,
          Fin.sum_univ_succ, h₁] using coeff_eq hc 0
    · rcases hu with hu | hu <;>
        simpa [outputs, prefix, trade₃, hu, u123, u124, p₁, f₁, e, u34,
          Fin.sum_univ_succ, h₁] using coeff_eq hc 2
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h₀ : c 0 + c 2 = 0 := by
      rcases hv with hv | hv <;>
        simpa [rows, prefix, trade₃, hv, v12, v134, p₁, v234, f₁, e,
          Fin.sum_univ_succ] using coeff_eq hc 0
    have h₁ : c 1 = 0 := by
      rcases hv with hv | hv
      · simpa [rows, prefix, trade₃, hv, v12, p₁, v234, f₁, e,
          Fin.sum_univ_succ] using coeff_eq hc 2
      · simpa [rows, prefix, trade₃, hv, v134, p₁, v234, f₁, e,
          Fin.sum_univ_succ] using coeff_eq hc 1
    have hd : c 0 = 0 := by
      rcases hv with hv | hv
      · simpa [rows, prefix, trade₃, hv, v12, p₁, v234, f₁, e,
          Fin.sum_univ_succ, h₁] using coeff_eq hc 1
      · simpa [rows, prefix, trade₃, hv, v134, p₁, v234, f₁, e,
          Fin.sum_univ_succ, h₁] using coeff_eq hc 2
    fin_cases i
    · exact hd
    · exact h₁
    · linear_combination h₀ - hd

theorem trade₄_independent : BothIndependent (by decide) trade₄ := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    · simpa [outputs, prefix, trade₄, p₁, p₂, f₁, e, u34, Fin.sum_univ_succ] using coeff_eq hc 1
    · simpa [outputs, prefix, trade₄, p₁, p₂, f₁, e, u34, Fin.sum_univ_succ] using coeff_eq hc 0
    · simpa [outputs, prefix, trade₄, p₁, p₂, f₁, e, u34, Fin.sum_univ_succ] using coeff_eq hc 2
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h₀ := coeff_eq hc 0
    have h₁ := coeff_eq hc 1
    have h₂ := coeff_eq hc 2
    simp [rows, prefix, trade₄, p₁, p₂, f₁, e, v134, v234, Fin.sum_univ_succ] at h₀ h₁ h₂
    fin_cases i
    · linear_combination h₂ - h₁
    · exact h₁
    · linear_combination h₀ - h₂ + h₁

theorem trade₅_independent : BothIndependent (by decide) trade₅ := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h₀ := coeff_eq hc 0
    have h₁ := coeff_eq hc 1
    have h₂ := coeff_eq hc 2
    have h₃ := coeff_eq hc 3
    simp [outputs, prefix, trade₅, p₁, p₂, f₁, g₃, e, u34, u124,
      Fin.sum_univ_succ] at h₀ h₁ h₂ h₃
    fin_cases i
    · linear_combination h₁ - h₃ + h₂
    · linear_combination h₀ - h₃ + h₂
    · exact h₂
    · linear_combination h₃ - h₂
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h₀ := coeff_eq hc 0
    have h₁ := coeff_eq hc 1
    have h₂ := coeff_eq hc 2
    have h₃ := coeff_eq hc 3
    simp [rows, prefix, trade₅, p₁, p₂, f₁, g₃, e, v134, v234, Fin.sum_univ_succ] at h₀ h₁ h₂ h₃
    fin_cases i
    · linear_combination h₃ - h₁
    · exact h₁
    · linear_combination h₀ - h₃ + h₁
    · linear_combination h₂ - h₃

open scoped Classical in
/-- If the indexed two coefficient families are independent, their
ranges can be exchanged. Coordinate indices and partner indices can
have any common finite order. -/
theorem good_of_indexed_minors {E V : Type} [Fintype E] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {v : E → V} {A B : Set E} {f g : E → V →ₗ[F] F}
    (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hf : Coord F v A f) (hg : Coord F v B g)
    {n : ℕ} (a b : Fin n → E) (hia : Function.Injective a)
    (hA : range a ⊆ A \ B) (hB : range b ⊆ B \ A)
    (hU : LinearIndependent F (fun i j => f (a j) (v (b i))))
    (hV : LinearIndependent F (fun i j => g (b i) (v (a j)))) :
    Good (VM F v) A B (range a) (range b) := by
  have hib : Function.Injective b := by
    intro i j he
    apply hU.injective
    simp only [he]
  let ea : Fin n ≃ range a := Equiv.ofInjective a hia
  let eb : Fin n ≃ range b := Equiv.ofInjective b hib
  have hc : (range a).ncard = (range b).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (ea.symm.trans eb)
  apply (two_minors ha hb hf hg hA hB hc).mpr
  have hu : LinearIndependent F (fun i : range b => out v f (range a) i.val) := by
    have hh := hU.comp eb.symm eb.symm.injective
    apply (hh.map' (LinearMap.pi fun j => LinearMap.proj (ea.symm j)) ?_).congr
    · intro i
      funext j
      have ha' := congrArg Subtype.val (ea.apply_symm_apply j)
      have hb' := congrArg Subtype.val (eb.apply_symm_apply i)
      change f (a (ea.symm j)) (v (b (eb.symm i))) = f j.val (v i.val)
      simpa only using congrArg₂ (fun x y => f x (v y)) ha' hb'
    · rw [LinearMap.ker_eq_bot']
      intro w hw
      funext i
      simpa only [LinearMap.pi_apply, LinearMap.proj_apply, Pi.zero_apply, ea.symm_apply_apply]
        using congrFun hw (ea i)
  have hv : LinearIndependent F (fun i : range b => row v g (range a) i.val) := by
    have hh := hV.comp eb.symm eb.symm.injective
    apply (hh.map' (LinearMap.pi fun j => LinearMap.proj (ea.symm j)) ?_).congr
    · intro i
      funext j
      have ha' := congrArg Subtype.val (ea.apply_symm_apply j)
      have hb' := congrArg Subtype.val (eb.apply_symm_apply i)
      change g (b (eb.symm i)) (v (a (ea.symm j))) = g i.val (v j.val)
      simpa only using congrArg₂ (fun x y => g y (v x)) ha' hb'
    · rw [LinearMap.ker_eq_bot']
      intro w hw
      funext i
      simpa only [LinearMap.pi_apply, LinearMap.proj_apply, Pi.zero_apply, ea.symm_apply_apply]
        using congrFun hw (ea i)
  exact ⟨indep_left hc hu, indep_right hv⟩

end BasisExchange.P1.BinaryTypes.FiveTrades
