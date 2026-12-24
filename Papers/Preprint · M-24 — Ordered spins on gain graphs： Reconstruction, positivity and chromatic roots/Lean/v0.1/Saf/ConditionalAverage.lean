import Saf.ArticulationProduct

open scoped BigOperators
open Polynomial

namespace Saf.Articulation

variable {V L G Q : Type*} [Fintype V] [DecidableEq V] [Fintype L] [LinearOrder L]
  [Group G] [Fintype Q] [Nonempty Q] [PartialOrder Q]

/-- An unconditioned successful assignment appears in exactly
one conditional fiber, indexed by its actual root spin. -/
theorem sum_conditional_counts (A : RightAction G Q) (D : GainDigraph V L G)
    (J : Finset L) (r : V) :
    (∑ s : Q, (conditionalSuccessful A D J r s).card)=
      (successfulSubsets (successOn A D) J).card := by
  classical
  let S := successfulSubsets (successOn A D) J
  let T (q : Q) := conditionalSuccessful A D J r q
  let h (s : Q) (a : V → Q) : a∈T s ↔ a∈S ∧ a r=s := by simp [T,S,conditionalSuccessful]
  let e : (Σ q : Q, (T q : Type _)) ≃ (S : Type _) where
    toFun p := ⟨p.2.val,((h _ _).mp p.2.property).1⟩
    invFun a := ⟨a.val r,⟨a.val,(h _ _).mpr ⟨a.property,rfl⟩⟩⟩
    left_inv p := by
      obtain ⟨q,a⟩ := p
      have hq : a.val r=q := ((h _ _).mp a.property).2
      refine Sigma.ext hq ?_
      cases hq
      exact heq_of_eq (Subtype.ext rfl)
    right_inv _ := rfl
  simpa only [Fintype.card_sigma,Fintype.card_coe] using Fintype.card_congr e

theorem mean_conditionalTerm (A : RightAction G Q) (D : GainDigraph V L G)
    (J : Finset L) (r : V) (z : ℝ) :
    uniformMean (fun s => conditionalTerm A D r s z J)=
      (-1:ℝ)^(Fintype.card V-1+J.card)*z^(componentsCard D J-1)*
        ((successfulSubsets (successOn A D) J).card:ℝ)/(Fintype.card Q:ℝ)^componentsCard D J := by
  have hc : 0<componentsCard D J := Fintype.card_pos_iff.mpr ⟨Quotient.mk _ r⟩
  unfold uniformMean conditionalTerm
  dsimp only
  rw [← Finset.sum_div,← Finset.mul_sum]
  norm_cast
  rw [sum_conditional_counts A D J r,div_div,
    ← pow_succ,show componentsCard D J-1+1=componentsCard D J by omega]

/-- Averaging over the shared spin gives exactly the manuscript's
two normalized negative-variable polynomials. -/
theorem mean_conditionalValue [Nonempty V] (useDijoins : Bool)
    (A : RightAction G Q) (D : GainDigraph V L G) (r : V) (z : ℝ) :
    uniformMean (fun s => conditionalValue useDijoins A D r s z)=
      eval₂ (Rat.castHom ℝ) (-z) (if useDijoins then negativeF A D else negativeC A D) := by
  classical
  have hMean : uniformMean (fun s => conditionalValue useDijoins A D r s z)=
      ∑ J∈selections useDijoins D, uniformMean (fun s => conditionalTerm A D r s z J) := by
    unfold uniformMean conditionalValue
    rw [Finset.sum_comm,Finset.sum_div]
  rw [hMean]
  let p := fun J : Finset L => useDijoins=true → Dijoin D (↑J)
  have hNorm : (if useDijoins then negativeF A D else negativeC A D)=
      normalizedNegative D p (successOn A D) := by
    cases useDijoins <;> simp [negativeF,negativeC,p]
  rw [hNorm]
  unfold normalizedNegative
  rw [eval₂_finset_sum]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  rw [mean_conditionalTerm,eval₂_monomial]
  push_cast
  rw [neg_eq_neg_one_mul,mul_pow,pow_add]
  have hEven : (-1:ℝ)^(componentsCard D J-1)*(-1)^(componentsCard D J-1)=1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ = (-1:ℝ)^(Fintype.card V-1+J.card)*
      ((-1)^(componentsCard D J-1)*(-1)^(componentsCard D J-1))*
      z^(componentsCard D J-1)*((successfulSubsets (successOn A D) J).card:ℝ)/
        (Fintype.card Q:ℝ)^componentsCard D J := by rw [hEven,mul_one]
    _ = _ := by ring

theorem MarkedSquare.conditionalValue_F {G Q : Type*} [Group G] [Fintype Q] [Nonempty Q]
    [PartialOrder Q] [LinearOrder Saf.MarkedSquare.Edge]
    (A : RightAction G Q) (g : G) (hAnti : ∀ x y : Q, x≤y → x=y) (x : Q) (z : ℝ) :
    conditionalValue true A (Saf.MarkedSquare.square g) (.source) x z=
      4-2*z-(if A.act x g=x then 1 else 0) := by
  classical
  have hSel : selections true (Saf.MarkedSquare.square g)=Saf.MarkedSquare.dijoinSelections := by
    ext J
    simpa [selections] using (Saf.MarkedSquare.selections_exact g J).symm
  unfold conditionalValue
  rw [hSel]
  simpa only [conditionalTerm,Saf.MarkedSquare.squareTerm,Saf.MarkedSquare.vertex_card] using
    Saf.MarkedSquare.marked_F_formula A g hAnti z x

theorem MarkedSquare.conditionalValue_C {G Q : Type*} [Group G] [Fintype Q] [Nonempty Q]
    [PartialOrder Q] [LinearOrder Saf.MarkedSquare.Edge]
    (A : RightAction G Q) (g : G) (hAnti : ∀ x y : Q, x≤y → x=y) (x : Q) (z : ℝ) :
    conditionalValue false A (Saf.MarkedSquare.square g) (.source) x z=
      4-6*z+4*z^2-z^3-(if A.act x g=x then 1 else 0) := by
  classical
  simpa [conditionalValue,selections,conditionalTerm,Saf.MarkedSquare.squareTerm,Saf.MarkedSquare.vertex_card] using
    Saf.MarkedSquare.marked_C_formula A g hAnti z x

end Saf.Articulation
