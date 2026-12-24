import EqualBOrientations.AlternatingConsequences

namespace EqualBOrientations

open Finset
open scoped BigOperators Classical

noncomputable section

/-- Set color variables outside the smaller initial palette to zero
and keep the ascent and tie variables. -/
def restrictPalette (k q : ℕ) :
    MvPolynomial (Fin q ⊕ Bool) ℕ →+* MvPolynomial (Fin k ⊕ Bool) ℕ :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun
    | .inl i => if hi : i.val < k then MvPolynomial.X (.inl ⟨i.val, hi⟩) else 0
    | .inr b => MvPolynomial.X (.inr b)

theorem finiteB_palette_restriction {V : Type*} [Fintype V] (arc : V → V → Bool)
    {k q : ℕ} (h : k ≤ q) :
    restrictPalette k q (finiteB arc q) = finiteB arc k := by
  let F := restrictPalette k q
  let liftColor : (V → Fin k) → V → Fin q := fun f x => (f x).castLE h
  have injective : Function.Injective liftColor := by
    intro u v e
    funext x
    exact Fin.ext (congrArg Fin.val (congrFun e x))
  let Tq (f : V → Fin q) : MvPolynomial (Fin q ⊕ Bool) ℕ :=
    (∏ x, MvPolynomial.X (.inl (f x))) *
      ∏ x, ∏ y, if arc x y then comparisonWeight
        (MvPolynomial.X (.inr false)) (MvPolynomial.X (.inr true)) (f x) (f y) else 1
  let Tk (f : V → Fin k) : MvPolynomial (Fin k ⊕ Bool) ℕ :=
    (∏ x, MvPolynomial.X (.inl (f x))) *
      ∏ x, ∏ y, if arc x y then comparisonWeight
        (MvPolynomial.X (.inr false)) (MvPolynomial.X (.inr true)) (f x) (f y) else 1
  let inside : Finset (V → Fin q) := univ.image liftColor
  have oldWeight (f : V → Fin k) :
      F (Tq (liftColor f)) = Tk f := by
    simp only [Tq, Tk, map_mul, map_prod]
    congr 1
    · apply prod_congr rfl
      intro x _
      have he : ((liftColor f) x).val < k := (f x).isLt
      simp [F, restrictPalette, liftColor, he]
    · apply prod_congr rfl
      intro x _
      apply prod_congr rfl
      intro y _
      rcases Bool.eq_false_or_eq_true (arc x y) with ha | ha
      · simp [ha]
      · simp only [ha, if_true, comparisonWeight]
        have hlt : (liftColor f x < liftColor f y) ↔ f x < f y := Iff.rfl
        have heq : (liftColor f x = liftColor f y) ↔ f x = f y := by
          constructor
          · intro he
            exact Fin.ext (congrArg Fin.val he)
          · exact fun he => congrArg (Fin.castLE h) he
        simp only [hlt, heq]
        split_ifs <;> simp [F, restrictPalette]
  have outsideZero (f : V → Fin q) (hf : f ∉ inside) : F (Tq f) = 0 := by
    have outside : ∃ x, ¬ (f x).val < k := by
      by_contra! h
      let g (x : V) : Fin k := ⟨(f x).val, h x⟩
      exact hf (mem_image.mpr ⟨g, mem_univ _, funext fun x => Fin.ext rfl⟩)
    obtain ⟨x, hx⟩ := outside
    simp only [Tq, map_mul, map_prod]
    have hx0 : F (MvPolynomial.X (.inl (f x))) = 0 := by
      simp [F, restrictPalette, hx]
    rw [prod_eq_zero (mem_univ x) hx0, zero_mul]
  change F (∑ f, Tq f) = ∑ f, Tk f
  rw [map_sum]
  calc
    _ = ∑ f ∈ inside, F (Tq f) := by
      symm
      exact sum_subset (subset_univ inside) (fun f _ hf => outsideZero f hf)
    _ = ∑ f, F (Tq (liftColor f)) := sum_image (fun _ _ _ _ he => injective he)
    _ = _ := sum_congr rfl fun f _ => oldWeight f

/-- Finite-palette presentation of the B-series: each monomial
involves finitely many colors, and restriction specializes its
coefficients consistently across palettes. -/
structure BSeries where
  atPalette (q : ℕ) : MvPolynomial (Fin q ⊕ Bool) ℕ
  coherent {k q : ℕ} : k ≤ q → restrictPalette k q (atPalette q) = atPalette k

def directedBSeries {V : Type*} [Fintype V] (arc : V → V → Bool) : BSeries :=
  ⟨finiteB arc, fun h => finiteB_palette_restriction arc h⟩

theorem BSeries.ext_palette {a b : BSeries} (h : ∀ q, a.atPalette q = b.atPalette q) : a = b := by
  cases a
  cases b
  cases funext h
  rfl

theorem dense_BSeries_eq {r s : ℕ} (d e : Fin r → Bool) :
    directedBSeries (denseArc (s := s) d) = directedBSeries (denseArc (s := s) e) :=
  BSeries.ext_palette (dense_finiteB_eq d e)

theorem joined_BSeries_reverse :
    directedBSeries joinedArc = directedBSeries (fun x y => joinedArc y x) :=
  BSeries.ext_palette joined_finiteB_reverse

theorem augmented_BSeries_reverse (t : ℕ) :
    directedBSeries (augmentedArc (t := t)) = directedBSeries (fun x y => augmentedArc (t := t) y x) :=
  BSeries.ext_palette (augmented_finiteB_reverse t)

end
end EqualBOrientations
