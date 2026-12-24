import EqualBOrientations.PaletteRestriction

namespace EqualBOrientations

open Finset
open scoped BigOperators Classical

noncomputable section

def restrictRolePalette (k q : ℕ) :
    MvPolynomial ((Fin q × Bool) ⊕ Bool) ℕ →+* MvPolynomial ((Fin k × Bool) ⊕ Bool) ℕ :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun
    | .inl (i, b) => if hi : i.val < k then MvPolynomial.X (.inl (⟨i.val, hi⟩, b)) else 0
    | .inr b => MvPolynomial.X (.inr b)

theorem roleB_palette_restriction {V : Type*} [Fintype V]
    (arc : V → V → Bool) (source : V → Bool) {k q : ℕ} (h : k ≤ q) :
    restrictRolePalette k q (roleB arc source q) = roleB arc source k := by
  let F := restrictRolePalette k q
  let lift (f : V → Fin k) (x : V) : Fin q := (f x).castLE h
  let T (m : ℕ) (f : V → Fin m) : MvPolynomial ((Fin m × Bool) ⊕ Bool) ℕ :=
    (∏ x, MvPolynomial.X (.inl (f x, source x))) *
      ∏ x, ∏ y, if arc x y then comparisonWeight
        (MvPolynomial.X (.inr false)) (MvPolynomial.X (.inr true)) (f x) (f y) else 1
  let keep : Finset (V → Fin q) := univ.image lift
  have hlift : Function.Injective lift := by
    intro f g hf
    funext x
    exact Fin.ext (congrArg Fin.val (congrFun hf x))
  have weights (f : V → Fin k) :
      F (T q (lift f)) = T k f := by
    simp only [T, map_mul, map_prod]
    congr 1
    · apply prod_congr rfl
      intro x _
      have hx : (lift f x).val < k := (f x).isLt
      simp [F, restrictRolePalette, lift, hx]
    · apply prod_congr rfl
      intro x _
      apply prod_congr rfl
      intro y _
      cases he : arc x y with
      | false => simp [he]
      | true =>
          simp only [he, if_true, comparisonWeight]
          have hlt : lift f x < lift f y ↔ f x < f y := Iff.rfl
          have heq : lift f x = lift f y ↔ f x = f y :=
            ⟨fun ht => Fin.ext (congrArg Fin.val ht), fun ht => congrArg (Fin.castLE h) ht⟩
          simp only [hlt, heq]
          split_ifs <;> simp [F, restrictRolePalette]
  have zero_of_dropped (f : V → Fin q) (hf : f ∉ keep) : F (T q f) = 0 := by
    obtain ⟨x, hx⟩ : ∃ x, ¬ (f x).val < k := by
      by_contra! he
      let g (x : V) : Fin k := ⟨(f x).val, he x⟩
      exact hf (mem_image.mpr ⟨g, mem_univ _, funext fun _ => Fin.ext rfl⟩)
    have hz : F (MvPolynomial.X (.inl (f x, source x))) = 0 := by simp [F, restrictRolePalette, hx]
    simp only [T, map_mul, map_prod]
    rw [prod_eq_zero (mem_univ x) hz, zero_mul]
  change F (∑ f, T q f) = ∑ f, T k f
  rw [map_sum]
  calc
    _ = ∑ f ∈ keep, F (T q f) := by
      symm
      exact sum_subset (subset_univ keep) fun f _ hf => zero_of_dropped f hf
    _ = ∑ f, F (T q (lift f)) := sum_image fun _ _ _ _ he => hlift he
    _ = _ := sum_congr rfl fun f _ => weights f

structure RoleBSeries where
  atPalette (q : ℕ) : MvPolynomial ((Fin q × Bool) ⊕ Bool) ℕ
  coherent {k q : ℕ} : k ≤ q → restrictRolePalette k q (atPalette q) = atPalette k

def directedRoleBSeries {V : Type*} [Fintype V] (arc : V → V → Bool) (source : V → Bool) :
    RoleBSeries := ⟨roleB arc source, fun h => roleB_palette_restriction arc source h⟩

theorem RoleBSeries.ext_palette {a b : RoleBSeries}
    (h : ∀ q, a.atPalette q = b.atPalette q) : a = b := by
  cases a
  cases b
  cases funext h
  rfl

theorem joined_roleBSeries_reverse :
    directedRoleBSeries joinedArc joinedSource =
      directedRoleBSeries (fun x y => joinedArc y x) (fun x => !joinedSource x) :=
  RoleBSeries.ext_palette joined_roleB_reverse

theorem augmented_roleBSeries_reverse (t : ℕ) :
    directedRoleBSeries (augmentedArc (t := t)) augmentedSource =
      directedRoleBSeries (fun x y => augmentedArc (t := t) y x) (fun x => !augmentedSource x) :=
  RoleBSeries.ext_palette (augmented_roleB_reverse t)

end
end EqualBOrientations
