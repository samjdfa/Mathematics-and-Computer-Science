import EqualBOrientations.AlternatingMain

namespace EqualBOrientations

open Finset
open scoped BigOperators Classical

noncomputable section

/-- Specializing the independent source/sink variables gives the
ordinary B-polynomial, with the two arc variables left free. -/
theorem roleB_forget_roles {V : Type*} [Fintype V]
    (arc : V → V → Bool) (source : V → Bool) (q : ℕ) :
    MvPolynomial.rename (Sum.map Prod.fst (fun b : Bool => b)) (roleB arc source q) =
      finiteB arc q := by
  let F : MvPolynomial ((Fin q × Bool) ⊕ Bool) ℕ →ₐ[ℕ]
      MvPolynomial (Fin q ⊕ Bool) ℕ :=
    MvPolynomial.rename (Sum.map Prod.fst (fun b : Bool => b))
  have edge (c d : Fin q) :
      F (comparisonWeight (MvPolynomial.X (.inr false)) (MvPolynomial.X (.inr true)) c d) =
        comparisonWeight (MvPolynomial.X (.inr false)) (MvPolynomial.X (.inr true)) c d := by
    unfold comparisonWeight
    split_ifs <;> simp [F]
  unfold roleB finiteB colorPartition
  change F _ = _
  simp only [map_sum, map_mul, map_prod]
  apply sum_congr rfl
  intro f _
  congr 1
  · apply prod_congr rfl
    intro x _
    simp [F]
  · apply prod_congr rfl
    intro x _
    apply prod_congr rfl
    intro y _
    cases h : arc x y <;> simp [h, edge]

theorem joined_finiteB_reverse (q : ℕ) :
    finiteB joinedArc q = finiteB (fun x y => joinedArc y x) q := by
  rw [← roleB_forget_roles joinedArc joinedSource,
    ← roleB_forget_roles (fun x y => joinedArc y x) (fun x => !joinedSource x),
    joined_roleB_reverse]

theorem augmented_finiteB_reverse (t q : ℕ) :
    finiteB (augmentedArc (t := t)) q = finiteB (fun x y => augmentedArc (t := t) y x) q := by
  rw [← roleB_forget_roles (augmentedArc (t := t)) augmentedSource,
    ← roleB_forget_roles (fun x y => augmentedArc (t := t) y x) (fun x => !augmentedSource x),
    augmented_roleB_reverse]

/-- For a simple alternating orientation, the directed arcs index
each unordered edge exactly once. An arbitrary finite vertex order
gives its canonical pair representative. -/
theorem alternating_arcNumber_eq_edgeNumber {V : Type*} [Fintype V] [LinearOrder V]
    (arc adj : V → V → Bool) (source : V → Bool)
    (hrole : ∀ x y, arc x y = true → source x = true ∧ source y = false)
    (hunder : ∀ x y, (arc x y || arc y x) = adj x y) :
    arcNumber arc = ((univ : Finset (V × V)).filter fun e => e.1 < e.2 ∧ adj e.1 e.2 = true).card := by
  let A := (univ : Finset (V × V)).filter fun e => arc e.1 e.2 = true
  let E := (univ : Finset (V × V)).filter fun e => e.1 < e.2 ∧ adj e.1 e.2 = true
  let canon (e : V × V) := if e.1 < e.2 then e else (e.2, e.1)
  have one (x y : V) (h : arc x y = true) : arc y x = false := by
    cases he : arc y x with
    | false => rfl
    | true =>
        exact (Bool.true_ne_false ((hrole _ _ h).1.symm.trans (hrole _ _ he).2)).elim
  have proper (x y : V) (h : arc x y = true) : x ≠ y := by
    rintro rfl
    exact Bool.true_ne_false ((hrole _ _ h).1.symm.trans (hrole _ _ h).2)
  have maps (e : V × V) (he : e ∈ A) : canon e ∈ E := by
    rcases e with ⟨x, y⟩
    have ha := (mem_filter.mp he).2
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rcases lt_or_gt_of_ne (proper _ _ ha) with h | h
    · simpa [canon, h, ← hunder, ha]
    · have hn := not_lt.mpr h.le
      simpa [canon, hn, h, ← hunder, ha]
  have inj (e : V × V) (he : e ∈ A) (f : V × V) (hf : f ∈ A) (h : canon e = canon f) :
      e = f := by
    rcases e with ⟨x, y⟩
    rcases f with ⟨z, w⟩
    have ha := (mem_filter.mp he).2
    have hb := (mem_filter.mp hf).2
    by_cases hx : x < y <;> by_cases hz : z < w <;> simp [canon, hx, hz] at h
    · exact Prod.ext h.1 h.2
    · obtain ⟨rfl, rfl⟩ := h
      rw [one _ _ ha] at hb
      contradiction
    · obtain ⟨rfl, rfl⟩ := h
      rw [one _ _ ha] at hb
      contradiction
    · exact Prod.ext h.2 h.1
  have cover : A.image canon = E := by
    ext ⟨x, y⟩
    constructor
    · intro h
      obtain ⟨e, he, rfl⟩ := mem_image.mp h
      exact maps e he
    · intro h
      obtain ⟨hlt, hadj⟩ := (mem_filter.mp h).2
      have h : arc x y = true ∨ arc y x = true := by simpa [← hunder, Bool.or_eq_true] using hadj
      rcases h with h | h
      · exact mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_univ _, h⟩, by simp [canon, hlt]⟩
      · exact mem_image.mpr ⟨(y, x), mem_filter.mpr ⟨mem_univ _, h⟩, by simp [canon, not_lt.mpr hlt.le]⟩
  change A.card = E.card
  rw [← cover, card_image_of_injOn]
  intro e he f hf h
  exact inj e he f hf h

/-- The two alternating roles rule out directed paths of length two. -/
theorem alternating_no_two_arcs {V : Type*} (arc : V → V → Bool) (source : V → Bool)
    (hrole : ∀ x y, arc x y = true → source x = true ∧ source y = false)
    (x y z : V) (hxy : arc x y = true) (hyz : arc y z = true) : False :=
  Bool.false_ne_true ((hrole _ _ hxy).2.symm.trans (hrole _ _ hyz).1)

end
end EqualBOrientations
