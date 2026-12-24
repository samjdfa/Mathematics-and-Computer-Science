import Mathlib

namespace PmrLogGap.Ear

/-- The matching on degree-two interiors of a private path alternates.
The two end edges agree when the path has odd length. -/
theorem odd_path_patterns (selected : ℕ → Bool) (L : ℕ)
    (h : ∀ i, i+1 < L → selected (i+1) = !(selected i)) :
    ∀ i < L, selected i = if i % 2 = 0 then selected 0 else !(selected 0) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    rw [h i hi, ih (by omega)]
    by_cases hm : i % 2 = 0
    · have hn : (i+1)%2 ≠ 0 := by omega
      simp [hm,hn]
    · have hn : (i+1)%2 = 0 := by omega
      simp [hm,hn]

theorem odd_end_edges_agree (selected : ℕ → Bool) (L : ℕ) (hodd : L%2 = 1)
    (h : ∀ i, i+1 < L → selected (i+1) = !(selected i)) :
    selected (L-1) = selected 0 := by
  rw [odd_path_patterns selected L h _ (by omega), if_pos (by omega)]

/-- A simple cycle using any edge of a degree-two path traverses the
whole path: at each interior both incident edges are used or neither. -/
theorem cycle_uses_whole_path (used : ℕ → Bool) (L : ℕ)
    (h : ∀ i, i+1 < L → used i = used (i+1)) {j : ℕ} (hj : j < L)
    (hu : used j = true) : ∀ i < L, used i = true := by
  have he (i : ℕ) (hi : i < L) : used i = used 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (h i hi).symm.trans (ih (by omega))
  intro i hi
  exact (he i hi).trans ((he j hj).symm.trans hu)

variable {X : Type*}

/-- Capped reachability in a weighted flip system. Only admissible
individual flips can be used in a route. -/
def CapRoute (flip : X → X → ℕ → Prop) (C : ℕ) :=
  Relation.ReflTransGen (fun x y => ∃ c ≤ C, flip x y c)

theorem cap_mono {flip : X → X → ℕ → Prop} {c C : ℕ} (hc : c ≤ C) {x y : X}
    (h : CapRoute flip c x y) : CapRoute flip C x y := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨k,hk,hf⟩ := hs
    exact ih.tail ⟨k,hk.trans hc,hf⟩

private theorem cap_reverse {flip : X → X → ℕ → Prop}
    (hsym : ∀ x y k, flip x y k → flip y x k) {C : ℕ} {x y : X}
    (h : CapRoute flip C x y) : CapRoute flip C y x := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨k,hk,hf⟩ := hs
    exact (Relation.ReflTransGen.single ⟨k,hk,hsym _ _ _ hf⟩).trans ih

/-- The bottleneck calculation for a long return path. Its matching
pattern can only change at a crossing flip, and within each pattern
the smaller core has a route of cost at most m. -/
theorem pattern_bottlenecks (flip : X → X → ℕ → Prop) (pattern : X → Bool)
    (m D : ℕ) (hm : m ≤ D)
    (hsym : ∀ x y k, flip x y k → flip y x k)
    (hsame : ∀ x y, pattern x = pattern y → CapRoute flip m x y)
    (hlower : ∀ x y k, flip x y k → pattern x ≠ pattern y → D ≤ k)
    (cross : ∃ x y, pattern x ≠ pattern y ∧ flip x y D) :
    (∀ x y, CapRoute flip D x y) ∧
      (∀ x y, pattern x ≠ pattern y → ∀ k, CapRoute flip k x y ↔ D ≤ k) := by
  obtain ⟨a,b,hab,hflip⟩ := cross
  have hbridge : CapRoute flip D a b := Relation.ReflTransGen.single ⟨D,le_rfl,hflip⟩
  have hall (x y : X) : CapRoute flip D x y := by
    by_cases hxy : pattern x = pattern y
    · exact cap_mono hm (hsame _ _ hxy)
    · by_cases hxa : pattern x = pattern a
      · have hyb : pattern y = pattern b := by
          cases hx : pattern x <;> cases hy : pattern y <;>
            cases ha : pattern a <;> cases hb : pattern b <;> simp_all
        exact (cap_mono hm (hsame _ _ hxa)).trans (hbridge.trans (cap_mono hm (hsame _ _ hyb.symm)))
      · have hxb : pattern x = pattern b := by
          cases hx : pattern x <;> cases ha : pattern a <;> cases hb : pattern b <;> simp_all
        have hya : pattern y = pattern a := by
          cases hx : pattern x <;> cases hy : pattern y <;> cases ha : pattern a <;> simp_all
        exact (cap_mono hm (hsame _ _ hxb)).trans
          ((cap_reverse hsym hbridge).trans (cap_mono hm (hsame _ _ hya.symm)))
  refine ⟨hall,fun x y hxy k => ⟨?_,fun hk => cap_mono hk (hall x y)⟩⟩
  intro h
  by_contra H
  have sameRoute {x y : X} (p : CapRoute flip k x y) : pattern x = pattern y := by
    induction p with
    | refl => rfl
    | tail _ hs ih =>
      obtain ⟨c,hc,hf⟩ := hs
      apply ih.trans
      by_contra hn
      exact H ((hlower _ _ _ hf hn).trans hc)
  exact hxy (sameRoute h)

end PmrLogGap.Ear
