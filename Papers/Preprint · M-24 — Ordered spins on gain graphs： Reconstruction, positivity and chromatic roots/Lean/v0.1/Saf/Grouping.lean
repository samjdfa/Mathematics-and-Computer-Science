import Saf.Switching

open scoped BigOperators

namespace Saf

variable {V E G Q : Type*} [Group G] [PartialOrder Q]

private theorem GainWalk.tied {D : GainDigraph V E G} {B : Set E} {x y : V}
    {g : G} {n : ℕ} (h : GainWalk D B x y g n) {T : Type*} (f : V → T) (hf : Ties D B f) :
    f x = f y := by
  induction h with
  | nil => rfl
  | @cons e y g n he p ih => exact (hf e he).trans ih

theorem core_eq_of_same_order (D : GainDigraph V E G) (A B : Set E) (rank : V → ℕ)
    (hr : ∀ e, rank (D.tail e) < rank (D.head e))
    (hsimple : ∀ e f, D.tail e = D.tail f → D.head e = D.head f → e = f)
    (h : ∀ x y, LiftLess D A x y ↔ LiftLess D B x y) : core D A = core D B := by
  have one {S T : Set E} (h : ∀ x y, LiftLess D S x y ↔ LiftLess D T x y) :
      core D S ⊆ core D T := by
    intro e he
    have hc := (closure_by_paths D S T rank hr hsimple).mp h
    have ht := hc.1 he
    have hs := (lift_cover_iff_no_shortcut D S e he.1 1).mpr he.2
    apply And.intro ht
    apply (lift_cover_iff_no_shortcut D T e ht 1).mp
    refine ⟨(h _ _).mp hs.1, ?_⟩
    rintro ⟨z,hz₁,hz₂⟩
    exact hs.2 ⟨z,(h _ _).mpr hz₁,(h _ _).mpr hz₂⟩
  exact Set.Subset.antisymm (one h) (one (fun x y => (h x y).symm))

section Finite

variable [Fintype E] [DecidableEq E]

noncomputable def coreFin (D : GainDigraph V E G) (S : Finset E) : Finset E := by
  classical
  exact S.filter (fun e => ¬ BalancedShortcut D (↑S) e)

@[simp] theorem coe_coreFin (D : GainDigraph V E G) (S : Finset E) :
    (↑(coreFin D S) : Set E) = core D (↑S) := by
  ext e
  simp [coreFin, core]

noncomputable def impliedOmissions (D : GainDigraph V E G) (B : Finset E) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => e ∉ B ∧ BalancedShortcut D (↑B) e)

theorem coreFin_fiber (D : GainDigraph V E G) (rank : V → ℕ)
    (hr : ∀ e, rank (D.tail e) < rank (D.head e))
    (hsimple : ∀ e f, D.tail e = D.tail f → D.head e = D.head f → e = f)
    (S B : Finset E) (hb : Reduced D (↑B)) :
    coreFin D S = B ↔ B ⊆ S ∧ S \ B ⊆ impliedOmissions D B := by
  classical
  have hredCore : core D (↑B) = (↑B : Set E) := by
    ext e
    exact ⟨fun h => h.1, fun h => ⟨h,hb e h⟩⟩
  constructor
  · intro he
    have hc : core D (↑S) = (↑B : Set E) := by rw [← coe_coreFin,he]
    have horder (x y : V × G) : LiftLess D (↑B) x y ↔ LiftLess D (↑S) x y := by
      rw [← hc]
      exact core_order D (↑S) rank hr x y
    have hf := (closure_by_paths D (↑B) (↑S) rank hr hsimple).mp horder
    rw [hredCore] at hf
    refine ⟨hf.1, ?_⟩
    intro e he'
    obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp he'
    rcases hf.2 hs with hB | hshort
    · exact (hn hB).elim
    · simp [impliedOmissions,hn,hshort]
  · rintro ⟨h₁,h₂⟩
    have horder := (closure_by_paths D (↑B) (↑S) rank hr hsimple).mpr (by
      rw [hredCore]
      refine ⟨h₁,?_⟩
      intro e he
      by_cases hB : e ∈ B
      · exact Or.inl hB
      · have hc := h₂ (Finset.mem_sdiff.mpr ⟨he,hB⟩)
        have hshort : BalancedShortcut D (↑B) e := by
          simpa [impliedOmissions,hB] using hc
        exact Or.inr hshort)
    have he := core_eq_of_same_order D (↑S) (↑B) rank hr hsimple
      (fun x y => (horder x y).symm)
    rw [hredCore] at he
    ext e
    change e ∈ (↑(coreFin D S) : Set E) ↔ e ∈ (↑B : Set E)
    rw [coe_coreFin,he]

/-- The selected assignments do not change when the selected arc set
gets replaced by its cover arcs. This includes positions, copies and
level ties, not just the underlying base-spin constraints. -/
theorem selectedCount_core [Fintype V] [Fintype Q] (A : RightAction G Q)
    (D : GainDigraph V E G) (rank : V → ℕ)
    (hr : ∀ e, rank (D.tail e) < rank (D.head e))
    (S : Finset E) (ℓ k m : ℕ) :
    selectedCount A D false ℓ k m S = selectedCount A D false ℓ k m (coreFin D S) := by
  classical
  unfold selectedCount
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hf, hs⟩
    exact ⟨hf, fun e he => hs e (Finset.mem_filter.mp he).1⟩
  · rintro ⟨hf, hs⟩
    refine ⟨hf, ?_⟩
    intro e he
    obtain ⟨n,_,p⟩ := core_generates D (↑S) rank hr e he
    have hmem (f : E) (hf : f ∈ core D (↑S)) : f ∈ coreFin D S := by
      exact Finset.mem_filter.mpr hf
    let base (v : V) : Layer Q m := ⟨(f v).spin,(f v).position⟩
    have hlevel := p.tied (fun v => (f v).level) (fun e he => (hs e (hmem e he)).1)
    have hcopy := p.tied (fun v => (f v).copy) (fun e he => (hs e (hmem e he)).2.1)
    have hspin := p.ordered (layeredAction A m) base (fun e he => (hs e (hmem e he)).2.2)
    exact ⟨hlevel,hcopy,hspin⟩

/-- Sum the weights over all selected sets having a fixed reduced
representative. The omitted implied arcs supply the factor t^r. -/
theorem grouped_fiber_weight {R : Type*} [CommRing R] (D : GainDigraph V E G)
    (rank : V → ℕ) (hr : ∀ e, rank (D.tail e) < rank (D.head e))
    (hsimple : ∀ e f, D.tail e = D.tail f → D.head e = D.head f → e = f)
    (B : Finset E) (hb : Reduced D (↑B)) (t : R) :
    (∑ S ∈ (Finset.univ : Finset E).powerset.filter (fun S => coreFin D S = B), (t-1)^S.card) =
      (t-1)^B.card * t^(impliedOmissions D B).card := by
  classical
  let T := impliedOmissions D B
  have hdis : Disjoint B T := Finset.disjoint_left.mpr (by
    intro e he ht
    have hn : e ∉ B := ((Finset.mem_filter.mp ht).2).1
    exact hn he)
  rw [← subsets_weight T t, Finset.mul_sum]
  apply Finset.sum_bij (fun S _ => S \ B)
  · intro S hS
    exact Finset.mem_powerset.mpr ((coreFin_fiber D rank hr hsimple S B hb).mp
      (Finset.mem_filter.mp hS).2).2
  · intro S hS U hU he
    have hs := ((coreFin_fiber D rank hr hsimple S B hb).mp (Finset.mem_filter.mp hS).2).1
    have hu := ((coreFin_fiber D rank hr hsimple U B hb).mp (Finset.mem_filter.mp hU).2).1
    calc
      S = (S \ B) ∪ B := (Finset.sdiff_union_of_subset hs).symm
      _ = (U \ B) ∪ B := by rw [he]
      _ = U := Finset.sdiff_union_of_subset hu
  · intro U hu
    have hu' := Finset.mem_powerset.mp hu
    have hd := hdis.mono_right hu'
    have he : (B ∪ U) \ B = U := by
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,
        fun h => ⟨Or.inr h,fun he => Finset.disjoint_left.mp hd he h⟩⟩
    refine ⟨B ∪ U, Finset.mem_filter.mpr ⟨by simp, (coreFin_fiber D rank hr hsimple _ B hb).mpr
      ⟨Finset.subset_union_left,?_⟩⟩, he⟩
    rwa [he]
  · intro S hs
    have hB := ((coreFin_fiber D rank hr hsimple S B hb).mp (Finset.mem_filter.mp hs).2).1
    have hcard : S.card = B.card + (S \ B).card := by
      rw [Finset.card_sdiff_of_subset hB]
      have hle := Finset.card_le_card hB
      omega
    rw [← pow_add, ← hcard]

end Finite

end Saf
