import Saf.MarkerResidues

open scoped BigOperators

namespace Saf.Scalar

variable {A : Type*} [PartialOrder A] [Fintype A] [DecidableLE A]

def Contained (x y : A) (p : Anchors A) : Prop := x ≤ p.val.1 ∧ p.val.2 ≤ y

/-- Counting a base interval separates its base points and all marker
indices with contained anchors. -/
noncomputable def baseIntervalEquiv (v : Anchors A → ℕ) (x y : A) :
    {z : Marked v // InInterval (.inl x) (.inl y) z} ≃
      {z : A // x ≤ z ∧ z ≤ y} ⊕ (Σ p : {p : Anchors A // Contained x y p}, Fin (v p.val)) where
  toFun z := by
    rcases z with ⟨(z | ⟨p,i⟩),hz⟩
    · exact .inl ⟨z,(le_from_base x _).mp hz.1,(le_to_base y _).mp hz.2⟩
    · exact .inr ⟨⟨p,(marker_inside x y ⟨p,i⟩).mp hz⟩,i⟩
  invFun z := by
    rcases z with z | ⟨p,i⟩
    · exact ⟨.inl z.val,Or.inr z.property.1,Or.inr z.property.2⟩
    · exact ⟨.inr ⟨p.val,i⟩,(marker_inside x y ⟨p.val,i⟩).mpr p.property⟩
  left_inv := by
    rintro ⟨(z | ⟨p,i⟩),hz⟩ <;> rfl
  right_inv := by
    rintro (z | ⟨p,i⟩) <;> rfl

noncomputable def markedIntervalCount {v : Anchors A → ℕ} (x y : Marked v) :=
  Nat.card {z : Marked v // InInterval x y z}

theorem base_interval_count (v : Anchors A → ℕ) (x y : A) :
    markedIntervalCount (v := v) (.inl x) (.inl y) =
      Nat.card {z : A // x ≤ z ∧ z ≤ y} +
        ∑ p : {p : Anchors A // Contained x y p}, v p.val := by
  classical
  rw [markedIntervalCount,Nat.card_congr (baseIntervalEquiv v x y),Nat.card_sum]
  congr 1
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp

private def endpointSet {v : Anchors A → ℕ} (x : Marked v) : Finset (Marked v) := by
  classical
  exact match x with
    | .inl _ => ∅
    | .inr m => {.inr m}

def markerIndicator {v : Anchors A → ℕ} : Marked v → ℕ
  | .inl _ => 0
  | .inr _ => 1

private theorem endpoint_mem {v : Anchors A → ℕ} (x z : Marked v) :
    z ∈ endpointSet x ↔ ∃ m : Σ p : Anchors A, Fin (v p), x = .inr m ∧ z = x := by
  cases x <;> simp [endpointSet]

/-- The interval error is exactly the number of marker endpoints.
Both endpoint contributions are disjoint from the base interval. -/
theorem interval_count_with_endpoints {v : Anchors A → ℕ} (x y : Marked v)
    (hxy : MarkedLE x y) (hne : x ≠ y) :
    markedIntervalCount x y =
      markedIntervalCount (.inl (upper x)) (.inl (lower y)) +
        markerIndicator x + markerIndicator y := by
  classical
  let S := Finset.univ.filter (fun z => InInterval (.inl (upper x)) (.inl (lower y)) z)
  let T := Finset.univ.filter (fun z => InInterval x y z)
  have he : T = S ∪ endpointSet x ∪ endpointSet y := by
    ext z
    simp only [T,S,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,endpoint_mem]
    exact (interval_anchor_split hxy hne z).trans (by tauto)
  have hSx : Disjoint S (endpointSet x) := Finset.disjoint_left.mpr (by
    intro z hz hx
    obtain ⟨m,hm,rfl⟩ := (endpoint_mem x z).mp hx
    have hn := (le_from_base _ _).mp (Finset.mem_filter.mp hz).2.1
    rw [hm] at hn
    exact m.1.property.not_ge hn)
  have hSy : Disjoint (S ∪ endpointSet x) (endpointSet y) := Finset.disjoint_left.mpr (by
    intro z hz hy
    obtain ⟨m,hm,rfl⟩ := (endpoint_mem y z).mp hy
    rcases Finset.mem_union.mp hz with hz | hz
    · have hn := (le_to_base _ _).mp (Finset.mem_filter.mp hz).2.2
      rw [hm] at hn
      exact m.1.property.not_ge hn
    · obtain ⟨_,_,he⟩ := (endpoint_mem x y).mp hz
      exact hne he.symm)
  have c (x y : Marked v) : markedIntervalCount x y =
      (Finset.univ.filter (fun z => InInterval x y z)).card := by
    rw [markedIntervalCount,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [c,c,he,Finset.card_union_of_disjoint hSy,Finset.card_union_of_disjoint hSx]
  cases x <;> cases y <;> simp [endpointSet,markerIndicator]

theorem marked_interval_self {v : Anchors A → ℕ} (x : Marked v) :
    markedIntervalCount x x = 1 := by
  classical
  letI := markerOrder v
  letI : Unique {z : Marked v // InInterval x x z} :=
    ⟨⟨x,Or.inl rfl,Or.inl rfl⟩,fun z => Subtype.ext
      (le_antisymm (show z.val ≤ x from z.property.2) z.property.1)⟩
  simp [markedIntervalCount]

/-- For a directed pair with a common forced anchor, at most its
two marked endpoints and the one base point occur in the interval. -/
theorem coincident_anchors_bound {v : Anchors A → ℕ} (x y : Marked v)
    (hxy : MarkedLE x y) (hne : x ≠ y) (h : upper x = lower y) :
    markedIntervalCount x y ≤ 3 := by
  rw [interval_count_with_endpoints x y hxy hne,h,marked_interval_self]
  cases x <;> cases y <;> simp [markerIndicator]

end Saf.Scalar
