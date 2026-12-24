import PmrLogGap.WeightedLoopErasure

open scoped BigOperators

namespace PmrLogGap.Boundary

open RelativeRoute

variable {B W X : Type*} [Fintype B] [Fintype W] {adj : B → W → Prop}

/-- A minimum-cost response with binary edge costs has tight integer labels. -/
theorem binary_assignment_labels (cost : B → W → ℕ) (hc : ∀ b w, cost b w ≤ 1)
    (N : Perfect adj)
    (opt : ∀ M : Perfect adj, assignmentCost (fun b w => (cost b w : ℤ)) N ≤
      assignmentCost (fun b w => (cost b w : ℤ)) M) :
    ∃ (πL : B → ℤ) (πR : W → ℤ),
      (∀ x y, adj x y → πL x - πR y ≤ (cost x y : ℤ)) ∧
      ∀ x, πL x = πR (N.val x) + (cost x (N.val x) : ℤ) := by
  let c : B → W → ℤ := fun b w => cost b w
  have hres (y z : W) (_ : residualArc N y z) : residualWeight c N y z ≤ (1 : ℕ) := by
    have h := hc (N.val.symm y) y
    change (cost (N.val.symm y) y : ℤ) - (cost (N.val.symm y) z : ℤ) ≤ 1
    omega
  have hwalk (y : W) (v : ℤ)
      (p : WeightedWalk (residualArc N) (residualWeight c N) y v) :
      v ≤ (Fintype.card W : ℤ) := by
    simpa using weighted_walk_bound (residualArc N) (residualWeight c N)
      (optimum_no_positive_cycle c N opt) 1 hres y v p
  obtain ⟨πL,πR,hπ,ht⟩ := assignment_labels c N (Fintype.card W) hwalk
  exact ⟨πL,πR,hπ,fun x => by have h := ht x; dsimp [c] at h; omega⟩

/-- Counting the fibres of a finite set over any collection of levels. -/
theorem sum_level_sizes (s : Finset X) (π : X → ℤ) (levels : Finset ℤ) :
    (∑ t ∈ levels, (s.filter (fun x => π x = t)).card) =
      (s.filter (fun x => π x ∈ levels)).card := by
  classical
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : π x ∈ levels
  · rw [if_pos hx, Finset.sum_eq_single (π x)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · exact fun h => (h hx).elim
  · rw [if_neg hx]
    exact Finset.sum_eq_zero fun b hb => if_neg fun h => hx (h.symm ▸ hb)

/-- Every charged disagreement belongs to exactly one tight level. -/
theorem sum_drops (π : B → ℤ) (c : B → ℕ) (hc : ∀ b, c b ≤ 1)
    (levels : Finset ℤ) (hlevels : ∀ b, c b = 1 → π b ∈ levels) :
    (∑ t ∈ levels, (drops π c t).card) = ∑ b, c b := by
  classical
  let s : Finset B := Finset.univ.filter (fun b => c b = 1)
  have h (t : ℤ) : drops π c t = s.filter (fun b => π b = t) := by
    ext b
    simp [drops,s,and_comm]
  simp only [h]
  rw [sum_level_sizes]
  have hf : s.filter (fun b => π b ∈ levels) = s := by
    refine Finset.filter_eq_self.mpr (fun x hx => hlevels x (Finset.mem_filter.mp hx).2)
  rw [hf]
  simp only [s,Finset.card_eq_sum_ones,Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hx := hc x
  split <;> omega

/-- The large levels carry at most the quotient of the vertex budget by
their size threshold, multiplied by the uniform imbalance bound. -/
theorem large_level_mass (s : Finset X) (π : X → ℤ) (levels : Finset ℤ)
    (Δ : ℤ → ℕ) (L u : ℕ) (hΔ : ∀ t ∈ levels, Δ t ≤ u) :
    L * (∑ t ∈ levels.filter (fun t => L < (s.filter (fun x => π x = t)).card), Δ t)
      ≤ u * s.card := by
  classical
  let large := levels.filter (fun t => L < (s.filter (fun x => π x = t)).card)
  have hsize : L * large.card ≤ s.card := by
    calc
      L * large.card = ∑ _t ∈ large, L := by simp [Nat.mul_comm]
      _ ≤ ∑ t ∈ large, (s.filter (fun x => π x = t)).card :=
        Finset.sum_le_sum fun t ht => (Finset.mem_filter.mp ht).2.le
      _ ≤ s.card := by rw [sum_level_sizes]; exact Finset.card_filter_le _ _
  have hmass : (∑ t ∈ large, Δ t) ≤ u * large.card := by
    calc
      (∑ t ∈ large, Δ t) ≤ ∑ _t ∈ large, u :=
        Finset.sum_le_sum fun t ht => hΔ t (Finset.mem_filter.mp ht).1
      _ = u * large.card := by simp [Nat.mul_comm]
  calc
    L * (∑ t ∈ large, Δ t) ≤ L * (u * large.card) := Nat.mul_le_mul_left _ hmass
    _ = u * (L * large.card) := by ac_rfl
    _ ≤ u * s.card := Nat.mul_le_mul_left _ hsize

/-- If the stopping condition fails, the small levels contain strictly
more than the claimed fraction of all vertices. -/
theorem small_level_mass (s : Finset X) (π : X → ℤ) (levels : Finset ℤ)
    (Δ : ℤ → ℕ) (j u : ℕ) (hu : 0 < u)
    (hΔ : ∀ t ∈ levels, Δ t ≤ u ∧ Δ t ≤ (s.filter (fun x => π x = t)).card)
    (hmore : 2*s.card < (j+2)*(∑ t ∈ levels, Δ t)) :
    s.card < (j+2)*((s.filter fun x =>
      π x ∈ levels.filter (fun t => (s.filter (fun y => π y = t)).card ≤ (j+2)*u))).card := by
  classical
  let L := (j+2)*u
  let small := levels.filter (fun t => (s.filter (fun x => π x = t)).card ≤ L)
  let large := levels.filter (fun t => L < (s.filter (fun x => π x = t)).card)
  have hL : (j+2)*(∑ t ∈ large, Δ t) ≤ s.card := by
    have h := large_level_mass s π levels Δ L u (fun t ht => (hΔ t ht).1)
    change ((j+2)*u)*(∑ t ∈ large, Δ t) ≤ u*s.card at h
    rw [show ((j+2)*u)*(∑ t ∈ large, Δ t) = u*((j+2)*(∑ t ∈ large, Δ t)) by ac_rfl] at h
    exact Nat.le_of_mul_le_mul_left h hu
  have hS : (∑ t ∈ small, Δ t) ≤
      (s.filter (fun x => π x ∈ small)).card := by
    rw [← sum_level_sizes]
    exact Finset.sum_le_sum (fun t ht => (hΔ t (Finset.mem_filter.mp ht).1).2)
  have hsum : (∑ t ∈ small, Δ t) + (∑ t ∈ large, Δ t) = ∑ t ∈ levels, Δ t := by
    rw [← Finset.sum_union]
    · congr 1
      ext t
      simp only [small,large,Finset.mem_union,Finset.mem_filter]
      omega
    · apply Finset.disjoint_left.mpr
      intro t ht hs
      exact Nat.not_lt_of_ge (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hs).2
  rw [← hsum,Nat.mul_add] at hmore
  have ht := Nat.mul_le_mul_left (j+2) hS
  change s.card < (j+2)*(s.filter (fun x => π x ∈ small)).card
  omega

end PmrLogGap.Boundary
