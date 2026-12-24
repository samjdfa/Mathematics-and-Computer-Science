import PmrLogGap.BoundaryLevels

open scoped BigOperators

namespace PmrLogGap.Boundary

open RelativeRoute

variable {B W : Type*} [Fintype B] [Fintype W] {adj : B → W → Prop}

noncomputable def assignmentCost (cost : B → W → ℤ) (M : Perfect adj) : ℤ :=
  ∑ b, cost b (M.val b)

def residualWeight (cost : B → W → ℤ) (N : Perfect adj) (y z : W) : ℤ :=
  cost (N.val.symm y) y-cost (N.val.symm y) z

def residualArc (N : Perfect adj) (y z : W) : Prop :=
  adj (N.val.symm y) z

/-- Optimality of the second matching forbids a positive residual
cycle. A witnessed cycle yields the corresponding competing
assignment by replacing exactly its old partners. -/
theorem optimum_no_positive_cycle (cost : B → W → ℤ) (N : Perfect adj)
    (opt : ∀ M : Perfect adj, assignmentCost cost N ≤ assignmentCost cost M)
    (k : ℕ) (hk : 0 < k) (c : Fin k → W) (hc : Function.Injective c)
    (he : ∀ i, residualArc N (c i) (c (next i))) :
    (∑ i : Fin k, residualWeight cost N (c i) (c (next i))) ≤ 0 := by
  classical
  let σ := NicePath.extendPermutation c hc (cycleShift hk)
  have hs (i : Fin k) : σ (c i) = c (next i) := by
    rw [NicePath.extendPermutation_on,cycleShift_apply]
  let M : Perfect adj :=
    ⟨N.val.trans σ,fun b => by
      change adj b (σ (N.val b))
      by_cases h : N.val b ∈ Set.range c
      · obtain ⟨i,hi⟩ := h
        rw [← hi,hs]
        simpa [residualArc,hi] using he i
      · rw [NicePath.extendPermutation_off c hc _ _ h]
        exact N.property b⟩
  have eq (R : Perfect adj) :
      assignmentCost cost R = ∑ y : W, cost (N.val.symm y) (R.val (N.val.symm y)) := by
    unfold assignmentCost
    exact Fintype.sum_equiv N.val _ _ (fun b => by simp)
  have hd : assignmentCost cost N - assignmentCost cost M =
      ∑ y : W, residualWeight cost N y (σ y) := by
    rw [eq N,eq M,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp [residualWeight,M,Equiv.trans_apply]
  have hS : (∑ y : W, residualWeight cost N y (σ y)) =
      ∑ i : Fin k, residualWeight cost N (c i) (c (next i)) := by
    let S := Finset.univ.image c
    have ho (y : W) (hy : y ∉ S) : residualWeight cost N y (σ y) = 0 := by
      rw [NicePath.extendPermutation_off c hc _]
      · simp [residualWeight]
      · intro he
        obtain ⟨i,rfl⟩ := he
        exact hy (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun y _ hy => ho y hy)]
    rw [Finset.sum_image (fun a _ b _ he => hc he)]
    exact Finset.sum_congr rfl (fun i _ => by rw [hs])
  rw [← hS,← hd]
  exact sub_nonpos.mpr (opt M)

inductive WeightedWalk {X : Type*} (arc : X → X → Prop) (weight : X → X → ℤ) :
    X → ℤ → Prop
  | empty (x : X) : WeightedWalk arc weight x 0
  | tail {x y cost} : WeightedWalk arc weight x cost → arc x y →
      WeightedWalk arc weight y (cost+weight x y)

/-- A uniform upper bound on walk weights gives an integer potential
by maximum ending weight. Appending one edge proves every difference
constraint. -/
theorem potentials_of_bounded_walks {X : Type*} (arc : X → X → Prop) (weight : X → X → ℤ)
    (bound : ℕ) (hb : ∀ x w, WeightedWalk arc weight x w → w ≤ bound) :
    ∃ π : X → ℤ, ∀ x y, arc x y → π x + weight x y ≤ π y := by
  classical
  let choices (x : X) := (Finset.range (bound+1)).filter
    (fun n => WeightedWalk arc weight x (n:ℤ))
  have h0 (x : X) : 0 ∈ choices x := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),by exact .empty x⟩
  let π (x : X) : ℤ := ((choices x).max' ⟨0,h0 x⟩ : ℕ)
  have hWalk (x : X) : WeightedWalk arc weight x (π x) :=
    (Finset.mem_filter.mp (Finset.max'_mem (choices x) ⟨0,h0 x⟩)).2
  refine ⟨π,fun x y ha => ?_⟩
  let w := π x+weight x y
  by_cases h : w ≤ 0
  · exact h.trans (by dsimp [π]; positivity)
  · have hw : WeightedWalk arc weight y w := .tail (hWalk x) ha
    have hv := hb y w hw
    have hn : (w.toNat:ℤ) = w := Int.toNat_of_nonneg (by omega)
    have hm : w.toNat ∈ choices y := by
      have hn' : w.toNat < bound+1 := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn',hn.symm ▸ hw⟩
    have hl := Finset.le_max' (choices y) w.toNat hm
    change w ≤ (↑((choices y).max' ⟨0,h0 y⟩):ℤ)
    rw [← hn]
    exact_mod_cast hl

/-- Potentials for the residual directions give the tight vertex
labels used in the boundary estimator. -/
theorem assignment_labels (cost : B → W → ℤ) (N : Perfect adj)
    (bound : ℕ) (hb : ∀ y w, WeightedWalk (residualArc N) (residualWeight cost N) y w → w ≤ bound) :
    ∃ (πL : B → ℤ) (πR : W → ℤ),
      (∀ x y, adj x y → πL x-πR y ≤ cost x y) ∧
      ∀ x, πL x-πR (N.val x) = cost x (N.val x) := by
  obtain ⟨π,hπ⟩ := potentials_of_bounded_walks (residualArc N) (residualWeight cost N) bound hb
  refine ⟨fun x => π (N.val x)+cost x (N.val x),π,?_,fun x => by ring⟩
  intro x y h
  have he : residualArc N (N.val x) y := by simpa [residualArc] using h
  have q := hπ _ _ he
  simp only [residualWeight,Equiv.symm_apply_apply] at q
  omega

end PmrLogGap.Boundary
