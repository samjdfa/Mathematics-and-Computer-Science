import PmrLogGap.WeightedLoopErasure

open scoped BigOperators

namespace PmrLogGap.Boundary

open RelativeRoute

variable {X : Type*} [Fintype X] [DecidableEq X]
    (arc : X → X → Prop) [DecidableRel arc] (weight : X → X → ℤ)

def boundedWalkMax : ℕ → X → ℤ
  | 0,_ => 0
  | j+1,x =>
    let options := insert 0 ((Finset.univ.filter (fun y => arc y x)).image
      (fun y => boundedWalkMax j y+weight y x))
    options.max' ⟨0,Finset.mem_insert_self _ _⟩

theorem boundedWalkMax_step (j : ℕ) {x y : X} (h : arc x y) :
    boundedWalkMax arc weight j x+weight x y≤boundedWalkMax arc weight (j+1) y := by
  unfold boundedWalkMax
  exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩))

theorem boundedWalkMax_nonnegative (j : ℕ) (x : X) : 0≤boundedWalkMax arc weight j x := by
  cases j
  · rfl
  · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem boundedWalkMax_monotone (j : ℕ) (x : X) :
    boundedWalkMax arc weight j x≤boundedWalkMax arc weight (j+1) x := by
  induction j generalizing x with
  | zero => exact boundedWalkMax_nonnegative arc weight 1 x
  | succ j ih =>
    have h := Finset.max'_mem
      (insert 0 ((Finset.univ.filter (fun y => arc y x)).image
        (fun y => boundedWalkMax arc weight j y+weight y x))) ⟨0,Finset.mem_insert_self _ _⟩
    change boundedWalkMax arc weight (j+1) x∈_ at h
    rcases Finset.mem_insert.mp h with h|h
    · rw [h]
      exact boundedWalkMax_nonnegative arc weight _ x
    · obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
      rw [← he]
      exact (add_le_add_right (ih y) _).trans
        (boundedWalkMax_step arc weight (j+1) (Finset.mem_filter.mp hy).2)

theorem boundedWalkMax_attained (j : ℕ) (x : X) :
    WeightedWalk arc weight x (boundedWalkMax arc weight j x) := by
  induction j generalizing x with
  | zero => exact .empty x
  | succ j ih =>
    have h := Finset.max'_mem
      (insert 0 ((Finset.univ.filter (fun y => arc y x)).image
        (fun y => boundedWalkMax arc weight j y+weight y x))) ⟨0,Finset.mem_insert_self _ _⟩
    change boundedWalkMax arc weight (j+1) x∈_ at h
    rcases Finset.mem_insert.mp h with h|h
    · exact h.symm ▸ WeightedWalk.empty x
    · obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
      exact he ▸ WeightedWalk.tail (ih y) (Finset.mem_filter.mp hy).2

theorem boundedWalkMax_path (j : ℕ) (p : Fin (j+1) → X) (hp : DirectedBall.Track arc p) :
    (∑ i : Fin j, weight (p i.castSucc) (p i.succ))≤boundedWalkMax arc weight j (p (Fin.last j)) := by
  induction j with
  | zero => simp [boundedWalkMax]
  | succ j ih =>
    let q : Fin (j+1) → X := fun i => p i.castSucc
    have hq : DirectedBall.Track arc q := fun i => hp i.castSucc
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin j,weight (q i.castSucc) (q i.succ)) +
      weight (q (Fin.last j)) (p (Fin.last (j+1)))≤_
    exact (add_le_add_right (ih q hq) _).trans (boundedWalkMax_step arc weight j (hp (Fin.last j)))

/-- At the first round beyond the number of vertices, a strict
increase is equivalent to a positive simple directed cycle.
A fixed point also supplies the integer difference labels. -/
theorem boundedWalkMax_stable_iff :
    (∀ x, boundedWalkMax arc weight (Fintype.card X+1) x=boundedWalkMax arc weight (Fintype.card X) x) ↔
      ∀ n, 0<n → ∀ c : Fin n → X, Function.Injective c →
        (∀ i, arc (c i) (c (next i))) → (∑ i, weight (c i) (c (next i)))≤0 := by
  classical
  let n := Fintype.card X
  constructor
  · intro hStable k hk p hp hArc
    have hI (i : Fin k) :
        boundedWalkMax arc weight n (p i)+weight (p i) (p (next i))≤
          boundedWalkMax arc weight n (p (next i)) := by
      simpa [n,hStable] using boundedWalkMax_step arc weight n (hArc i)
    have hS := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hI i)
    rw [Finset.sum_add_distrib] at hS
    have hPerm : (∑ i, boundedWalkMax arc weight n (p (next i))) =
        ∑ i, boundedWalkMax arc weight n (p i) := by
      exact (Fintype.sum_equiv (cycleShift hk) _ _ (fun i => by rw [cycleShift_apply])).symm
    rw [hPerm] at hS
    omega
  · intro h x
    have hW := boundedWalkMax_attained arc weight (n+1) x
    obtain ⟨k,p,hInj,hLast,hPath,hMass⟩ := weighted_loop_erasure arc weight h hW
    have hCard := Fintype.card_le_of_injective p hInj
    rw [Fintype.card_fin] at hCard
    have hMono (j k : ℕ) (h : j≤k) :
        boundedWalkMax arc weight j x≤boundedWalkMax arc weight k x := by
      induction k, h using Nat.le_induction with
      | base => exact le_rfl
      | succ i h ih => exact ih.trans (boundedWalkMax_monotone arc weight i x)
    have hPathBound := boundedWalkMax_path arc weight k p hPath
    rw [hLast] at hPathBound
    exact le_antisymm (hMass.trans (hPathBound.trans (hMono k n (by dsimp [n]; omega))))
      (boundedWalkMax_monotone arc weight n x)

variable {B W : Type*} [Fintype B] [Fintype W] [DecidableEq W]
    {adj : B → W → Prop} [DecidableRel adj]

theorem residual_fixed_point_optimal (cost : B → W → ℤ) (N : Perfect adj)
    (hStable : ∀ x, boundedWalkMax (residualArc N) (residualWeight cost N) (Fintype.card W+1) x=
      boundedWalkMax (residualArc N) (residualWeight cost N) (Fintype.card W) x) :
    ∀ M : Perfect adj, assignmentCost cost N≤assignmentCost cost M := by
  let π (w : W) := boundedWalkMax (residualArc N) (residualWeight cost N) (Fintype.card W) w
  have hLabel (b : B) (w : W) (h : adj b w) :
      π (N.val b)+cost b (N.val b)≤π w+cost b w := by
    have he : residualArc N (N.val b) w := by simpa [residualArc] using h
    have hStep := boundedWalkMax_step (residualArc N) (residualWeight cost N) (Fintype.card W) he
    rw [hStable] at hStep
    simpa [π,residualWeight,sub_eq_add_neg,Equiv.symm_apply_apply,add_assoc,add_le_iff_le_sub_right] using hStep
  intro M
  have hSum := Finset.sum_le_sum (fun b (_ : b∈Finset.univ) => hLabel b (M.val b) (M.property b))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hSum
  have hN : (∑ b,π (N.val b))=∑ w, π w := Fintype.sum_equiv N.val _ _ (fun b => rfl)
  have hM : (∑ b,π (M.val b))=∑ w, π w := Fintype.sum_equiv M.val _ _ (fun b => rfl)
  rw [hN,hM] at hSum
  exact le_of_add_le_add_left hSum

end PmrLogGap.Boundary
