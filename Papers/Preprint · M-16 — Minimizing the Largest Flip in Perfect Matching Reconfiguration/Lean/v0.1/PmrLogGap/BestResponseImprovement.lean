import PmrLogGap.BestResponseSearch

open scoped BigOperators

namespace PmrLogGap.Boundary

open RelativeRoute

variable {B W : Type*} [Fintype B] [Fintype W] [DecidableEq W]
  {adj : B → W → Prop} [DecidableRel adj]

/-- A positive residual cycle gives its actual improved
assignment, keeping every row outside the cycle unchanged. -/
theorem rotate_residual_cycle (cost : B → W → ℤ) (N : Perfect adj)
    (k : ℕ) (hk : 0<k) (c : Fin k → W) (hc : Function.Injective c)
    (hArc : ∀ i, residualArc N (c i) (c (next i))) :
    ∃ M : Perfect adj,
      assignmentCost cost N-assignmentCost cost M =
        ∑ i, residualWeight cost N (c i) (c (next i)) ∧
      ∀ b, N.val b∉Set.range c → M.val b=N.val b := by
  classical
  let σ := NicePath.extendPermutation c hc (cycleShift hk)
  have hσ (i : Fin k) : σ (c i)=c (next i) := by
    rw [NicePath.extendPermutation_on,cycleShift_apply]
  have hOff (x : W) (h : x∉Set.range c) : σ x=x :=
    NicePath.extendPermutation_off c hc _ _ h
  let M : Perfect adj :=
    ⟨N.val.trans σ,fun b => by
      change adj b (σ (N.val b))
      by_cases h : N.val b∈Set.range c
      · obtain ⟨i,hi⟩ := h
        rw [← hi,hσ]
        simpa [residualArc,hi] using hArc i
      · rw [hOff _ h]
        exact N.property b⟩
  refine ⟨M,?_,fun b hb => hOff _ hb⟩
  have hRows (R : Perfect adj) :
      assignmentCost cost R=∑ w : W, cost (N.val.symm w) (R.val (N.val.symm w)) := by
    unfold assignmentCost
    exact Fintype.sum_equiv N.val _ _ (fun b => by simp)
  rw [hRows N,hRows M,← Finset.sum_sub_distrib]
  change (∑ w : W, cost (N.val.symm w) (N.val (N.val.symm w))-
    cost (N.val.symm w) (σ (N.val (N.val.symm w))))=_
  simp only [Equiv.apply_symm_apply]
  change (∑ w : W, residualWeight cost N w (σ w))=_
  let S := Finset.univ.image c
  have hZero (w : W) (hw : w∉S) : residualWeight cost N w (σ w)=0 := by
    rw [hOff]
    · simp [residualWeight]
    · rintro ⟨i,rfl⟩
      exact hw (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun w _ hw => hZero w hw)]
  rw [Finset.sum_image (fun a _ b _ he => hc he)]
  exact Finset.sum_congr rfl (fun i _ => by rw [hσ])

theorem residual_improvement_or_optimal (cost : B → W → ℤ) (N : Perfect adj) :
    (∀ M : Perfect adj, assignmentCost cost N≤assignmentCost cost M) ∨
    ∃ (k : ℕ) (_ : 0<k) (c : Fin k → W) (_ : Function.Injective c),
      (∀ i, residualArc N (c i) (c (next i))) ∧
      0<∑ i, residualWeight cost N (c i) (c (next i)) := by
  classical
  by_cases h : ∀ x, boundedWalkMax (residualArc N) (residualWeight cost N) (Fintype.card W+1) x=
      boundedWalkMax (residualArc N) (residualWeight cost N) (Fintype.card W) x
  · exact Or.inl (residual_fixed_point_optimal cost N h)
  · right
    by_contra hn
    push_neg at hn
    exact h ((boundedWalkMax_stable_iff (residualArc N) (residualWeight cost N)).mpr hn)

inductive AssignmentDescent (cost : B → W → ℤ) : Perfect adj → Perfect adj → ℕ → Prop
  | nil (M : Perfect adj) : AssignmentDescent cost M M 0
  | improve {M N P : Perfect adj} {j : ℕ} (k : ℕ) (hk : 0<k)
      (c : Fin k → W) (hc : Function.Injective c)
      (hArc : ∀ i, residualArc M (c i) (c (next i)))
      (hPos : 0<∑ i, residualWeight cost M (c i) (c (next i)))
      (hExact : assignmentCost cost M-assignmentCost cost N =
        ∑ i, residualWeight cost M (c i) (c (next i)))
      (hRemain : ∀ b, M.val b∉Set.range c → N.val b=M.val b)
      (tail : AssignmentDescent cost N P j) : AssignmentDescent cost M P (j+1)

/-- Binary best-response optimization needs at most the
initial cost, hence at most the left shore order, of the
residual cycle improvements. -/
theorem binary_best_response_descent (cost : B → W → ℕ) (hBin : ∀ x y, cost x y≤1) (N : Perfect adj) :
    let w := fun x y => (cost x y : ℤ)
    ∃ P : Perfect adj, ∃ j≤Fintype.card B,
      AssignmentDescent w N P j ∧ ∀ M : Perfect adj, assignmentCost w P≤assignmentCost w M := by
  classical
  let w := fun x y => (cost x y : ℤ)
  have hNon (M : Perfect adj) : 0≤assignmentCost w M :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have H (M : Perfect adj) :
      ∃ P : Perfect adj, ∃ j≤(assignmentCost w M).toNat,
        AssignmentDescent w M P j ∧ ∀ Q : Perfect adj, assignmentCost w P≤assignmentCost w Q := by
    induction hs : (assignmentCost w M).toNat using Nat.strong_induction_on generalizing M with
    | h s ih =>
      rcases residual_improvement_or_optimal w M with hOpt|⟨k,hk,c,hc,hArc,hPos⟩
      · exact ⟨M,0,by omega,.nil M,hOpt⟩
      · obtain ⟨N,hc',hOff⟩ := rotate_residual_cycle w M k hk c hc hArc
        have hlt : assignmentCost w N<assignmentCost w M := by omega
        have hlt' : (assignmentCost w N).toNat<s := by have := hNon N; have := hNon M; omega
        obtain ⟨P,j,hj,hD,hOpt⟩ := ih _ hlt' N rfl
        exact ⟨P,j+1,by omega,.improve k hk c hc hArc hPos hc' hOff hD,hOpt⟩
  obtain ⟨P,j,hj,hD,hOpt⟩ := H N
  have hCost : assignmentCost w N≤(Fintype.card B:ℤ) := by
    unfold assignmentCost
    calc
      _ ≤ ∑ _b : B, (1:ℤ) := Finset.sum_le_sum (fun b _ => by exact_mod_cast hBin b (N.val b))
      _ = _ := by simp
  exact ⟨P,j,by omega,hD,hOpt⟩

end PmrLogGap.Boundary
