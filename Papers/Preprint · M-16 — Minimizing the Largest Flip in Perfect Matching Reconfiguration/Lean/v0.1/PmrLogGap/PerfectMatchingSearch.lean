import PmrLogGap.AugmentingMatching

namespace PmrLogGap.Boundary

open RelativeRoute

variable {B W : Type*} [Fintype B] [LinearOrder B] [Fintype W] [LinearOrder W]
  (adj : B → W → Prop) [DecidableRel adj]

/-- Invert a finite bijection by a search of the preimage of
each output. All selections are made on the given finite domain. -/
def finiteEquiv {X Y : Type*} [Fintype X] [LinearOrder X] [DecidableEq Y]
    (f : X → Y) (h : Function.Bijective f) : X ≃ Y := by
  let P (y : Y) := (Finset.univ : Finset X).filter (fun x => f x=y)
  have hP (y : Y) : (P y).Nonempty := by
    obtain ⟨x,he⟩ := h.surjective y
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  let g (y : Y) := (P y).min' (hP y)
  have hg (y : Y) : f (g y)=y := (Finset.mem_filter.mp (Finset.min'_mem _ (hP y))).2
  exact ⟨f,g,fun x => h.injective (hg (f x)),hg⟩

/-- One augmentation per new row, with the first actual
deficient-neighborhood certificate propagated to the result. -/
def matchRows (S : List B) : PartialAssignment adj S.toFinset ⊕ AssignmentObstruction adj :=
  match S with
  | [] => .inl ⟨fun b => (by simpa using b.property : False).elim,
      fun b _ _ => (by simpa using b.property : False).elim,
      fun b => (by simpa using b.property : False).elim⟩
  | b::T => by
    rcases matchRows T with M|H
    · by_cases h : b∈T.toFinset
      · rw [List.toFinset_cons,Finset.insert_eq_of_mem h]
        exact .inl M
      · rw [List.toFinset_cons]
        exact extendAssignment adj M b h
    · exact .inr H

inductive PerfectSearch (adj : B → W → Prop)
  | found : Perfect adj → PerfectSearch adj
  | impossible : (¬ Nonempty (Perfect adj)) → PerfectSearch adj

/-- Piecewise finite bipartite matching search, with no
noncomputable choice in the matching returned by the solver. -/
def findPerfect : PerfectSearch adj := by
  by_cases hc : Fintype.card B=Fintype.card W
  · let S := (Finset.univ : Finset B).sort (·≤·)
    have hS : S.toFinset=Finset.univ := by
      ext b
      simp [S]
    rcases matchRows adj S with M|H
    · let toRow (b : B) : S.toFinset := ⟨b,hS.symm ▸ Finset.mem_univ b⟩
      let f := M.col ∘ toRow
      have hi : Function.Injective f := M.injective.comp (fun _ _ he => congrArg Subtype.val he)
      have hs : Function.Surjective f :=
        (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hc)).mp hi
      exact .found ⟨finiteEquiv f ⟨hi,hs⟩,fun b => M.legal (toRow b)⟩
    · exact .impossible H.no_perfect
  · exact .impossible (fun ⟨M⟩ => hc (Fintype.card_congr M.val))

private def cycleForward (C : PositiveCycle arc weight) (x : W) : W := by
  let P := (Finset.univ : Finset (Fin C.length)).filter (fun i => C.vertex i=x)
  exact if h : P.Nonempty then C.vertex (next (P.min' h)) else x

private theorem cycleForward_on {arc : W → W → Prop} {weight : W → W → ℤ}
    (C : PositiveCycle arc weight) (i : Fin C.length) :
    cycleForward C (C.vertex i)=C.vertex (next i) := by
  let P := (Finset.univ : Finset (Fin C.length)).filter (fun j => C.vertex j=C.vertex i)
  have h : P.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have he : P.min' h=i := C.simple (Finset.mem_filter.mp (Finset.min'_mem P h)).2
  change (if h : P.Nonempty then C.vertex (next (P.min' h)) else C.vertex i)=_
  rw [dif_pos h,he]

private theorem cycleForward_off {arc : W → W → Prop} {weight : W → W → ℤ}
    (C : PositiveCycle arc weight) {x : W} (hx : x∉Set.range C.vertex) :
    cycleForward C x=x := by
  unfold cycleForward
  dsimp only
  rw [dif_neg]
  rintro ⟨i,hi⟩
  exact hx ⟨i,(Finset.mem_filter.mp hi).2⟩

private theorem cycleForward_bijective {arc : W → W → Prop} {weight : W → W → ℤ}
    (C : PositiveCycle arc weight) : Function.Bijective (cycleForward C) := by
  classical
  let σ := NicePath.extendPermutation C.vertex C.simple (cycleShift C.nonempty)
  have h : cycleForward C=σ := by
    funext w
    by_cases hw : w∈Set.range C.vertex
    · obtain ⟨i,rfl⟩ := hw
      rw [cycleForward_on,show σ (C.vertex i)=C.vertex (cycleShift C.nonempty i) from
        NicePath.extendPermutation_on C.vertex C.simple _ i,cycleShift_apply]
    · exact (cycleForward_off C hw).trans
        (NicePath.extendPermutation_off C.vertex C.simple _ w hw).symm
  rw [h]
  exact σ.bijective

def improvePerfect (cost : B → W → ℤ) (M : Perfect adj)
    (C : PositiveCycle (residualArc M) (residualWeight cost M)) : Perfect adj := by
  let σ := finiteEquiv (cycleForward C) (cycleForward_bijective C)
  refine ⟨M.val.trans σ,?_⟩
  intro b
  change adj b (cycleForward C (M.val b))
  classical
  by_cases h : M.val b∈Set.range C.vertex
  · obtain ⟨i,hi⟩ := h
    rw [← hi,cycleForward_on]
    simpa [residualArc,hi] using C.step i
  · rw [cycleForward_off C h]
    exact M.property b

theorem improvePerfect_decreases (cost : B → W → ℤ) (M : Perfect adj)
    (C : PositiveCycle (residualArc M) (residualWeight cost M)) :
    assignmentCost cost (improvePerfect adj cost M C)<assignmentCost cost M := by
  classical
  let N := improvePerfect adj cost M C
  let σ := cycleForward C
  have hRows (P : Perfect adj) :
      assignmentCost cost P=∑ w : W, cost (M.val.symm w) (P.val (M.val.symm w)) := by
    unfold assignmentCost
    exact Fintype.sum_equiv M.val _ _ (fun b => by simp)
  have hExact : assignmentCost cost M-assignmentCost cost N=
      ∑ i, residualWeight cost M (C.vertex i) (C.vertex (next i)) := by
    rw [hRows M,hRows N,← Finset.sum_sub_distrib]
    change (∑ w : W, cost (M.val.symm w) (M.val (M.val.symm w))-
      cost (M.val.symm w) (σ (M.val (M.val.symm w))))=_
    simp only [Equiv.apply_symm_apply]
    change (∑ w : W, residualWeight cost M w (σ w))=_
    let S := Finset.univ.image C.vertex
    have hZero (w : W) (hw : w∉S) : residualWeight cost M w (σ w)=0 := by
      have hw' : w∉Set.range C.vertex := fun ⟨i,hi⟩ =>
        hw (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)
      rw [show σ w=w from cycleForward_off C hw']
      simp [residualWeight]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun w _ hw => hZero w hw),
      Finset.sum_image (fun a _ b _ he => C.simple he)]
    exact Finset.sum_congr rfl (fun i _ => by rw [show σ (C.vertex i)=C.vertex (next i) from cycleForward_on C i])
  have h := C.positive
  change assignmentCost cost N<assignmentCost cost M
  omega

inductive BestResponseStep (cost : B → W → ℤ) (M : Perfect adj)
  | finish : (∀ N : Perfect adj, assignmentCost cost M≤assignmentCost cost N) → BestResponseStep cost M
  | improve : (N : Perfect adj) → assignmentCost cost N<assignmentCost cost M → BestResponseStep cost M

def bestResponseStep (cost : B → W → ℤ) (M : Perfect adj) : BestResponseStep cost M := by
  let arc := residualArc M
  let w := residualWeight cost M
  let n := Fintype.card W
  let P := (Finset.univ : Finset W).filter
    (fun x => boundedWalkMax arc w n x<boundedWalkMax arc w (n+1) x)
  by_cases hP : P.Nonempty
  · let x := P.min' hP
    have hx := (Finset.mem_filter.mp (Finset.min'_mem P hP)).2
    let C := extractPositiveCycle arc w x hx
    exact .improve (improvePerfect adj cost M C) (improvePerfect_decreases adj cost M C)
  · apply BestResponseStep.finish
    apply residual_fixed_point_optimal
    intro x
    apply le_antisymm _ (boundedWalkMax_monotone arc w n x)
    exact le_of_not_gt (fun hx => hP ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩)

def runBestResponse (cost : B → W → ℤ) : ℕ → Perfect adj → Perfect adj
  | 0,M => M
  | k+1,M => match bestResponseStep adj cost M with
    | .finish _ => M
    | .improve N _ => runBestResponse cost k N

theorem runBestResponse_optimal (cost : B → W → ℤ) (hNonneg : ∀ b w, 0≤cost b w)
    (M : Perfect adj) (k : ℕ) (hk : (assignmentCost cost M).toNat≤k) :
    ∀ N : Perfect adj, assignmentCost cost (runBestResponse adj cost k M)≤assignmentCost cost N := by
  have h0 (P : Perfect adj) : 0≤assignmentCost cost P := Finset.sum_nonneg (fun b _ => hNonneg b _)
  induction k generalizing M with
  | zero =>
    intro N
    change assignmentCost cost M≤assignmentCost cost N
    have hm := h0 M
    have hn := h0 N
    omega
  | succ k ih =>
    rw [runBestResponse]
    split
    · rename_i hOpt
      exact hOpt
    · rename_i N hLess
      have hm := h0 M
      have hn := h0 N
      exact ih N (by omega)

inductive OptimalMatching (cost : B → W → ℤ)
  | found : (M : Perfect adj) → (∀ N : Perfect adj, assignmentCost cost M≤assignmentCost cost N) →
      OptimalMatching cost
  | impossible : (¬ Nonempty (Perfect adj)) → OptimalMatching cost

def solveBinaryAssignment (cost : B → W → ℕ) (hBin : ∀ b w, cost b w≤1) :
    OptimalMatching (adj := adj) (fun b w => (cost b w:ℤ)) := by
  let w (b : B) (c : W) := (cost b c:ℤ)
  rcases findPerfect adj with M|h
  · let n := Fintype.card B
    have hM : assignmentCost w M≤(n:ℤ) := by
      unfold assignmentCost
      calc
        _ ≤ ∑ _b : B, (1:ℤ) := Finset.sum_le_sum (fun b _ => by exact_mod_cast hBin b (M.val b))
        _ = _ := by simp [n]
    exact .found (runBestResponse adj w n M)
      (runBestResponse_optimal adj w (fun _ _ => by positivity) M n (by omega))
  · exact .impossible h

end PmrLogGap.Boundary
