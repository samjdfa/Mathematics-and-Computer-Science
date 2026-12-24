import PmrLogGap.BestResponseSearch

open scoped BigOperators

namespace PmrLogGap.Boundary

open RelativeRoute

variable {X : Type*} [Fintype X] [LinearOrder X]
  (arc : X → X → Prop) [DecidableRel arc] (weight : X → X → ℤ)

structure PositiveCycle where
  length : ℕ
  nonempty : 0<length
  vertex : Fin length → X
  simple : Function.Injective vertex
  step : ∀ i, arc (vertex i) (vertex (next i))
  positive : 0<∑ i, weight (vertex i) (vertex (next i))

structure DominatingPath (x : X) (mass : ℤ) where
  length : ℕ
  vertex : Fin (length+1) → X
  simple : Function.Injective vertex
  last : vertex (Fin.last length)=x
  step : DirectedBall.Track arc vertex
  bound : mass≤∑ i : Fin length, weight (vertex i.castSucc) (vertex i.succ)

/-- The maximizing predecessor is stored as data. Its recursive index
decreases even when the same vertex is selected at several levels. -/
inductive WeightedTrace : X → ℤ → Type _
  | empty (x : X) : WeightedTrace x 0
  | tail {x y : X} {a : ℤ} :
      WeightedTrace x a → arc x y → WeightedTrace y (a+weight x y)

def maximizingTrace (j : ℕ) (x : X) :
    WeightedTrace arc weight x (boundedWalkMax arc weight j x) := by
  induction j generalizing x with
  | zero => exact .empty x
  | succ j ih =>
    let m := boundedWalkMax arc weight (j+1) x
    by_cases h0 : m=0
    · change WeightedTrace arc weight x m
      rw [h0]
      exact .empty x
    · let Q := (Finset.univ : Finset X).filter
        (fun y => arc y x ∧ boundedWalkMax arc weight j y+weight y x=m)
      have hQ : Q.Nonempty := by
        have hm := Finset.max'_mem
          (insert 0 ((Finset.univ.filter (fun y => arc y x)).image
            (fun y => boundedWalkMax arc weight j y+weight y x))) ⟨0,Finset.mem_insert_self _ _⟩
        change m ∈ _ at hm
        rcases Finset.mem_insert.mp hm with h|h
        · exact (h0 h).elim
        · obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
          exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hy).2,he⟩⟩
      let y := Q.min' hQ
      have hy := (Finset.mem_filter.mp (Finset.min'_mem Q hQ)).2
      change WeightedTrace arc weight x m
      rw [← hy.2]
      exact .tail (ih y) hy.1

private def appendOrCycle {x y : X} {w : ℤ} (P : DominatingPath arc weight x w)
    (hEdge : arc x y) :
    PositiveCycle arc weight ⊕ DominatingPath arc weight y (w+weight x y) := by
  let n := P.length
  let p := P.vertex
  let repeats := (Finset.univ : Finset (Fin (n+1))).filter (fun j => p j=y)
  by_cases hRepeat : repeats.Nonempty
  · let j := repeats.min' hRepeat
    have hj : p j=y := (Finset.mem_filter.mp (Finset.min'_mem repeats hRepeat)).2
    let a := j.val
    let b := n-a
    have hab : a+b=n := by have := j.isLt; dsimp [a,b]; omega
    let prefix (i : Fin (a+1)) : X := p ⟨i.val,by have := i.isLt; omega⟩
    let c (i : Fin (b+1)) : X := p ⟨a+i.val,by have := i.isLt; omega⟩
    have hc : Function.Injective c := by
      intro i k he
      apply Fin.ext
      exact Nat.add_left_cancel (congrArg Fin.val (P.simple he))
    have hy : c 0=y := by simpa [c,a] using hj
    have hcx : c (Fin.last b)=x := by simpa [c,hab,p] using P.last
    have hArc (i : Fin (b+1)) : arc (c i) (c (next i)) := by
      have hi := i.isLt
      by_cases h : i.val<b
      · have he : (next i).val=i.val+1 := Nat.mod_eq_of_lt (by omega)
        let k : Fin n := ⟨a+i.val,by omega⟩
        have hstep := P.step k
        change arc (p ⟨a+i.val,by omega⟩) (p ⟨a+(next i).val,by
          have := (next i).isLt; omega⟩)
        rw [he]
        exact hstep
      · have hi' : i=Fin.last b := Fin.ext (by simp; omega)
        subst i
        have he : next (Fin.last b)=0 := Fin.ext (by simp [next])
        rw [he,hy,hcx]
        exact hEdge
    by_cases hPos : 0<∑ i, weight (c i) (c (next i))
    · exact .inl ⟨b+1,by omega,c,hc,hArc,hPos⟩
    have hCycle :
        (∑ i, weight (c i) (c (next i))) =
          (∑ i : Fin b, weight (c i.castSucc) (c i.succ))+weight x y := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        have he : next i.castSucc=i.succ :=
          Fin.ext (Nat.mod_eq_of_lt (by have := i.isLt; omega))
        rw [he]
      · rw [show next (Fin.last b)=0 from Fin.ext (by simp [next]),hy,hcx]
    have hSplit :
        (∑ i : Fin n, weight (p i.castSucc) (p i.succ)) =
          (∑ i : Fin a, weight (prefix i.castSucc) (prefix i.succ))+
            (∑ i : Fin b, weight (c i.castSucc) (c i.succ)) := by
      let f (i : Fin (a+b)) := weight (p ((Fin.cast hab i).castSucc)) (p ((Fin.cast hab i).succ))
      have hf : (∑ i : Fin (a+b), f i)=(∑ i : Fin n, weight (p i.castSucc) (p i.succ)) :=
        Fintype.sum_equiv (Fin.castOrderIso hab).toEquiv _ _ (fun _ => rfl)
      rw [← hf,Fin.sum_univ_add]
      rfl
    have hMass := P.bound
    change w≤∑ i : Fin n, weight (p i.castSucc) (p i.succ) at hMass
    refine .inr ⟨a,prefix,fun i k he => Fin.ext (congrArg Fin.val (P.simple he)),
      hj,fun i => P.step ⟨i.val,by have := i.isLt; omega⟩,?_⟩
    omega
  · let q (i : Fin (n+1+1)) : X := if h : i.val<n+1 then p ⟨i.val,h⟩ else y
    have hNew (i : Fin (n+1)) : p i≠y := fun he =>
      hRepeat ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
    have hqI : Function.Injective q := by
      intro i j he
      have hi := i.isLt
      have hj := j.isLt
      apply Fin.ext
      by_cases h₁ : i.val<n+1 <;> by_cases h₂ : j.val<n+1
      · exact congrArg Fin.val (P.simple (by simpa [q,h₁,h₂] using he))
      · exact (hNew ⟨i.val,h₁⟩ (by simpa [q,h₁,h₂] using he)).elim
      · exact (hNew ⟨j.val,h₂⟩ (by simpa [q,h₁,h₂] using he.symm)).elim
      · omega
    have hLast : p (Fin.last n)=x := P.last
    have hqT : DirectedBall.Track arc q := by
      intro i
      have hi := i.isLt
      by_cases h : i.val<n
      · simpa [q,hi,show i.val+1<n+1 by omega] using P.step ⟨i.val,h⟩
      · have he : i=Fin.last n := Fin.ext (by simp; omega)
        subst i
        simpa [q,hLast] using hEdge
    have heq : (∑ i : Fin (n+1), weight (q i.castSucc) (q i.succ)) =
        (∑ i : Fin n, weight (p i.castSucc) (p i.succ))+weight x y := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        have hi := i.isLt
        simp [q,show i.val<n+1 by omega,show i.val+1<n+1 by omega]
      · simp [q,hLast]
    exact .inr ⟨n+1,q,hqI,by simp [q],hqT,by rw [heq]; exact add_le_add_right P.bound _⟩

/-- A nonpositive closed segment can be deleted. A positive one is
returned with its original vertices and exact integer weight. -/
def traceOrCycle {x : X} {w : ℤ} :
    WeightedTrace arc weight x w → PositiveCycle arc weight ⊕ DominatingPath arc weight x w
  | .empty x => .inr ⟨0,fun _ => x,fun _ _ _ => Subsingleton.elim _ _,
      rfl,fun i => Fin.elim0 i,by simp⟩
  | .tail P h => match traceOrCycle P with
    | .inl C => .inl C
    | .inr Q => appendOrCycle arc weight Q h

def extractPositiveCycle (x : X)
    (h : boundedWalkMax arc weight (Fintype.card X) x <
      boundedWalkMax arc weight (Fintype.card X+1) x) : PositiveCycle arc weight := by
  let n := Fintype.card X
  rcases traceOrCycle arc weight (maximizingTrace arc weight (n+1) x) with C|P
  · exact C
  · have hSize := Fintype.card_le_of_injective P.vertex P.simple
    rw [Fintype.card_fin] at hSize
    have hMono (j k : ℕ) (hjk : j≤k) :
        boundedWalkMax arc weight j x≤boundedWalkMax arc weight k x := by
      induction k, hjk using Nat.le_induction with
      | base => exact le_rfl
      | succ i hi ih => exact ih.trans (boundedWalkMax_monotone arc weight i x)
    have hPath := boundedWalkMax_path arc weight P.length P.vertex P.step
    rw [P.last] at hPath
    exact (not_lt_of_ge (P.bound.trans (hPath.trans (hMono _ _ (by dsimp [n]; omega)))) h).elim

end PmrLogGap.Boundary
