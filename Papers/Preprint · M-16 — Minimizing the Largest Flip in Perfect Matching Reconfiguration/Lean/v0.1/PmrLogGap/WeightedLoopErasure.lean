import PmrLogGap.BoundaryPotentials

open scoped BigOperators

namespace PmrLogGap.Boundary

variable {X : Type*} [Fintype X]

private def pathMass (weight : X → X → ℤ) {n : ℕ} (p : Fin (n+1) → X) : ℤ :=
  ∑ i : Fin n, weight (p i.castSucc) (p i.succ)

/-- A directed walk is dominated by a simple path with the same
last vertex when all simple directed cycles have nonpositive mass.
Appending a repeated endpoint identifies precisely one cycle. -/
theorem weighted_loop_erasure (arc : X → X → Prop) (weight : X → X → ℤ)
    (noPositive : ∀ n, 0 < n → ∀ c : Fin n → X, Function.Injective c →
      (∀ i, arc (c i) (c (RelativeRoute.next i))) →
      (∑ i, weight (c i) (c (RelativeRoute.next i))) ≤ 0)
    {y : X} {w : ℤ} (P : WeightedWalk arc weight y w) :
    ∃ (n : ℕ) (p : Fin (n+1) → X), Function.Injective p ∧ p (Fin.last n) = y ∧
      DirectedBall.Track arc p ∧ w ≤ pathMass weight p := by
  classical
  induction P with
  | empty x =>
    exact ⟨0,fun _ => x,fun _ _ _ => Subsingleton.elim _ _,rfl,
      fun i => Fin.elim0 i,by simp [pathMass]⟩
  | @tail x y w _ hEdge ih =>
    obtain ⟨n,p,hp,hLast,hTrack,hMass⟩ := ih
    by_cases hRepeat : y ∈ Set.range p
    · obtain ⟨j,hj⟩ := hRepeat
      let a := j.val
      let b := n-a
      have hab : a+b=n := by have := j.isLt; dsimp [a,b]; omega
      let prefix (i : Fin (a+1)) : X := p ⟨i.val,by have := i.isLt; omega⟩
      let c (i : Fin (b+1)) : X := p ⟨a+i.val,by have := i.isLt; omega⟩
      have hc : Function.Injective c := by
        intro i k he
        have h := congrArg Fin.val (hp he)
        apply Fin.ext
        exact Nat.add_left_cancel h
      have hy : c 0 = y := by simpa [c,a] using hj
      have hcx : c (Fin.last b) = x := by simpa [c,hab] using hLast
      have hArc (i : Fin (b+1)) : arc (c i) (c (RelativeRoute.next i)) := by
        have hi := i.isLt
        by_cases h : i.val < b
        · have he : (RelativeRoute.next i).val = i.val+1 := Nat.mod_eq_of_lt (by omega)
          let k : Fin n := ⟨a+i.val,by omega⟩
          have hstep := hTrack k
          change arc (p ⟨a+i.val,by omega⟩) (p ⟨a+(RelativeRoute.next i).val,by
            have := (RelativeRoute.next i).isLt; omega⟩)
          rw [he]
          exact hstep
        · have hi' : i = Fin.last b := Fin.ext (by simp; omega)
          subst i
          have he : RelativeRoute.next (Fin.last b) = 0 := by
            apply Fin.ext
            simp [RelativeRoute.next]
          rw [he,hy,hcx]
          exact hEdge
      have hCost := noPositive (b+1) (by omega) c hc hArc
      have hCycle :
          (∑ i : Fin (b+1), weight (c i) (c (RelativeRoute.next i))) =
            pathMass weight c+weight x y := by
        rw [Fin.sum_univ_castSucc]
        unfold pathMass
        congr 1
        · refine Finset.sum_congr rfl (fun i _ => ?_)
          have he : RelativeRoute.next i.castSucc = i.succ :=
            Fin.ext (Nat.mod_eq_of_lt (by have := i.isLt; omega))
          rw [he]
        · have he : RelativeRoute.next (Fin.last b) = 0 := by
            apply Fin.ext
            simp [RelativeRoute.next]
          rw [he,hy,hcx]
      have hSplit : pathMass weight p = pathMass weight prefix+pathMass weight c := by
        unfold pathMass
        rw [← hab] at p
        change (∑ i : Fin (a+b), weight (p i.castSucc) (p i.succ)) = _
        rw [Fin.sum_univ_add]
        rfl
      have hPre : DirectedBall.Track arc prefix := by
        intro i
        exact hTrack ⟨i.val,by have := i.isLt; omega⟩
      refine ⟨a,prefix,?_,hj,hPre,?_⟩
      · exact fun i j he => Fin.ext (congrArg Fin.val (hp he))
      · rw [hCycle] at hCost
        linarith
    · let q (i : Fin (n+1+1)) : X :=
        if h : i.val < n+1 then p ⟨i.val,h⟩ else y
      have hqI : Function.Injective q := by
        intro i j he
        have hi := i.isLt
        have hj := j.isLt
        apply Fin.ext
        by_cases h₁ : i.val < n+1 <;> by_cases h₂ : j.val < n+1
        · exact congrArg Fin.val (hp (by simpa [q,h₁,h₂] using he))
        · exact (hRepeat ⟨⟨i.val,h₁⟩,by simpa [q,h₁,h₂] using he⟩).elim
        · exact (hRepeat ⟨⟨j.val,h₂⟩,by simpa [q,h₁,h₂] using he.symm⟩).elim
        · omega
      have hqT : DirectedBall.Track arc q := by
        intro i
        have hi := i.isLt
        by_cases H : i.val < n
        · simpa [q,hi,show i.val+1<n+1 by omega] using hTrack ⟨i.val,H⟩
        · have hi' : i = Fin.last n := Fin.ext (by simp; omega)
          subst i
          simpa [q,hLast] using hEdge
      have heq : pathMass weight q = pathMass weight p+weight x y := by
        unfold pathMass
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl (fun i _ => ?_)
          have hi := i.isLt
          simp [q,show i.val<n+1 by omega,show i.val+1<n+1 by omega]
        · simp [q,hLast]
      exact ⟨n+1,q,hqI,by simp [q],hqT,by rw [heq]; exact add_le_add_right hMass _⟩

/-- The integer walk bound entering the assignment-label argument. -/
theorem weighted_walk_bound (arc : X → X → Prop) (weight : X → X → ℤ)
    (noPositive : ∀ n, 0 < n → ∀ c : Fin n → X, Function.Injective c →
      (∀ i, arc (c i) (c (RelativeRoute.next i))) →
      (∑ i, weight (c i) (c (RelativeRoute.next i))) ≤ 0)
    (C : ℕ) (hweight : ∀ x y, arc x y → weight x y ≤ C)
    (y : X) (w : ℤ) (p : WeightedWalk arc weight y w) :
    w ≤ ((Fintype.card X*C:ℕ):ℤ) := by
  obtain ⟨n,q,hi,_,hq,hb⟩ := weighted_loop_erasure arc weight noPositive p
  have hc : n ≤ Fintype.card X := by
    have H := Fintype.card_le_of_injective q hi
    rw [Fintype.card_fin] at H
    omega
  apply hb.trans
  unfold pathMass
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hweight _ _ (hq i))
  simp only [Finset.sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul] at hsum
  exact hsum.trans (by
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))

end PmrLogGap.Boundary
