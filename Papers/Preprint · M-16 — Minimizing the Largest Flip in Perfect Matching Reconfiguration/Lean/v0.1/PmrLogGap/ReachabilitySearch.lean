import PmrLogGap.ResidualCycleExtraction

namespace PmrLogGap.Boundary

variable {X : Type*} [Fintype X] [LinearOrder X]
  (arc : X → X → Prop) [DecidableRel arc] (S : Finset X)

def reachLayer : ℕ → Finset X
  | 0 => S
  | k+1 => let R := reachLayer k
    R ∪ Finset.univ.filter (fun y => ∃ x ∈ R, arc x y)

theorem reachLayer_step (k : ℕ) : reachLayer arc S k ⊆ reachLayer arc S (k+1) :=
  fun _ h => Finset.mem_union_left _ h

theorem reachLayer_contains_start (k : ℕ) : S ⊆ reachLayer arc S k := by
  induction k with
  | zero => exact fun _ h => h
  | succ k ih => exact ih.trans (reachLayer_step arc S k)

theorem reachLayer_edge (k : ℕ) {x y : X} (hx : x∈reachLayer arc S k) (hxy : arc x y) :
    y∈reachLayer arc S (k+1) :=
  Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,hxy⟩)

theorem reachLayer_stable :
    reachLayer arc S (Fintype.card X+1)=reachLayer arc S (Fintype.card X) := by
  let R := reachLayer arc S
  have hProp (j : ℕ) (h : R (j+1)=R j) : R (j+1+1)=R (j+1) := by
    change R (j+1) ∪ _ = _
    rw [h]
    exact h
  have hGrow (j : ℕ) (h : R (j+1)≠R j) : j+1≤(R (j+1)).card := by
    induction j with
    | zero =>
      have ht := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨reachLayer_step arc S 0,Ne.symm h⟩)
      omega
    | succ j ih =>
      have hPrev : R (j+1)≠R j := fun he => h (hProp j he)
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨reachLayer_step arc S (j+1),Ne.symm h⟩)
      have := ih hPrev
      omega
  by_contra h
  have := hGrow (Fintype.card X) h
  have := Finset.card_le_univ (R (Fintype.card X+1))
  omega

theorem reachLayer_closed {x y : X} (hx : x∈reachLayer arc S (Fintype.card X))
    (hxy : arc x y) : y∈reachLayer arc S (Fintype.card X) := by
  rw [← reachLayer_stable arc S]
  exact reachLayer_edge arc S _ hx hxy

structure ReachPath (R : Finset X) (y : X) where
  length : ℕ
  vertex : Fin (length+1) → X
  simple : Function.Injective vertex
  first : vertex 0∈S
  last : vertex (Fin.last length)=y
  step : DirectedBall.Track arc vertex
  contained : ∀ i, vertex i∈R

/-- Backtrack through the first reached layers. Each step reveals
a strictly earlier vertex, so the resulting route is simple. -/
def traceReachLayer (k : ℕ) (y : X) (hy : y∈reachLayer arc S k) :
    ReachPath arc S (reachLayer arc S k) y := by
  induction k generalizing y with
  | zero => exact ⟨0,fun _ => y,fun _ _ _ => Subsingleton.elim _ _,hy,rfl,
      fun i => Fin.elim0 i,fun _ => hy⟩
  | succ k ih =>
    let R := reachLayer arc S k
    by_cases hOld : y∈R
    · let P := ih y hOld
      exact ⟨P.length,P.vertex,P.simple,P.first,P.last,P.step,
        fun i => reachLayer_step arc S k (P.contained i)⟩
    · let Q := R.filter (fun x => arc x y)
      have hQ : Q.Nonempty := by
        have h := (Finset.mem_union.mp hy).resolve_left hOld
        obtain ⟨_,x,hx,hxy⟩ := Finset.mem_filter.mp h
        exact ⟨x,Finset.mem_filter.mpr ⟨hx,hxy⟩⟩
      let x := Q.min' hQ
      have hx := Finset.mem_filter.mp (Finset.min'_mem Q hQ)
      let P := ih x hx.1
      let n := P.length
      let p (i : Fin (n+1+1)) : X := if h : i.val<n+1 then P.vertex ⟨i.val,h⟩ else y
      have hDistinct (i : Fin (n+1)) : P.vertex i≠y :=
        fun he => hOld (he ▸ P.contained i)
      have hSimple : Function.Injective p := by
        intro i j he
        have hi := i.isLt
        have hj := j.isLt
        apply Fin.ext
        by_cases h₁ : i.val<n+1 <;> by_cases h₂ : j.val<n+1
        · exact congrArg Fin.val (P.simple (by simpa [p,h₁,h₂] using he))
        · exact (hDistinct ⟨i.val,h₁⟩ (by simpa [p,h₁,h₂] using he)).elim
        · exact (hDistinct ⟨j.val,h₂⟩ (by simpa [p,h₁,h₂] using he.symm)).elim
        · omega
      refine ⟨n+1,p,hSimple,by simpa [p] using P.first,by simp [p],?_,?_⟩
      · intro i
        have hi := i.isLt
        by_cases h : i.val<n
        · simpa [p,hi,show i.val+1<n+1 by omega] using P.step ⟨i.val,h⟩
        · have he : i=Fin.last n := Fin.ext (by simp; omega)
          subst i
          have hLast : P.vertex (Fin.last n)=x := P.last
          simpa [p,hLast] using hx.2
      · intro i
        by_cases h : i.val<n+1
        · exact reachLayer_step arc S k (by simpa [p,h] using P.contained ⟨i.val,h⟩)
        · simpa [p,h] using hy

end PmrLogGap.Boundary
