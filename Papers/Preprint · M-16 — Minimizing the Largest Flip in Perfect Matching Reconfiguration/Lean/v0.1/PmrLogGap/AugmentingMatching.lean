import PmrLogGap.ReachabilitySearch
import PmrLogGap.BestResponseImprovement

namespace PmrLogGap.Boundary

open RelativeRoute

variable {B W : Type*} [Fintype B] [DecidableEq B] [Fintype W] [LinearOrder W]
  (adj : B → W → Prop) [DecidableRel adj]

structure PartialAssignment (S : Finset B) where
  col : S → W
  injective : Function.Injective col
  legal : ∀ b, adj b.val (col b)

def assignmentArc {S : Finset B} (M : PartialAssignment adj S) (x y : W) : Prop :=
  ∃ b : S, M.col b=x ∧ adj b.val y

instance {S : Finset B} (M : PartialAssignment adj S) : DecidableRel (assignmentArc adj M) :=
  fun x y => inferInstanceAs (Decidable (∃ b : S, M.col b=x ∧ adj b.val y))

def assignmentStart (b : B) : Finset W := Finset.univ.filter (adj b)

def usedColumns {S : Finset B} (M : PartialAssignment adj S) : Finset W :=
  Finset.univ.image M.col

theorem usedColumns_iff {S : Finset B} (M : PartialAssignment adj S) (w : W) :
    w∈usedColumns adj M ↔ ∃ b, M.col b=w := by
  simp [usedColumns]

private def trailSuccessor {n : ℕ} (p : Fin (n+1) → W) (x : W) : W := by
  let P := (Finset.univ : Finset (Fin n)).filter (fun i => p i.castSucc=x)
  exact if h : P.Nonempty then p (P.min' h).succ else x

private theorem trail_on {n : ℕ} (p : Fin (n+1) → W) (hp : Function.Injective p) (i : Fin n) :
    trailSuccessor p (p i.castSucc)=p i.succ := by
  let P := (Finset.univ : Finset (Fin n)).filter (fun j => p j.castSucc=p i.castSucc)
  have h : P.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have hi := (Finset.mem_filter.mp (Finset.min'_mem P h)).2
  have he : P.min' h=i := Fin.ext (congrArg Fin.val (hp hi))
  change (if h : P.Nonempty then p (P.min' h).succ else p i.castSucc)=_
  rw [dif_pos h,he]

private theorem trail_off {n : ℕ} (p : Fin (n+1) → W) {x : W}
    (h : x∉Set.range p) : trailSuccessor p x=x := by
  unfold trailSuccessor
  dsimp only
  rw [dif_neg]
  rintro ⟨i,hi⟩
  exact h ⟨i.castSucc,(Finset.mem_filter.mp hi).2⟩

/-- Extend the assignment through a simple alternating path.
The rotation is computed by finding each old column's index
on the path. The unoccupied terminal serves as its final slot. -/
def augmentAssignment {S : Finset B} (M : PartialAssignment adj S)
    (b : B) (hb : b∉S) {R : Finset W} {y : W}
    (P : ReachPath (assignmentArc adj M) (assignmentStart adj b) R y)
    (hy : y∉usedColumns adj M) : PartialAssignment adj (insert b S) := by
  let n := P.length
  let p := P.vertex
  let col (i : (insert b S : Finset B)) : W :=
    if hi : i.val∈S then trailSuccessor p (M.col ⟨i.val,hi⟩) else p 0
  let pre (i : (insert b S : Finset B)) : W :=
    if hi : i.val∈S then M.col ⟨i.val,hi⟩ else y
  have hOut (i : (insert b S : Finset B)) (hi : i.val∉S) : i.val=b :=
    (Finset.mem_insert.mp i.property).resolve_right hi
  have hFresh (i : S) : M.col i≠y := fun he => hy ((usedColumns_iff adj M y).mpr ⟨i,he⟩)
  let σ := NicePath.extendPermutation p P.simple (cycleShift (show 0<n+1 by omega))
  have hOn (i : Fin (n+1)) : σ (p i)=p (next i) := by
    rw [show σ (p i)=p (cycleShift (show 0<n+1 by omega) i) by
      exact NicePath.extendPermutation_on p P.simple _ i,cycleShift_apply]
  have hOld (i : S) : col ⟨i.val,Finset.mem_insert_of_mem i.property⟩=σ (M.col i) ∧
      adj i.val (trailSuccessor p (M.col i)) := by
    change trailSuccessor p (M.col i)=σ (M.col i) ∧ _
    by_cases hIn : M.col i∈Set.range p
    · obtain ⟨k,hk⟩ := hIn
      have hk' : k.val<n := by
        have hkn := k.isLt
        by_contra hn
        have he : k=Fin.last n := Fin.ext (by simp; omega)
        exact hFresh i (hk.symm.trans (he ▸ P.last))
      let l : Fin n := ⟨k.val,hk'⟩
      have he : l.castSucc=k := Fin.ext rfl
      have hp : p l.castSucc=M.col i := he ▸ hk
      have hn : next l.castSucc=l.succ :=
        Fin.ext (Nat.mod_eq_of_lt (by have := l.isLt; omega))
      have hTrail := trail_on p P.simple l
      rw [hp] at hTrail
      refine ⟨hTrail.trans ?_,?_⟩
      · rw [← hp,hOn,hn]
      · obtain ⟨j,hj,hAdj⟩ := P.step l
        have hij : j=i := M.injective (hj.trans hp)
        rw [hTrail,← hij]
        exact hAdj
    · rw [trail_off p hIn]
      exact ⟨(NicePath.extendPermutation_off p P.simple _ _ hIn).symm,M.legal i⟩
  have hPre : Function.Injective pre := by
    intro i j he
    by_cases hi : i.val∈S <;> by_cases hj : j.val∈S
    · exact Subtype.ext (congrArg Subtype.val (M.injective (by simpa [pre,hi,hj] using he)))
    · exact (hFresh ⟨i.val,hi⟩ (by simpa [pre,hi,hj] using he)).elim
    · exact (hFresh ⟨j.val,hj⟩ (by simpa [pre,hi,hj] using he.symm)).elim
    · exact Subtype.ext ((hOut i hi).trans (hOut j hj).symm)
  have hCol : col=σ ∘ pre := by
    funext i
    by_cases hi : i.val∈S
    · exact hOld ⟨i.val,hi⟩ |>.1
    · have hLast : p (Fin.last n)=y := P.last
      have h0 : next (Fin.last n)=0 := Fin.ext (by simp [next])
      change col i=σ (pre i)
      rw [show col i=p 0 by simp [col,hi],show pre i=y by simp [pre,hi],← hLast,hOn,h0]
  refine ⟨col,?_,?_⟩
  · rw [hCol]
    exact σ.injective.comp hPre
  · intro i
    by_cases hi : i.val∈S
    · simpa [col,hi] using (hOld ⟨i.val,hi⟩).2
    · have hFirst := (Finset.mem_filter.mp P.first).2
      simpa [col,hi,hOut i hi] using hFirst

structure AssignmentObstruction where
  rows : Finset B
  columns : Finset W
  insufficient : columns.card<rows.card
  contains : ∀ b∈rows, ∀ w, adj b w → w∈columns

theorem AssignmentObstruction.no_perfect (H : AssignmentObstruction adj) :
    ¬ Nonempty (Perfect adj) := by
  rintro ⟨M⟩
  have hh : H.rows.image M.val ⊆ H.columns := by
    intro w hw
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hw
    exact H.contains b hb _ (M.property b)
  have hc := Finset.card_le_card hh
  rw [Finset.card_image_of_injective _ M.val.injective] at hc
  exact (not_le_of_gt H.insufficient) hc

/-- If all reached columns are occupied, their owners together
with the new row have one more member than the reached set.
Closure makes this an actual obstruction to a perfect assignment. -/
def reachedObstruction {S : Finset B} (M : PartialAssignment adj S)
    (b : B) (hb : b∉S)
    (hFull : reachLayer (assignmentArc adj M) (assignmentStart adj b) (Fintype.card W) ⊆
      usedColumns adj M) : AssignmentObstruction adj := by
  let R := reachLayer (assignmentArc adj M) (assignmentStart adj b) (Fintype.card W)
  let U := (Finset.univ : Finset S).filter (fun i => M.col i∈R)
  let valEmbedding : S ↪ B := ⟨Subtype.val,Subtype.val_injective⟩
  let T := U.map valEmbedding
  have hU : U.image M.col=R := by
    ext w
    constructor
    · rintro hw
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
      exact (Finset.mem_filter.mp hi).2
    · intro hw
      obtain ⟨i,hi⟩ := (usedColumns_iff adj M w).mp (hFull hw)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.symm ▸ hw⟩,hi⟩
  have hT : T.card=R.card := by
    dsimp only [T]
    rw [Finset.card_map,← hU,Finset.card_image_of_injective _ M.injective]
  have hbT : b∉T := by
    intro h
    obtain ⟨i,_,he⟩ := Finset.mem_map.mp h
    exact hb (he ▸ i.property)
  refine ⟨insert b T,R,by rw [Finset.card_insert_of_notMem hbT,hT]; omega,?_⟩
  intro i hi w hiw
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact reachLayer_contains_start _ _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hiw⟩)
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    have hCol := (Finset.mem_filter.mp hj).2
    exact reachLayer_closed _ _ hCol ⟨j,rfl,hiw⟩

def extendAssignment {S : Finset B} (M : PartialAssignment adj S) (b : B) (hb : b∉S) :
    PartialAssignment adj (insert b S) ⊕ AssignmentObstruction adj := by
  let R := reachLayer (assignmentArc adj M) (assignmentStart adj b) (Fintype.card W)
  let free := R \ usedColumns adj M
  by_cases h : free.Nonempty
  · let y := free.min' h
    have hy := Finset.mem_sdiff.mp (Finset.min'_mem free h)
    exact .inl (augmentAssignment adj M b hb (traceReachLayer _ _ _ y hy.1) hy.2)
  · exact .inr (reachedObstruction adj M b hb (fun y hy => by
      by_contra hn
      exact h ⟨y,Finset.mem_sdiff.mpr ⟨hy,hn⟩⟩))

end PmrLogGap.Boundary
