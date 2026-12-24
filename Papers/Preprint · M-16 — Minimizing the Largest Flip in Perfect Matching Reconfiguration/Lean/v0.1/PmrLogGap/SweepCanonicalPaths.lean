import PmrLogGap.SweepSuffixComponents
import PmrLogGap.SweepSuffixGuesses

namespace PmrLogGap.Boundary

variable {E V : Type*} [DecidableEq E] [Fintype E] [DecidableEq V]

structure MarkedDirectedPath {X : Type*} (arc : X → X → Prop) (marked : X → Prop) (source : X) where
  extra : ℕ
  vertex : Fin (extra+2) ↪ X
  first : vertex 0=source
  last_marked : marked (vertex (Fin.last (extra+1)))
  steps : ∀ i : Fin (extra+1), arc (vertex i.castSucc) (vertex i.succ)
  interior : ∀ i : Fin (extra+2), 0<i.val → i.val<extra+1 → ¬ marked (vertex i)
  closed : ∀ a b, arc a b → (a∈Set.range vertex ↔ b∈Set.range vertex)

namespace MarkedDirectedPath

variable {X : Type*} {arc : X → X → Prop} {marked : X → Prop} {x y : X}

def finish (P : MarkedDirectedPath arc marked x) : X :=
  P.vertex (Fin.last (P.extra+1))

theorem source_mem (P : MarkedDirectedPath arc marked x) : x∈Set.range P.vertex :=
  ⟨0,P.first⟩

theorem finish_mem (P : MarkedDirectedPath arc marked x) : P.finish∈Set.range P.vertex :=
  ⟨_,rfl⟩

theorem source_ne_finish (P : MarkedDirectedPath arc marked x) : x≠P.finish := by
  intro h
  have hi := P.vertex.injective (P.first.trans h)
  have hh := congrArg Fin.val hi
  simp at hh

theorem finish_incoming (P : MarkedDirectedPath arc marked x) : ∃ z, arc z P.finish := by
  exact ⟨_,P.steps (Fin.last P.extra)⟩

theorem source_outgoing (P : MarkedDirectedPath arc marked x) : ∃ z, arc x z := by
  rw [← P.first]
  exact ⟨_,P.steps 0⟩

theorem all_in_closed (P : MarkedDirectedPath arc marked x) (S : Set X)
    (hS : ∀ a b, arc a b → (a∈S ↔ b∈S)) :
    ∀ j, P.vertex j∈S ↔ x∈S := by
  intro j
  induction j using Fin.induction with
  | zero => rw [P.first]
  | succ i ih => exact ((hS _ _ (P.steps i)).symm.trans ih)

theorem in_range_with_no_incoming (P : MarkedDirectedPath arc marked x)
    (h : y∈Set.range P.vertex) (hy : ¬ ∃ a, arc a y) : y=x := by
  obtain ⟨i,rfl⟩ := h
  cases i using Fin.cases with
  | zero => exact P.first
  | succ j => exact (hy ⟨_,P.steps j⟩).elim

theorem in_range_with_no_outgoing (P : MarkedDirectedPath arc marked x)
    (h : y∈Set.range P.vertex) (hy : ¬ ∃ a, arc y a) : y=P.finish := by
  obtain ⟨i,rfl⟩ := h
  by_cases hi : i.val=P.extra+1
  · exact congrArg P.vertex (Fin.ext hi)
  · let j : Fin (P.extra+1) := ⟨i.val,by have := i.isLt; omega⟩
    have hj : j.castSucc=i := Fin.ext rfl
    have ha := P.steps j
    rw [hj] at ha
    exact (hy ⟨_,ha⟩).elim

theorem different_source_ranges (P : MarkedDirectedPath arc marked x)
    (Q : MarkedDirectedPath arc marked y) (hne : x≠y) (hy : ¬ ∃ a, arc a y) :
    Disjoint (Set.range P.vertex) (Set.range Q.vertex) := by
  apply Set.disjoint_left.mpr
  intro a ha hb
  obtain ⟨i,rfl⟩ := hb
  have hY := (Q.all_in_closed _ P.closed i).mp ha
  exact hne (P.in_range_with_no_incoming hY hy).symm

theorem vertex_side_phase (P : MarkedDirectedPath arc marked x) (side : X → Bool)
    (hSide : ∀ a b, arc a b → side a≠side b) (j : Fin (P.extra+2)) :
    side (P.vertex j)=pathPhase (side x) j.val := by
  induction j using Fin.induction with
  | zero => simp [P.first,pathPhase]
  | succ i ih =>
    have h := hSide _ _ (P.steps i)
    have hn : side (P.vertex i.succ)= !(side (P.vertex i.castSucc)) := by
      revert h
      cases side (P.vertex i.castSucc) <;> cases side (P.vertex i.succ) <;> simp
    rw [hn,ih]
    unfold pathPhase
    have h₀ : i.val%2=0 ∨ i.val%2=1 := by omega
    rcases h₀ with h₀|h₀
    · have h₁ : i.succ.val%2≠0 := by simp only [Fin.val_succ]; omega
      simp [h₀,h₁]
    · have h₁ : i.succ.val%2=0 := by simp only [Fin.val_succ]; omega
      simp [h₀,h₁]

theorem odd_iff_opposite (P : MarkedDirectedPath arc marked x) (side : X → Bool)
    (hSide : ∀ a b, arc a b → side a≠side b) :
    P.extra%2=0 ↔ side x≠side P.finish := by
  have h := P.vertex_side_phase side hSide (Fin.last (P.extra+1))
  change side P.finish=pathPhase (side x) (P.extra+1) at h
  rw [h]
  by_cases he : P.extra%2=0
  · have ho : (P.extra+1)%2≠0 := by omega
    cases side x <;> simp [pathPhase,he,ho]
  · have ho : (P.extra+1)%2=0 := by omega
    simp [pathPhase,he,ho]

end MarkedDirectedPath

structure MarkedPathInventory {X : Type*} (arc : X → X → Prop) (marked : X → Prop) where
  path : ∀ x, marked x → (∃ y, arc x y) → MarkedDirectedPath arc marked x
  no_through : ∀ x, marked x → (∃ a, arc a x) → ¬ ∃ b, arc x b
  sink_covered : ∀ y, marked y → (∃ a, arc a y) →
    ∃ x hx hOut, (path x hx hOut).finish=y

/-- The directed marked paths collectively exhaust all marked
vertices incident with a disagreement edge. Disjointness follows
from closure of each actual path and the absence of predecessors
at each source. -/
theorem canonical_marked_suffix_paths
    (l r : E → V) (Z : Finset V) (M N : Finset E)
    (side : V → Bool) (hL : ∀ e, side (l e)=true) (hR : ∀ e, side (r e)=false)
    (dM dN : V → Prop) [DecidablePred dM] [DecidablePred dN]
    (hM : CoversExactly l r dM M) (hN : CoversExactly l r dN N) :
    Nonempty (MarkedPathInventory (SuffixArc l r Z M N) (SuffixMarked l r Z M N dM dN)) := by
  classical
  let arc := SuffixArc l r Z M N
  let marked := SuffixMarked l r Z M N dM dN
  have hNo (x : Z) (hx : marked x) (hi : ∃ a, arc a x) (ho : ∃ b, arc x b) : False := by
    obtain ⟨a,ha⟩ := hi
    obtain ⟨b,hb⟩ := ho
    exact marked_suffix_no_through_arc l r Z M N side hL hR dM dN hM hN hx ha hb
  have mk (x : Z) (hx : marked x) (ho : ∃ y, arc x y) :
      Nonempty (MarkedDirectedPath arc marked x) := by
    obtain ⟨n,v,hn,h₀,hi,h₁,hs,hm,hc⟩ :=
      marked_suffix_source_component l r Z M N side hL hR dM dN hM hN x hx ho
    cases n with
    | zero => omega
    | succ n => exact ⟨⟨n,⟨v,hi⟩,h₀,h₁,hs,hm,hc⟩⟩
  let P (x : Z) (hx : marked x) (ho : ∃ y, arc x y) := Classical.choice (mk x hx ho)
  refine ⟨⟨P,hNo,?_⟩⟩
  intro y hy hyin
  have hSwap (x : Z) : marked x ↔ SuffixMarked l r Z N M dN dM x := by
    simp only [marked,SuffixMarked,Finset.union_comm M N]
    tauto
  have hyout : ∃ a, SuffixArc l r Z N M y a := by
    obtain ⟨a,ha⟩ := hyin
    exact ⟨a,(suffix_arc_reverse l r Z M N a y).mp ha⟩
  obtain ⟨n,v,hn,hStart,hi,hEnd,hStep,_,_⟩ :=
    marked_suffix_source_component l r Z N M side hL hR dN dM hN hM y (hSwap y |>.mp hy) hyout
  let x := v (Fin.last n)
  have hx : marked x := (hSwap x).mpr hEnd
  have hxo : ∃ a, arc x a := by
    let i : Fin n := ⟨n-1,by omega⟩
    have hi : i.succ=Fin.last n := Fin.ext (by dsimp [i]; omega)
    have hh := (suffix_arc_reverse l r Z M N (v i.succ) (v i.castSucc)).mpr (hStep i)
    rw [hi] at hh
    exact ⟨_,hh⟩
  let Q := P x hx hxo
  have hSame (i : Fin (n+1)) : v i∈Set.range Q.vertex ↔ y∈Set.range Q.vertex := by
    induction i using Fin.induction with
    | zero => rw [hStart]
    | succ i ih =>
      exact (Q.closed _ _ ((suffix_arc_reverse l r Z M N _ _).mpr (hStep i))).trans ih
  have hY := (hSame (Fin.last n)).mp Q.source_mem
  exact ⟨x,hx,hxo,(Q.in_range_with_no_outgoing hY (hNo y hy hyin)).symm⟩

end PmrLogGap.Boundary
