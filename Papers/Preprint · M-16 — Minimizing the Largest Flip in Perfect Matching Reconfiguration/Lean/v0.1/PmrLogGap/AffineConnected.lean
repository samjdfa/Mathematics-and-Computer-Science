import PmrLogGap.AffineCap

namespace PmrLogGap.Affine.Core

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

private theorem track_reaches {X : Type*} {adj : X → X → Prop} {n : ℕ}
    (P : SimpleTrack adj n) (k : ℕ) (hk : k≤n) : Relation.ReflTransGen adj (P.at 0) (P.at k) := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact (ih (by omega)).tail (P.step k (by omega))

private theorem reverse_reach {X : Type*} {adj : X → X → Prop} (hS : Symmetric adj)
    {a b : X} (h : Relation.ReflTransGen adj a b) : Relation.ReflTransGen adj b a := by
  induction h with
  | refl => exact .refl
  | tail h he ih => exact (Relation.ReflTransGen.single (hS he)).trans ih

theorem wireAt_step (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4)
    (j : ℕ) (hj : j<2*halfWire occ q g+1) :
    Undirected (g := g) F (wireAt F a t j) (wireAt F a t (j+1)) := by
  by_cases ho : j%2=0
  · let k : Fin (halfWire occ q g+1) := ⟨j/2,by omega⟩
    have hk : k.val=j/2 := rfl
    have he : j=2*k.val := by omega
    rw [he]
    have hL : wireAt F a t (2*k.val)=Sum.inl (activeWireLeft (g := g) F a t k) := by
      by_cases h₀ : k.val=0
      · simp [h₀,activeWireLeft]
      · let l : Fin (halfWire occ q g) := ⟨k.val-1,by have := k.isLt; omega⟩
        rw [show 2*k.val=2*l.val+2 by dsimp [l]; omega,wireAt_left]
        simp [activeWireLeft,h₀,l]
    have hR : wireAt F a t (2*k.val+1)=Sum.inr (activeWireRight (g := g) F a t k) := by
      by_cases h₀ : k.val<halfWire occ q g
      · let l : Fin (halfWire occ q g) := ⟨k.val,h₀⟩
        rw [show 2*k.val+1=2*l.val+1 by rfl,wireAt_right]
        simp [activeWireRight,h₀,l]
      · have hLast : k.val=halfWire occ q g := by have := k.isLt; omega
        simp [hLast,activeWireRight]
    rw [hL,hR]
    exact activeWire_edge F a t k
  · let k : Fin (halfWire occ q g) := ⟨j/2,by omega⟩
    have hk : k.val=j/2 := rfl
    rw [show j=2*k.val+1 by omega,wireAt_right,show 2*k.val+1+1=2*k.val+2 by omega,wireAt_left]
    exact inactiveWire_edge F a t k

private theorem wireAt_reach (F : Incidence occ lit) (a : Occurrence lit) (t : Fin 4)
    (j : ℕ) (hj : j≤2*halfWire occ q g+1) :
    Relation.ReflTransGen (Undirected (g := g) F) (wireAt F a t 0) (wireAt F a t j) := by
  induction j with
  | zero => exact .refl
  | succ j ih => exact (ih (by omega)).tail (wireAt_step F a t j (by omega))

/-- Every actual affine core vertex is connected to its entry
terminal. For option vertices one can choose that option in the
series route; long interiors and private pairs reach their own
marked endpoints along the actual wire edges. -/
theorem affine_core_connected (F : Incidence occ lit) (hq : 0<q) :
    ∀ x y : Vertex (g := g), Relation.ReflTransGen (Undirected F) x y := by
  classical
  let h : 0<v+q := by omega
  let src : Vertex (g := g) := .inr (coreTerminal h)
  let reach (x : Vertex (g := g)) := Relation.ReflTransGen (Undirected F) src x
  have hPath (truth : Fin v → Bool) (a : (j : Fin q) → Option (Fin (lit j))) :
      ∃ n, ∃ P : SimpleTrack (Undirected (g := g) F) n, ∃ T : BlockTimes F P h, ∃ C : RouteChoices T,
        C.truth=truth ∧ C.clause=a ∧ ∀ x, Seen P x → reach x := by
    obtain ⟨n,P,T,hS,_,_,C,hTruth,hClause⟩ := realize_prescribed_route F h truth a
    refine ⟨n,P,T,C,hTruth,hClause,fun x ⟨j,hj,he⟩ => ?_⟩
    have ht := track_reaches P j hj
    exact hS ▸ he ▸ ht
  have hVar (i : Fin v) (b left : Bool) (j : Fin (max 1 (occ i))) :
      reach (onSide left (variablePair i b j)) := by
    obtain ⟨n,P,T,C,hTruth,_,hSeen⟩ := hPath (fun _ => b) (fun _ => none)
    exact hSeen _ ((C.seen_variable i b left j).mpr (by simp [hTruth]))
  have hLit (j : Fin q) (i : Fin (lit j)) (left : Bool) :
      reach (onSide left (clause j (some i))) := by
    let a (k : Fin q) : Option (Fin (lit k)) := if h : j=k then some (h ▸ i) else none
    obtain ⟨n,P,T,C,_,hClause,hSeen⟩ := hPath (fun _ => false) a
    exact hSeen _ ((C.seen_literal j i left).mpr (by simp [hClause,a]))
  obtain ⟨n,P,T,C,_,hClause,hSeen⟩ := hPath (fun _ => false) (fun _ => none)
  have hSep (i : Fin (v+q)) (left : Bool) : reach (onSide left (separator i)) :=
    hSeen _ (T.seen_separator i left)
  have hSkip (j : Fin q) (i : Option (Fin g)) (left : Bool) : reach (onSide left (skipLabel j i)) :=
    hSeen _ ((C.seen_skip j i left).mpr (by simp [hClause]))
  have hMV (a : Occurrence lit) (left : Bool) : reach (onSide left (markedVariable F a)) :=
    hVar (F.positions a).1 (!(F.positive a)) left _
  have hMC (a : Occurrence lit) (left : Bool) : reach (onSide left (markedClause a)) :=
    hLit a.1 a.2 left
  have hPrivate (a : Occurrence lit) (left : Bool) : reach (onSide left (privatePair a)) := by
    cases left
    · have hStart : reach (wireAt F a 0 0) := by simpa [wireLeft] using hMV a true
      have hRoute := hStart.trans (wireAt_reach F a 0 (2*halfWire occ q g+1) le_rfl)
      simpa [wireRight,onSide] using hRoute
    · have hEnd : reach (wireAt F a 2 (2*halfWire occ q g+1)) := by
        simpa [wireRight] using hMV a false
      have hRoute := hEnd.trans (reverse_reach (undirected_symmetric F)
        (wireAt_reach F a 2 (2*halfWire occ q g+1) le_rfl))
      simpa [wireLeft,onSide] using hRoute
  have hW (a : Occurrence lit) (t : Fin 4) (j : Fin (halfWire occ q g)) (left : Bool) :
      reach (onSide left (wirePair a t j)) := by
    have hStart : reach (wireAt F a t 0) := by
      rw [wireAt_first]
      unfold wireLeft
      split_ifs
      · exact hMV a true
      · exact hMC a true
      · exact hPrivate a true
    have hj := j.isLt
    cases left
    · have hRoute := hStart.trans (wireAt_reach F a t (2*j.val+1) (by omega))
      simpa [onSide] using hRoute
    · have hRoute := hStart.trans (wireAt_reach F a t (2*j.val+2) (by omega))
      simpa [onSide] using hRoute
  have hAll (x : C (g := g)) (left : Bool) : reach (onSide left x) := by
    rcases x with (i | ⟨i,b,j⟩ | ⟨j,(i | _)⟩ | a | ⟨j,i⟩ | ⟨a,t,i⟩)
    · exact hSep i left
    · exact hVar i b left j
    · exact hLit j i left
    · exact hSkip j none left
    · exact hPrivate a left
    · exact hSkip j (some i) left
    · exact hW a t i left
  have hr (x : Vertex (g := g)) : reach x := by
    cases x
    · exact hAll _ true
    · exact hAll _ false
  intro x y
  exact (reverse_reach (undirected_symmetric F) (hr x)).trans (hr y)

end PmrLogGap.Affine.Core
