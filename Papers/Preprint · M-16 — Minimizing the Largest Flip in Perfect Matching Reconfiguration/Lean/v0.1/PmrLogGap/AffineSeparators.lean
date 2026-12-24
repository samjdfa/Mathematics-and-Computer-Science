import PmrLogGap.SeriesCuts

namespace PmrLogGap.Affine.Core

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

def onWire (x : Vertex (occ := occ) (lit := lit) (g := g)) : Prop :=
  ∃ a t j, x = Sum.inl (wirePair a t j) ∨ x = Sum.inr (wirePair a t j)

private def leftOwner (i : Fin (v+q)) : ℕ := if i.val=0 then v+q-1 else i.val-1

private def coreOwner (left : Bool) : C (occ := occ) (lit := lit) (g := g) → ℕ
  | .inl i => if left then leftOwner i else i.val
  | .inr (.inl i) => i.1.val
  | .inr (.inr (.inl j)) => v+j.1.val
  | .inr (.inr (.inr (.inl _))) => 0
  | .inr (.inr (.inr (.inr (.inl j)))) => v+j.1.val
  | .inr (.inr (.inr (.inr (.inr _)))) => 0

def vertexBlock (x : Vertex (occ := occ) (lit := lit) (g := g)) : ℕ :=
  Sum.elim (coreOwner true) (coreOwner false) x

private theorem following_owner (i : Fin (v+q)) : leftOwner (following i)=i.val := by
  have hi := i.isLt
  by_cases h : i.val+1 < v+q
  · simp [following,leftOwner,Nat.mod_eq_of_lt h,show i.val+1 ≠ 0 by omega]
  · have he : i.val+1 = v+q := by omega
    simp [following,leftOwner,he]
    omega

theorem vertexBlock_entry (i : Fin (v+q)) :
    vertexBlock (Sum.inr (separator (occ := occ) (lit := lit) (g := g) i))=i.val := rfl

theorem vertexBlock_exit (i : Fin (v+q)) :
    vertexBlock (Sum.inl (separator (occ := occ) (lit := lit) (g := g) (following i)))=i.val :=
  following_owner i

/-- Once wire interiors are excluded, the only edges between
different block owners are separator edges between consecutive
blocks. The label of that separator is uniquely the later block. -/
theorem edge_same_block_or_separator (F : Incidence occ lit)
    (x y : C (g := g)) (he : Edge F x y)
    (hx : ¬ onWire (Sum.inl x)) (hy : ¬ onWire (Sum.inr y)) :
    coreOwner true x = coreOwner false y ∨
      ∃ i : Fin (v+q), i.val ≠ 0 ∧ x = separator i ∧ y = separator i := by
  cases he with
  | join i h => exact Or.inr ⟨i,h,rfl,rfl⟩
  | vEnter => exact Or.inl rfl
  | vPair => exact Or.inl rfl
  | vBetween => exact Or.inl rfl
  | vExit i a j h => exact Or.inl (following_owner (variableBlock i))
  | cEnter => exact Or.inl rfl
  | cLiteral => exact Or.inl rfl
  | cExit i j => exact Or.inl (following_owner (clauseBlock i))
  | skipDirect => exact Or.inl rfl
  | skipEnter => exact Or.inl rfl
  | skipInternal => exact Or.inl rfl
  | skipExit => exact Or.inl rfl
  | wireEnter a t j h => exact (hy ⟨a,t,j,Or.inr rfl⟩).elim
  | wireInternal a t j k h => exact (hx ⟨a,t,j,Or.inl rfl⟩).elim
  | wireExit a t j h => exact (hx ⟨a,t,j,Or.inl rfl⟩).elim

def separatorNumber (j : Fin (v+q-1)) : Fin (v+q) :=
  ⟨j.val+1,by have := j.isLt; omega⟩

/-- The wire-free core path meets each original separator in order.
Its block intervals are therefore traversed exactly once. -/
theorem path_crosses_all_separators (F : Incidence occ lit) (h : 0 < v+q) {n : ℕ}
    (P : SimpleTrack (Undirected (g := g) F) n)
    (hStart : P.at 0 = .inr (separator ⟨0,h⟩))
    (hEnd : P.at n = .inl (separator ⟨0,h⟩))
    (hWire : ∀ i ≤ n, ¬ onWire (P.at i)) :
    ∃ k : Fin (v+q-1) → ℕ, StrictMono k ∧ ∀ j,
      k j < n ∧ P.at (k j) = .inl (separator (separatorNumber j)) ∧
        P.at (k j+1) = .inr (separator (separatorNumber j)) := by
  let side (j : Fin (v+q-1)) (x : Vertex (occ := occ) (lit := lit) (g := g)) := decide (j.val < vertexBlock x)
  let left (j : Fin (v+q-1)) : Vertex (occ := occ) (lit := lit) (g := g) :=
    .inl (separator (separatorNumber j))
  let right (j : Fin (v+q-1)) : Vertex (occ := occ) (lit := lit) (g := g) :=
    .inr (separator (separatorNumber j))
  -- Restrict the relation to the actual wire-free path.
  let rel (x y : Vertex (occ := occ) (lit := lit) (g := g)) :=
    Undirected F x y ∧ ¬ onWire x ∧ ¬ onWire y
  let P' : SimpleTrack rel n :=
    ⟨P.at,P.injectiveOn,fun i hi => ⟨P.step i hi,hWire i hi.le,hWire (i+1) (by omega)⟩⟩
  have hOwnerL (j : Fin (v+q-1)) : vertexBlock (left j) = j.val := by
    simp [left,vertexBlock,coreOwner,separator,separatorNumber,leftOwner]
  have hOwnerR (j : Fin (v+q-1)) : vertexBlock (right j) = j.val+1 := rfl
  have hBridge (j : Fin (v+q-1)) (x y : Vertex (occ := occ) (lit := lit) (g := g))
      (he : rel x y) (hn : side j x ≠ side j y) :
      (x=left j ∧ y=right j) ∨ (x=right j ∧ y=left j) := by
    have hIndex (i : Fin (v+q)) (hi : i.val ≠ 0)
        (he : side j (.inl (separator i)) ≠ side j (.inr (separator i))) : i = separatorNumber j := by
      apply Fin.ext
      change i.val=j.val+1
      by_contra hn
      apply he
      change decide (j.val < leftOwner i) = decide (j.val < i.val)
      unfold leftOwner
      rw [if_neg hi]
      exact congrArg decide (propext (by omega))
    cases x with
    | inl x =>
      cases y with
      | inl y => exact he.1.elim
      | inr y =>
        rcases edge_same_block_or_separator F x y he.1 he.2.1 he.2.2 with h | ⟨i,hi,rfl,rfl⟩
        · exact (hn (by simp [side,vertexBlock,h])).elim
        · obtain rfl := hIndex i hi hn
          exact Or.inl ⟨rfl,rfl⟩
    | inr x =>
      cases y with
      | inl y =>
        rcases edge_same_block_or_separator F y x he.1 he.2.2 he.2.1 with h | ⟨i,hi,rfl,rfl⟩
        · exact (hn (by simp [side,vertexBlock,h])).elim
        · obtain rfl := hIndex i hi hn.symm
          exact Or.inr ⟨rfl,rfl⟩
      | inr y => exact he.1.elim
  obtain ⟨k,hk,hRest⟩ := series_bridge_order P' side left right
    (fun j => by simp [side,hOwnerL]) (fun j => by simp [side,hOwnerR])
    (fun j => by simp [P',hStart,side,vertexBlock,separator,coreOwner])
    (fun j => by
      rw [show P'.at n = .inl (separator ⟨0,h⟩) from hEnd]
      simp [side,vertexBlock,separator,leftOwner,coreOwner,j.isLt])
    hBridge (fun i j hij => by simp [side,hOwnerR,hOwnerL,show i.val+1≤j.val from hij])
  exact ⟨k,hk,fun j => ⟨(hRest j).1,(hRest j).2.1,(hRest j).2.2.1⟩⟩

end PmrLogGap.Affine.Core
