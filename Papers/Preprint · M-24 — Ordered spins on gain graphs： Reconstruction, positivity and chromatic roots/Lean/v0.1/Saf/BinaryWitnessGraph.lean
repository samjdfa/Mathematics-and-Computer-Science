import Saf.BinaryTreeSample

open scoped BigOperators

namespace Saf.OrderedWitness

def BinaryVertex : ℕ → Type
  | 0 => Unit
  | h+1 => Unit ⊕ (Bool × BinaryVertex h)

def BinaryEdge : ℕ → Type
  | 0 => Empty
  | h+1 => Bool × (Unit ⊕ BinaryEdge h)

instance instBinaryVertexFintype : (h : ℕ) → Fintype (BinaryVertex h)
  | 0 => inferInstanceAs (Fintype Unit)
  | h+1 => letI := instBinaryVertexFintype h
           inferInstanceAs (Fintype (Unit ⊕ (Bool × BinaryVertex h)))

instance instBinaryVertexDecidableEq : (h : ℕ) → DecidableEq (BinaryVertex h)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | h+1 => letI := instBinaryVertexDecidableEq h
           inferInstanceAs (DecidableEq (Unit ⊕ (Bool × BinaryVertex h)))

instance instBinaryEdgeFintype : (h : ℕ) → Fintype (BinaryEdge h)
  | 0 => inferInstanceAs (Fintype Empty)
  | h+1 => letI := instBinaryEdgeFintype h
           inferInstanceAs (Fintype (Bool × (Unit ⊕ BinaryEdge h)))

instance instBinaryEdgeDecidableEq : (h : ℕ) → DecidableEq (BinaryEdge h)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | h+1 => letI := instBinaryEdgeDecidableEq h
           inferInstanceAs (DecidableEq (Bool × (Unit ⊕ BinaryEdge h)))

def binaryRoot : (h : ℕ) → BinaryVertex h
  | 0 => ()
  | _+1 => .inl ()

instance (h : ℕ) : Nonempty (BinaryVertex h) := ⟨binaryRoot h⟩

def binaryLower : (h : ℕ) → BinaryEdge h → BinaryVertex h
  | 0,e => e.elim
  | h+1,(b,.inl _) => .inr (b,binaryRoot h)
  | h+1,(b,.inr e) => .inr (b,binaryLower h e)

def binaryUpper : (h : ℕ) → BinaryEdge h → BinaryVertex h
  | 0,e => e.elim
  | _+1,(_,.inl _) => .inl ()
  | h+1,(b,.inr e) => .inr (b,binaryUpper h e)

def binaryDepth : (h : ℕ) → BinaryVertex h → ℕ
  | 0,_ => 0
  | _+1,.inl _ => 0
  | h+1,.inr (_,v) => binaryDepth h v+1

theorem binaryVertex_count (h : ℕ) : Fintype.card (BinaryVertex h)+1=2^(h+1) := by
  induction h with
  | zero => decide
  | succ h ih =>
    change Fintype.card (Unit ⊕ (Bool × BinaryVertex h))+1=2^(h+1+1)
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_bool,pow_succ]
    omega

theorem binaryEdge_count (h : ℕ) : Fintype.card (BinaryEdge h)+1=Fintype.card (BinaryVertex h) := by
  induction h with
  | zero => decide
  | succ h ih =>
    change Fintype.card (Bool × (Unit ⊕ BinaryEdge h))+1=Fintype.card (Unit ⊕ (Bool × BinaryVertex h))
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_bool]
    omega

theorem binary_root_depth (h : ℕ) : binaryDepth h (binaryRoot h)=0 := by cases h <;> rfl

theorem binary_adjacent_depth (h : ℕ) (e : BinaryEdge h) :
    binaryDepth h (binaryLower h e)=binaryDepth h (binaryUpper h e)+1 := by
  induction h with
  | zero => exact e.elim
  | succ h ih =>
    rcases e with ⟨b,(_|e)⟩
    · simp [binaryLower,binaryUpper,binaryDepth,binary_root_depth]
    · simp [binaryLower,binaryUpper,binaryDepth,ih e]

theorem binary_lower_not_root (h : ℕ) (e : BinaryEdge h) : binaryLower h e≠binaryRoot h := by
  intro hEq
  have hD := binary_adjacent_depth h e
  rw [hEq,binary_root_depth] at hD
  omega

theorem binary_lower_injective (h : ℕ) : Function.Injective (binaryLower h) := by
  induction h with
  | zero => intro e _ _; exact e.elim
  | succ h ih =>
    rintro ⟨b,(_|e)⟩ ⟨c,(_|f)⟩ he
    · obtain rfl : b=c := congrArg Prod.fst (Sum.inr.inj he)
      rfl
    · exact (binary_lower_not_root h f (congrArg Prod.snd (Sum.inr.inj he)).symm).elim
    · exact (binary_lower_not_root h e (congrArg Prod.snd (Sum.inr.inj he))).elim
    · have hh := Sum.inr.inj he
      obtain rfl : b=c := congrArg Prod.fst hh
      have hf : e=f := ih (congrArg Prod.snd hh)
      subst f
      rfl

def binaryGraph (G : Type*) [Group G] (h : ℕ) (inward : Bool) :
    GainDigraph (BinaryVertex h) (BinaryEdge h) G where
  tail e := if inward then binaryLower h e else binaryUpper h e
  head e := if inward then binaryUpper h e else binaryLower h e
  gain _ := 1

def binaryCut : (h : ℕ) → BinaryEdge h → Set (BinaryVertex h)
  | 0,e => e.elim
  | _+1,(b,.inl _) => fun x => match x with
    | .inl _ => False
    | .inr (c,_) => b=c
  | h+1,(b,.inr e) => fun x => match x with
    | .inl _ => False
    | .inr (c,v) => b=c ∧ v∈binaryCut h e

theorem binaryCut_root (h : ℕ) (e : BinaryEdge h) :
    binaryRoot h∉binaryCut h e := by
  cases h with
  | zero => exact e.elim
  | succ h => rcases e with ⟨b,(_|_)⟩ <;> exact id

theorem binaryCut_bounds (h : ℕ) (e : BinaryEdge h) :
    binaryLower h e∈binaryCut h e ∧ binaryUpper h e∉binaryCut h e := by
  induction h with
  | zero => exact e.elim
  | succ h ih =>
    rcases e with ⟨b,(_|e)⟩
    · exact ⟨rfl,id⟩
    · exact ⟨⟨rfl,(ih e).1⟩,fun h => (ih e).2 h.2⟩

theorem binaryCut_other (h : ℕ) (e f : BinaryEdge h) (hf : f≠e) :
    binaryLower h f∈binaryCut h e ↔ binaryUpper h f∈binaryCut h e := by
  induction h with
  | zero => exact e.elim
  | succ h ih =>
    rcases e with ⟨b,(⟨⟩|e)⟩ <;> rcases f with ⟨c,(⟨⟩|f)⟩
    · have h : b≠c := fun he => hf (by rw [he])
      simp [binaryLower,binaryUpper,binaryCut,h]
    · rfl
    · have h := binaryCut_root h e
      change (b=c ∧ binaryRoot h∈binaryCut h e) ↔ False
      simp [h]
    · change (b=c ∧ binaryLower h f∈binaryCut h e) ↔
        (b=c ∧ binaryUpper h f∈binaryCut h e)
      apply and_congr_right
      intro he
      subst c
      exact ih e f (fun h => hf (by subst f; rfl))

theorem binaryGraph_forest (G : Type*) [Group G] (h : ℕ) (inward : Bool)
    [LinearOrder (BinaryEdge h)] (S : Finset (BinaryEdge h)) :
    SpanningForest (binaryGraph G h inward) S := by
  classical
  let D := binaryGraph G h inward
  intro e he hp
  have hSame {x y : BinaryVertex h} (h : (componentSetoid D (↑(S.erase e))).r x y) :
      x∈binaryCut _ e ↔ y∈binaryCut _ e := by
    change Relation.EqvGen (selectedEdge D (↑(S.erase e))) x y at h
    induction h with
    | rel _ _ h =>
      obtain ⟨a,ha,rfl,rfl⟩ := h
      have he := binaryCut_other _ e a (Finset.mem_erase.mp ha).1
      cases inward <;> simpa [D,binaryGraph] using (by first | exact he | exact he.symm)
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hh := hSame hp
  have hs := binaryCut_bounds h e
  cases inward
  · exact hs.2 (hh.mpr hs.1)
  · exact hs.2 (hh.mp hs.1)

theorem binaryGraph_connected (G : Type*) [Group G] (h : ℕ) (inward : Bool) :
    Connected (binaryGraph G h inward) := by
  induction h with
  | zero =>
    rintro ⟨⟩ ⟨⟩
    exact Relation.EqvGen.refl _
  | succ h ih =>
    let D := binaryGraph G (h+1) inward
    let S := componentSetoid D Set.univ
    have hLift (b : Bool) {x y : BinaryVertex h}
        (p : (componentSetoid (binaryGraph G h inward) Set.univ).r x y) :
        S.r (.inr (b,x)) (.inr (b,y)) := by
      change Relation.EqvGen (selectedEdge (binaryGraph G h inward) Set.univ) x y at p
      induction p with
      | rel x y he =>
        obtain ⟨e,_,rfl,rfl⟩ := he
        apply Relation.EqvGen.rel
        exact ⟨(b,.inr e),trivial,by cases inward <;> rfl,by cases inward <;> rfl⟩
      | refl => exact S.iseqv.refl _
      | symm _ _ _ ih => exact S.iseqv.symm ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact S.iseqv.trans ih₁ ih₂
    have hRoot (b : Bool) : S.r (.inl ()) (.inr (b,binaryRoot h)) := by
      have hStep : S.r (D.tail (b,.inl ())) (D.head (b,.inl ())) :=
        Relation.EqvGen.rel _ _ ⟨_,trivial,rfl,rfl⟩
      cases inward
      · exact hStep
      · exact S.iseqv.symm hStep
    have h (v : BinaryVertex (h+1)) : S.r (.inl ()) v := by
      rcases v with (⟨⟩|⟨b,v⟩)
      · exact S.iseqv.refl _
      · exact S.iseqv.trans (hRoot b) (hLift b (ih (binaryRoot h) v))
    intro a b
    exact S.iseqv.trans (S.iseqv.symm (h a)) (h b)

abbrev JoinedBinaryVertex (h : ℕ) := Bool × BinaryVertex h
abbrev JoinedBinaryEdge (h : ℕ) := Unit ⊕ (Bool × BinaryEdge h)

def joinedBinary (G : Type*) [Group G] (h : ℕ) :
    GainDigraph (JoinedBinaryVertex h) (JoinedBinaryEdge h) G where
  tail
    | .inl _ => (false,binaryRoot h)
    | .inr (b,e) => (b,(binaryGraph G h (!b)).tail e)
  head
    | .inl _ => (true,binaryRoot h)
    | .inr (b,e) => (b,(binaryGraph G h (!b)).head e)
  gain _ := 1

theorem joinedBinary_order (h : ℕ) :
    Fintype.card (JoinedBinaryVertex h)=2*(2^(h+1)-1) ∧
      Fintype.card (JoinedBinaryEdge h)+1=Fintype.card (JoinedBinaryVertex h) := by
  have hv := binaryVertex_count h
  have he := binaryEdge_count h
  simp [JoinedBinaryVertex,JoinedBinaryEdge]
  omega

def joinedBinaryColor (h : ℕ) (v : JoinedBinaryVertex h) : Bool :=
  xor v.1 (decide (binaryDepth h v.2%2=1))

theorem joinedBinary_bipartite (G : Type*) [Group G] (h : ℕ) (e : JoinedBinaryEdge h) :
    joinedBinaryColor h ((joinedBinary G h).tail e)≠joinedBinaryColor h ((joinedBinary G h).head e) := by
  rcases e with (_|⟨b,e⟩)
  · simp [joinedBinary,joinedBinaryColor,binary_root_depth]
  · have hv := binary_adjacent_depth h e
    have h : (binaryDepth h (binaryLower h e)%2=1) ↔ ¬ (binaryDepth h (binaryUpper h e)%2=1) := by omega
    cases b <;> by_cases hu : binaryDepth h (binaryUpper h e)%2=1 <;>
      simp [joinedBinary,joinedBinaryColor,binaryGraph,h,hu]

private def joinedCut (h : ℕ) (e : JoinedBinaryEdge h) : Set (JoinedBinaryVertex h) :=
  match e with
  | .inl _ => {x | x.1=true}
  | .inr (b,e) => {x | x.1=b ∧ x.2∈binaryCut h e}

private theorem joinedCut_own (G : Type*) [Group G] (h : ℕ) (e : JoinedBinaryEdge h) :
    ¬ (((joinedBinary G h).tail e)∈joinedCut h e ↔ ((joinedBinary G h).head e)∈joinedCut h e) := by
  rcases e with (_|⟨b,e⟩)
  · simp [joinedCut,joinedBinary]
  · have hp := binaryCut_bounds h e
    cases b <;> simp [joinedCut,joinedBinary,binaryGraph,hp]

private theorem joinedCut_other (G : Type*) [Group G] (h : ℕ) (e f : JoinedBinaryEdge h) (he : f≠e) :
    ((joinedBinary G h).tail f)∈joinedCut h e ↔ ((joinedBinary G h).head f)∈joinedCut h e := by
  rcases e with (⟨⟩|⟨b,e⟩) <;> rcases f with (⟨⟩|⟨c,f⟩)
  · exact (he rfl).elim
  · rfl
  · simp [joinedCut,joinedBinary,binaryCut_root]
  · by_cases hbc : b=c
    · subst c
      have hfe : f≠e := fun hx => he (by rw [hx])
      have h := binaryCut_other _ e f hfe
      cases b
      · simpa [joinedCut,joinedBinary,binaryGraph] using h
      · simpa [joinedCut,joinedBinary,binaryGraph] using h.symm
    · simp [joinedCut,joinedBinary,hbc.symm]

theorem joinedBinary_forest (G : Type*) [Group G] (h : ℕ)
    [LinearOrder (JoinedBinaryEdge h)] (S : Finset (JoinedBinaryEdge h)) :
    SpanningForest (joinedBinary G h) S := by
  let D := joinedBinary G h
  intro e _ hPath
  have hLift {x y : JoinedBinaryVertex h} (h : (componentSetoid D (↑(S.erase e))).r x y) :
      x∈joinedCut _ e ↔ y∈joinedCut _ e := by
    change Relation.EqvGen (selectedEdge D (↑(S.erase e))) x y at h
    induction h with
    | rel x y he =>
      obtain ⟨f,hf,rfl,rfl⟩ := he
      exact joinedCut_other G _ e f (Finset.mem_erase.mp hf).1
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact joinedCut_own G h e (hLift hPath)

theorem joinedBinary_connected (G : Type*) [Group G] (h : ℕ) : Connected (joinedBinary G h) := by
  let D := joinedBinary G h
  let T := componentSetoid D Set.univ
  have hLift (b : Bool) {x y : BinaryVertex h}
      (h : (componentSetoid (binaryGraph G _ (!b)) Set.univ).r x y) :
      T.r (b,x) (b,y) := by
    change Relation.EqvGen (selectedEdge (binaryGraph G _ (!b)) Set.univ) x y at h
    induction h with
    | rel x y he =>
      obtain ⟨f,_,rfl,rfl⟩ := he
      exact Relation.EqvGen.rel _ _ ⟨.inr (b,f),trivial,rfl,rfl⟩
    | refl => exact T.iseqv.refl _
    | symm _ _ _ ih => exact T.iseqv.symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact T.iseqv.trans ih₁ ih₂
  have hm : T.r (false,binaryRoot h) (true,binaryRoot h) :=
    Relation.EqvGen.rel _ _ ⟨.inl (),trivial,rfl,rfl⟩
  have hRoot (v : JoinedBinaryVertex h) : T.r (false,binaryRoot h) v := by
    obtain ⟨b,x⟩ := v
    have hx := hLift b (binaryGraph_connected G h (!b) (binaryRoot h) x)
    cases b
    · exact hx
    · exact T.iseqv.trans hm hx
  intro x y
  exact T.iseqv.trans (T.iseqv.symm (hRoot x)) (hRoot y)

def binaryChildChoice : (h : ℕ) → BinaryEdge h → Bool
  | 0,e => e.elim
  | _+1,(b,.inl _) => b
  | h+1,(_,.inr e) => binaryChildChoice h e

theorem binary_child_choice_injective (h : ℕ) {a b : BinaryEdge h}
    (hP : binaryUpper h a=binaryUpper h b)
    (hB : binaryChildChoice h a=binaryChildChoice h b) : a=b := by
  induction h with
  | zero => exact a.elim
  | succ h ih =>
    rcases a with ⟨a,(⟨⟩|x)⟩ <;> rcases b with ⟨b,(⟨⟩|y)⟩
    · exact congrArg (fun a => (a,Sum.inl ())) hB
    · exact Sum.noConfusion hP
    · exact Sum.noConfusion hP
    · have h := Sum.inr.inj hP
      obtain rfl : a=b := congrArg Prod.fst h
      have he : x=y := ih (congrArg Prod.snd h) hB
      subst y
      rfl

theorem binary_children_bound (h : ℕ) (x : BinaryVertex h) :
    (Finset.univ.filter (fun e => binaryUpper h e=x)).card≤2 := by
  classical
  let F := Finset.univ.filter (fun e => binaryUpper h e=x)
  have hc : (F.image (binaryChildChoice h)).card=F.card :=
    Finset.card_image_of_injOn (fun a ha b hb he => binary_child_choice_injective h
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) he)
  rw [← hc]
  exact (Finset.card_le_univ _).trans_eq (by decide)

theorem binary_parent_bound (h : ℕ) (x : BinaryVertex h) :
    (Finset.univ.filter (fun e => binaryLower h e=x)).card≤1 := by
  classical
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact binary_lower_injective h ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

theorem joinedBinary_degree_three (G : Type*) [Group G] (h : ℕ) (v : JoinedBinaryVertex h) :
    (Finset.univ.filter (fun e =>
      (joinedBinary G h).tail e=v ∨ (joinedBinary G h).head e=v)).card≤3 := by
  classical
  obtain ⟨b,x⟩ := v
  let L := Finset.univ.filter (fun e => binaryLower h e=x)
  let U := Finset.univ.filter (fun e => binaryUpper h e=x)
  let embed : BinaryEdge h ↪ JoinedBinaryEdge h :=
    ⟨fun e => .inr (b,e),fun _ _ he => congrArg Prod.snd (Sum.inr.inj he)⟩
  let middle : Finset (JoinedBinaryEdge h) := if x=binaryRoot h then {.inl ()} else ∅
  have hEq : Finset.univ.filter (fun e => (joinedBinary G h).tail e=(b,x) ∨
      (joinedBinary G h).head e=(b,x))=middle∪(L∪U).map embed := by
    ext e
    cases e with
    | inl a =>
      cases a
      cases b <;> by_cases hx : x=binaryRoot h <;>
        simp [joinedBinary,middle,hx,Finset.mem_map,embed,eq_comm]
    | inr p =>
      obtain ⟨c,e⟩ := p
      have hMid : Sum.inr (c,e)∉middle := by by_cases hx : x=binaryRoot h <;> simp [middle,hx]
      rw [Finset.mem_union,or_iff_right hMid]
      by_cases he : c=b
      · subst c
        cases b <;> simp [joinedBinary,binaryGraph,L,U,Finset.mem_map,embed,or_comm]
      · cases c <;> cases b <;> simp_all [joinedBinary,binaryGraph,L,U,Finset.mem_map,embed]
  rw [hEq]
  have h₁ := Finset.card_union_le middle ((L∪U).map embed)
  rw [Finset.card_map] at h₁
  have h₂ := Finset.card_union_le L U
  have hl : L.card≤1 := binary_parent_bound h x
  have hu : U.card≤2 := binary_children_bound h x
  by_cases hx : x=binaryRoot h
  · have hL : L=∅ := by
      subst x
      exact Finset.eq_empty_iff_forall_notMem.mpr (fun e he => binary_lower_not_root h e (Finset.mem_filter.mp he).2)
    simp [hL,middle,hx] at h₁ h₂
    omega
  · simp [middle,hx] at h₁
    omega

theorem joinedBinary_no_alternate (G : Type*) [Group G] (h : ℕ)
    (e : JoinedBinaryEdge h) :
    ¬ Relation.ReflTransGen (selectedEdge (joinedBinary G h) {a | a≠e})
      ((joinedBinary G h).tail e) ((joinedBinary G h).head e) := by
  let D := joinedBinary G h
  intro p
  have hEq (a b : JoinedBinaryVertex h) (hp : Relation.ReflTransGen (selectedEdge D {a | a≠e}) a b) :
      a∈joinedCut h e ↔ b∈joinedCut h e := by
    induction hp with
    | refl => exact Iff.rfl
    | tail _ h ih =>
      obtain ⟨a,ha,rfl,rfl⟩ := h
      exact ih.trans (joinedCut_other G _ e a ha)
  exact joinedCut_own G h e (hEq _ _ p)

end Saf.OrderedWitness
