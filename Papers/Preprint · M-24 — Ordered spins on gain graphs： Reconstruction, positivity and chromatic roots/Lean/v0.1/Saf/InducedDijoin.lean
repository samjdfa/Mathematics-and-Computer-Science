import Saf.ForestTransport

namespace Saf

variable {V E G : Type*} [Group G] [LinearOrder E] [DecidableEq V]

/-- A simple undirected path, with its forward and backward arcs
recorded separately. Fresh vertices guarantee fresh arcs. -/
inductive CutPath (D : GainDigraph V E G) (J : Finset E) :
    V → V → Finset V → Finset E → Finset E → Prop
  | nil (x) : CutPath D J x x {x} ∅ ∅
  | forward {x y z S P N e} : CutPath D J x y S P N →
      e ∈ J → D.tail e = y → D.head e = z → z ∉ S →
      CutPath D J x z (insert z S) (insert e P) N
  | backward {x y z S P N e} : CutPath D J x y S P N →
      e ∈ J → D.tail e = z → D.head e = y → z ∉ S →
      CutPath D J x z (insert z S) P (insert e N)

variable {D : GainDigraph V E G} {J : Finset E} {x y : V} {S : Finset V} {P N : Finset E}

theorem CutPath.ends (h : CutPath D J x y S P N) : x ∈ S ∧ y ∈ S := by
  induction h with
  | nil => simp
  | forward _ _ _ _ _ ih => exact ⟨Finset.mem_insert_of_mem ih.1,Finset.mem_insert_self _ _⟩
  | backward _ _ _ _ _ ih => exact ⟨Finset.mem_insert_of_mem ih.1,Finset.mem_insert_self _ _⟩

theorem CutPath.edges (h : CutPath D J x y S P N) :
    P ∪ N ⊆ J ∧ ∀ e ∈ P ∪ N, D.tail e ∈ S ∧ D.head e ∈ S := by
  induction h with
  | nil => simp
  | @forward x y z S P N e hp he ht hh _ ih =>
    have eq : insert e P ∪ N = insert e (P ∪ N) := by ext a; simp [or_assoc]
    rw [eq]
    refine ⟨?_,?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact he
      · exact ih.1 ha
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨ht ▸ Finset.mem_insert_of_mem hp.ends.2,hh ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨Finset.mem_insert_of_mem (ih.2 _ ha).1,Finset.mem_insert_of_mem (ih.2 _ ha).2⟩
  | @backward x y z S P N e hp he ht hh _ ih =>
    have eq : P ∪ insert e N = insert e (P ∪ N) := by ext a; simp; tauto
    rw [eq]
    refine ⟨?_,?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact he
      · exact ih.1 ha
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨ht ▸ Finset.mem_insert_self _ _,hh ▸ Finset.mem_insert_of_mem hp.ends.2⟩
      · exact ⟨Finset.mem_insert_of_mem (ih.2 _ ha).1,Finset.mem_insert_of_mem (ih.2 _ ha).2⟩

theorem CutPath.disjoint (h : CutPath D J x y S P N) : Disjoint P N := by
  induction h with
  | nil => simp
  | @forward x y z S P N e hp _ _ hh hz ih =>
    apply Finset.disjoint_left.mpr
    intro a ha hn
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hz (hh ▸ (hp.edges.2 a (Finset.mem_union_right _ hn)).2)
    · exact Finset.disjoint_left.mp ih ha hn
  | @backward x y z S P N e hp _ ht _ hz ih =>
    apply Finset.disjoint_left.mpr
    intro a ha hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · exact hz (ht ▸ (hp.edges.2 a (Finset.mem_union_left _ ha)).1)
    · exact Finset.disjoint_left.mp ih ha hn

theorem CutPath.prefix (h : CutPath D J x y S P N) (v : V) (hv : v ∈ S) :
    ∃ S' P' N', CutPath D J x v S' P' N' := by
  induction h with
  | nil x =>
    have he : v = x := Finset.mem_singleton.mp hv
    subst v
    exact ⟨_,_,_,.nil x⟩
  | forward hp he ht hh hz ih =>
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ⟨_,_,_,.forward hp he ht hh hz⟩
    · exact ih hv
  | backward hp he ht hh hz ih =>
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ⟨_,_,_,.backward hp he ht hh hz⟩
    · exact ih hv

theorem CutPath.empty_imp (h : CutPath D J x y S P N) (h0 : (P ∪ N).card = 0) : x = y := by
  cases h with
  | nil => rfl
  | forward hp he ht hh hz =>
    have hpos := Finset.card_pos.mpr ⟨_,Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩
    omega
  | backward hp he ht hh hz =>
    have hpos := Finset.card_pos.mpr ⟨_,Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩
    omega

theorem CutPath.one_edge (h : CutPath D J x y S P N) (h1 : (P ∪ N).card = 1) :
    ∃ e ∈ P ∪ N, (D.tail e = x ∧ D.head e = y) ∨ (D.tail e = y ∧ D.head e = x) := by
  cases h with
  | nil => simp at h1
  | @forward x y z S P N e hp _ ht hh hz =>
    have he : e ∉ P ∪ N := fun he => hz (hh ▸ (hp.edges.2 e he).2)
    have h' : insert e P ∪ N = insert e (P ∪ N) := by ext a; simp [or_assoc]
    have hcard := Finset.card_insert_of_notMem he
    rw [← h'] at hcard
    have hxy := hp.empty_imp (by omega)
    exact ⟨e,Finset.mem_union_left _ (Finset.mem_insert_self _ _),Or.inl ⟨ht.trans hxy.symm,hh⟩⟩
  | @backward x y z S P N e hp _ ht hh hz =>
    have he : e ∉ P ∪ N := fun he => hz (ht ▸ (hp.edges.2 e he).1)
    have h' : P ∪ insert e N = insert e (P ∪ N) := by ext a; simp; tauto
    have hcard := Finset.card_insert_of_notMem he
    rw [← h'] at hcard
    have hxy := hp.empty_imp (by omega)
    exact ⟨e,Finset.mem_union_right _ (Finset.mem_insert_self _ _),Or.inr ⟨ht,hh.trans hxy.symm⟩⟩

theorem component_cutPath (h : (componentSetoid D (↑J)).r x y) :
    ∃ S P N, CutPath D J x y S P N := by
  classical
  let step (a b : V) := selectedEdge D (↑J) a b ∨ selectedEdge D (↑J) b a
  have hs {a b : V} (h : Relation.ReflTransGen step a b) :
      Relation.ReflTransGen step b a := by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact (Relation.ReflTransGen.single h.symm).trans ih
  have hWalk : Relation.ReflTransGen step x y := by
    change Relation.EqvGen (selectedEdge D (↑J)) x y at h
    induction h with
    | rel x y h => exact .single (Or.inl h)
    | refl => exact .refl
    | symm _ _ _ ih => exact hs ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  induction hWalk with
  | refl => exact ⟨_,_,_,.nil _⟩
  | @tail y z w _ he ih =>
    obtain ⟨S,P,N,hw⟩ := ih
    by_cases hz : z ∈ S
    · exact hw.prefix z hz
    · rcases he with ⟨e,he,ht,hh⟩ | ⟨e,he,ht,hh⟩
      · exact ⟨_,_,_,.forward hw he ht hh hz⟩
      · exact ⟨_,_,_,.backward hw he ht hh hz⟩

def Crosses (D : GainDigraph V E G) (U : Set V) (e : E) : Prop :=
  D.tail e ∈ U ∧ D.head e ∉ U

private theorem CutPath.forward_shore (h : CutPath D J x y S P N)
    {U : Set V} (hc : DirectedCut D U)
    (hf : ∀ e ∈ P, ¬ Crosses D U e) :
    ∀ v ∈ S, (x ∈ U → v ∈ U) ∧ (v ∈ U → y ∈ U) := by
  induction h with
  | nil x =>
    intro v hv
    rw [Finset.mem_singleton.mp hv]
    exact ⟨id,id⟩
  | @forward x y z S P N e hp _ ht hh _ ih =>
    have h' : ∀ a ∈ P, ¬ Crosses D U a := fun a ha => hf a (Finset.mem_insert_of_mem ha)
    have hstep : y ∈ U → z ∈ U := by
      intro hy
      by_contra hz
      exact hf e (Finset.mem_insert_self _ _) ⟨ht ▸ hy,fun h => hz (hh ▸ h)⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ⟨hstep ∘ (ih h' y hp.ends.2).1,id⟩
    · exact ⟨(ih h' v hv).1,hstep ∘ (ih h' v hv).2⟩
  | @backward x y z S P N e hp _ ht hh _ ih =>
    have hstep : y ∈ U → z ∈ U := fun hy => ht ▸ hc.2 e (hh ▸ hy)
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ⟨hstep ∘ (ih hf y hp.ends.2).1,id⟩
    · exact ⟨(ih hf v hv).1,hstep ∘ (ih hf v hv).2⟩

private theorem CutPath.backward_shore (h : CutPath D J x y S P N)
    {U : Set V} (hc : DirectedCut D U)
    (hf : ∀ e ∈ N, ¬ Crosses D U e) :
    ∀ v ∈ S, (y ∈ U → v ∈ U) ∧ (v ∈ U → x ∈ U) := by
  induction h with
  | nil x =>
    intro v hv
    rw [Finset.mem_singleton.mp hv]
    exact ⟨id,id⟩
  | @forward x y z S P N e hp _ ht hh _ ih =>
    have hstep : z ∈ U → y ∈ U := fun hz => ht ▸ hc.2 e (hh ▸ hz)
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ⟨id,(ih hf y hp.ends.2).2 ∘ hstep⟩
    · exact ⟨(ih hf v hv).1 ∘ hstep,(ih hf v hv).2⟩
  | @backward x y z S P N e hp _ ht hh _ ih =>
    have h' : ∀ a ∈ N, ¬ Crosses D U a := fun a ha => hf a (Finset.mem_insert_of_mem ha)
    have hstep : z ∈ U → y ∈ U := by
      intro hz
      by_contra hy
      exact hf e (Finset.mem_insert_self _ _) ⟨ht ▸ hz,fun h => hy (hh ▸ h)⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ⟨id,(ih h' y hp.ends.2).2 ∘ hstep⟩
    · exact ⟨(ih h' v hv).1 ∘ hstep,(ih h' v hv).2⟩

/-- A chord closes the path. Any directed cut crossing the path
is hit by both orientation classes of the resulting cycle. -/
theorem CutPath.both_cut_classes (h : CutPath D J x y S P N) {e : E}
    (ht : D.tail e = x) (hh : D.head e = y) {U : Set V} (hc : DirectedCut D U)
    (hcross : ∃ a ∈ P ∪ N, Crosses D U a) :
    (∃ a ∈ P, Crosses D U a) ∧ (∃ a ∈ insert e N, Crosses D U a) := by
  obtain ⟨a,ha,htail,hhead⟩ := hcross
  obtain ⟨ha₁,ha₂⟩ := h.edges.2 a ha
  constructor
  · by_contra H
    have hf : ∀ b ∈ P, ¬ Crosses D U b := fun b hb h => H ⟨b,hb,h⟩
    have hm := h.forward_shore hc hf
    have hy : y ∈ U := (hm _ ha₁).2 htail
    have hx : x ∈ U := ht ▸ hc.2 e (hh ▸ hy)
    exact hhead ((hm _ ha₂).1 hx)
  · by_contra H
    have hf : ∀ b ∈ N, ¬ Crosses D U b := fun b hb h => H ⟨b,Finset.mem_insert_of_mem hb,h⟩
    have hm := h.backward_shore hc hf
    have hx : x ∈ U := (hm _ ha₁).2 htail
    have hy : y ∈ U := by
      by_contra h'
      exact H ⟨e,Finset.mem_insert_self _ _,ht ▸ hx,fun he => h' (hh ▸ he)⟩
    exact hhead ((hm _ ha₂).1 hy)

/-- With no loops, no repeated directed arcs, and no opposite arcs,
a minimum dijoin contains every arc induced by one of its components. -/
theorem minimum_dijoin_induced (D : GainDigraph V E G) (J : Finset E) (hJ : Dijoin D (↑J))
    (hmin : ∀ K : Finset E, Dijoin D (↑K) → J.card ≤ K.card)
    (hloop : ∀ e, D.tail e ≠ D.head e)
    (hsimple : ∀ e f, D.tail e = D.tail f → D.head e = D.head f → e = f)
    (hanti : ∀ e f, D.tail e = D.head f → D.head e ≠ D.tail f)
    (e : E) (hc : (componentSetoid D (↑J)).r (D.tail e) (D.head e)) :
    e ∈ J := by
  classical
  by_contra he
  obtain ⟨S,P,N,hp⟩ := component_cutPath hc
  let T := P ∪ N
  have hTJ : T ⊆ J := hp.edges.1
  have htwo : 2 ≤ T.card := by
    by_contra hn
    rcases show T.card = 0 ∨ T.card = 1 by omega with hz | ho
    · exact hloop e (hp.empty_imp hz)
    · obtain ⟨a,ha,⟨ht,hh⟩ | ⟨ht,hh⟩⟩ := hp.one_edge ho
      · exact he (hsimple a e ht hh ▸ hTJ ha)
      · exact hanti a e ht hh
  have hsizes : P.card + (insert e N).card = T.card+1 := by
    rw [Finset.card_insert_of_notMem (fun h => he (hTJ (Finset.mem_union_right _ h))),
      ← Finset.card_union_of_disjoint hp.disjoint]
    rfl
  have hnew (C : Finset E) (hC : C = P ∨ C = insert e N) : Dijoin D (↑((J \ T) ∪ C)) := by
    intro U hu
    obtain ⟨a,ha,ht,hh⟩ := hJ U hu
    by_cases hT : a ∈ T
    · obtain ⟨h₁,h₂⟩ := hp.both_cut_classes rfl rfl hu ⟨a,hT,ht,hh⟩
      have h : ∃ b ∈ C, Crosses D U b := hC.elim (fun h => h ▸ h₁) (fun h => h ▸ h₂)
      obtain ⟨b,hb,hb'⟩ := h
      exact ⟨b,Finset.mem_union_right _ hb,hb'⟩
    · exact ⟨a,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,hT⟩),ht,hh⟩
  have hsmall : P.card < T.card ∨ (insert e N).card < T.card := by omega
  obtain ⟨C,hC,hcard⟩ : ∃ C : Finset E, (C = P ∨ C = insert e N) ∧ C.card < T.card :=
    hsmall.elim (fun h => ⟨P,Or.inl rfl,h⟩) (fun h => ⟨insert e N,Or.inr rfl,h⟩)
  have hb := Finset.card_sdiff_add_card_eq_card hTJ
  have hu := Finset.card_union_le (J \ T) C
  have hm := hmin _ (hnew C hC)
  omega

end Saf
