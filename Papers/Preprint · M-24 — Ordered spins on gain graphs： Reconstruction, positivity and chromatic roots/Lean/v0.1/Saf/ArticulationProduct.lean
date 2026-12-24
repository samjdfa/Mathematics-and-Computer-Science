import Saf.Articulation

open scoped BigOperators

namespace Saf.Articulation

variable {X Y E F G Q : Type*}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [LinearOrder E] [Fintype F] [LinearOrder F] [LinearOrder (E ⊕ F)]
  [Group G] [Fintype Q] [Nonempty Q] [PartialOrder Q]

def joinEdges (J : Finset E) (K : Finset F) : Finset (E ⊕ F) :=
  J.map ⟨Sum.inl,Sum.inl_injective⟩ ∪ K.map ⟨Sum.inr,Sum.inr_injective⟩

@[simp] theorem mem_join_left (J : Finset E) (K : Finset F) (e : E) :
    Sum.inl e∈joinEdges J K ↔ e∈J := by simp [joinEdges]

@[simp] theorem mem_join_right (J : Finset E) (K : Finset F) (e : F) :
    Sum.inr e∈joinEdges J K ↔ e∈K := by simp [joinEdges]

theorem joinEdges_card (J : Finset E) (K : Finset F) :
    (joinEdges J K).card=J.card+K.card := by
  unfold joinEdges
  rw [Finset.card_union_of_disjoint,Finset.card_map,Finset.card_map]
  apply Finset.disjoint_left.mpr
  rintro u hu hv
  obtain ⟨e,_,rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨f,_,he⟩ := Finset.mem_map.mp hv
  exact Sum.noConfusion he

theorem joinEdges_components (x : X) (y : Y) (D : GainDigraph X E G) (H : GainDigraph Y F G)
    (J : Finset E) (K : Finset F) :
    componentsCard (glue x y D H) (joinEdges J K)-1 =
      (componentsCard D J-1)+(componentsCard H K-1) := by
  apply components_glue_add x y D H (joinEdges J K) J K
  · ext e
    exact mem_join_left J K e
  · ext e
    exact mem_join_right J K e

theorem joinEdges_dijoin (x : X) (y : Y) (D : GainDigraph X E G) (H : GainDigraph Y F G)
    (J : Finset E) (K : Finset F) :
    Dijoin (glue x y D H) (↑(joinEdges J K)) ↔ Dijoin D (↑J) ∧ Dijoin H (↑K) := by
  rw [dijoin_glue_iff]
  congr 2 <;> ext e
  · exact mem_join_left J K e
  · exact mem_join_right J K e

theorem mem_conditional {V L : Type*} [Fintype V] [Fintype L] [LinearOrder L]
    (A : RightAction G Q) (D : GainDigraph V L G) (J : Finset L) (r : V) (s : Q) (a : V → Q) :
    a∈conditionalSuccessful A D J r s ↔
      (∀ e∈J, A.act (a (D.tail e)) (D.gain e)≤a (D.head e)) ∧ a r=s := by
  classical
  simp only [conditionalSuccessful,successfulSubsets,Finset.mem_filter,Finset.mem_univ,
    true_and,Finset.subset_iff]
  simp [successOn]

/-- The shared prescribed spin is the only compatibility
condition on the two successful assignments. -/
noncomputable def conditionalJoinEquiv (A : RightAction G Q) (x : X) (y : Y)
    (D : GainDigraph X E G) (H : GainDigraph Y F G) (J : Finset E) (K : Finset F) (s : Q) :
    (conditionalSuccessful A (glue x y D H) (joinEdges J K) (.inl x) s : Type _) ≃
      (conditionalSuccessful A D J x s : Type _) × (conditionalSuccessful A H K y s : Type _) := by
  let left (a : Join X Y y → Q) := a ∘ Sum.inl
  let right (a : Join X Y y → Q) := a ∘ rightIn x y
  let L := conditionalSuccessful A D J x s
  let R := conditionalSuccessful A H K y s
  let T := conditionalSuccessful A (glue x y D H) (joinEdges J K) (.inl x) s
  have hTest (a : Join X Y y → Q) : a∈T ↔ left a∈L ∧ right a∈R := by
    simp only [T,L,R,mem_conditional]
    constructor
    · rintro ⟨hE,hs⟩
      refine ⟨⟨fun e he => hE (.inl e) ((mem_join_left J K e).mpr he),hs⟩,
        ⟨fun e he => hE (.inr e) ((mem_join_right J K e).mpr he),?_⟩⟩
      simpa [right,rightIn_root] using hs
    · rintro ⟨⟨hl,hs⟩,hr,_⟩
      refine ⟨?_,hs⟩
      rintro (e|e) he
      · exact hl e ((mem_join_left J K e).mp he)
      · exact hr e ((mem_join_right J K e).mp he)
  let combine (u : L) (v : R) := joinFunction (y := y) u.val v.val
  have hRight (u : L) (v : R) : right (combine u v)=v.val := by
    have hEq : u.val x=v.val y :=
      (((mem_conditional A D J x s _).mp u.property).2).trans
        (((mem_conditional A H K y s _).mp v.property).2).symm
    exact funext (joinFunction_right u.val v.val hEq)
  refine ⟨fun a => (⟨left a.val,((hTest _).mp a.property).1⟩,
      ⟨right a.val,((hTest _).mp a.property).2⟩),
    fun p => ⟨combine p.1 p.2,(hTest _).mpr ⟨p.1.property,
      (hRight p.1 p.2).symm ▸ p.2.property⟩⟩,?_,?_⟩
  · intro a
    apply Subtype.ext
    apply joinFunction_ext (x := x)
    · intro v; rfl
    · exact congrFun (hRight _ _)
  · rintro ⟨u,v⟩
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext (hRight u v))

theorem conditional_count_glue (A : RightAction G Q) (x : X) (y : Y)
    (D : GainDigraph X E G) (H : GainDigraph Y F G) (J : Finset E) (K : Finset F) (s : Q) :
    (conditionalSuccessful A (glue x y D H) (joinEdges J K) (.inl x) s).card=
      (conditionalSuccessful A D J x s).card*(conditionalSuccessful A H K y s).card := by
  classical
  simpa only [Fintype.card_prod,Fintype.card_coe] using
    Fintype.card_congr (conditionalJoinEquiv A x y D H J K s)

noncomputable def conditionalTerm {V L : Type*} [Fintype V] [Fintype L] [LinearOrder L]
    (A : RightAction G Q) (D : GainDigraph V L G) (r : V) (s : Q) (z : ℝ) (J : Finset L) : ℝ :=
  let c := componentsCard D J-1
  (-1:ℝ)^(Fintype.card V-1+J.card) * z^c *
    ((conditionalSuccessful A D J r s).card:ℝ)/(Fintype.card Q:ℝ)^c

theorem conditionalTerm_glue (A : RightAction G Q) (x : X) (y : Y)
    (D : GainDigraph X E G) (H : GainDigraph Y F G) (J : Finset E) (K : Finset F) (s : Q) (z : ℝ) :
    conditionalTerm A (glue x y D H) (.inl x) s z (joinEdges J K)=
      conditionalTerm A D x s z J*conditionalTerm A H y s z K := by
  have hDim : Fintype.card (Join X Y y)-1= (Fintype.card X-1)+(Fintype.card Y-1) := by
    simp only [Fintype.card_sum,card_erase_point]
    have hX : 0<Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
    omega
  unfold conditionalTerm
  dsimp only
  rw [hDim,joinEdges_card,joinEdges_components,conditional_count_glue,
    show (Fintype.card X-1+(Fintype.card Y-1))+(J.card+K.card)=
      (Fintype.card X-1+J.card)+(Fintype.card Y-1+K.card) by omega]
  push_cast
  simp only [pow_add]
  ring

noncomputable def selections {V L : Type*} [Fintype L] [DecidableEq L] (useDijoins : Bool)
    (D : GainDigraph V L G) : Finset (Finset L) := by
  classical
  exact (Finset.univ : Finset L).powerset.filter (fun J => useDijoins=true → Dijoin D (↑J))

noncomputable def conditionalValue {V L : Type*} [Fintype V] [Fintype L] [LinearOrder L]
    (useDijoins : Bool) (A : RightAction G Q) (D : GainDigraph V L G) (r : V) (s : Q) (z : ℝ) : ℝ :=
  ∑ J∈selections useDijoins D, conditionalTerm A D r s z J

noncomputable def selectionJoinEquiv (useDijoins : Bool) (x : X) (y : Y)
    (D : GainDigraph X E G) (H : GainDigraph Y F G) :
    (selections useDijoins D : Type _) × (selections useDijoins H : Type _) ≃
      (selections useDijoins (glue x y D H) : Type _) := by
  classical
  have hSel {V L : Type*} [Fintype L] [DecidableEq L] (D : GainDigraph V L G) (J : Finset L) :
      J∈selections useDijoins D ↔ (useDijoins=true → Dijoin D (↑J)) := by simp [selections]
  have hJoin (J : Finset E) (K : Finset F) :
      joinEdges J K∈selections useDijoins (glue x y D H) ↔
        J∈selections useDijoins D ∧ K∈selections useDijoins H := by
    rw [hSel,hSel,hSel,joinEdges_dijoin]
    exact ⟨fun h => ⟨fun hz => (h hz).1,fun hz => (h hz).2⟩,
      fun h hz => ⟨h.1 hz,h.2 hz⟩⟩
  let f (P : (selections useDijoins D : Type _) × (selections useDijoins H : Type _)) :
      (selections useDijoins (glue x y D H) : Type _) :=
    ⟨joinEdges P.1.val P.2.val,(hJoin _ _).mpr ⟨P.1.property,P.2.property⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro P Q he
    have h := congrArg Subtype.val he
    change joinEdges P.1.val P.2.val=joinEdges Q.1.val Q.2.val at h
    apply Prod.ext <;> apply Subtype.ext <;> ext e
    · rw [← mem_join_left P.1.val P.2.val,← mem_join_left Q.1.val Q.2.val,h]
    · rw [← mem_join_right P.1.val P.2.val,← mem_join_right Q.1.val Q.2.val,h]
  · intro P
    let J := Finset.univ.filter (fun e : E => Sum.inl e∈P.val)
    let K := Finset.univ.filter (fun e : F => Sum.inr e∈P.val)
    have h : joinEdges J K=P.val := by
      ext e
      cases e <;> simp [J,K]
    obtain ⟨hJ,hK⟩ := (hJoin J K).mp (h.symm ▸ P.property)
    exact ⟨(⟨J,hJ⟩,⟨K,hK⟩),Subtype.ext h⟩

/-- Exact multiplication of the conditional C and F expressions
under one articulation, at every real argument. -/
theorem conditionalValue_glue (useDijoins : Bool) (A : RightAction G Q) (x : X) (y : Y)
    (D : GainDigraph X E G) (H : GainDigraph Y F G) (s : Q) (z : ℝ) :
    conditionalValue useDijoins A (glue x y D H) (.inl x) s z=
      conditionalValue useDijoins A D x s z*conditionalValue useDijoins A H y s z := by
  classical
  unfold conditionalValue
  simp only [← Finset.sum_attach]
  let e := selectionJoinEquiv useDijoins x y D H
  have he (p : (selections useDijoins D : Type _) × (selections useDijoins H : Type _)) :
      (e p).val=joinEdges p.1.val p.2.val := rfl
  rw [← Fintype.sum_equiv e
    (fun p => conditionalTerm A D x s z p.1.val*conditionalTerm A H y s z p.2.val) _
    (fun p => by rw [he,conditionalTerm_glue]),Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

end Saf.Articulation
