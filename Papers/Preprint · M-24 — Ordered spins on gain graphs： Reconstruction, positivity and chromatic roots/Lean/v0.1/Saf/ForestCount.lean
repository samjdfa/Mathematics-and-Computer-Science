import Saf.Cancellation

open scoped BigOperators
open Polynomial

namespace Saf

variable {V E G : Type*} [Group G] [LinearOrder E]

theorem component_mono (D : GainDigraph V E G) {A B : Set E} (hAB : A ⊆ B)
    {x y : V} (h : (componentSetoid D A).r x y) : (componentSetoid D B).r x y := by
  change Relation.EqvGen (selectedEdge D A) x y at h
  induction h with
  | rel x y h =>
    obtain ⟨e,he,rfl,rfl⟩ := h
    exact Relation.EqvGen.rel _ _ ⟨e,hAB he,rfl,rfl⟩
  | refl x => exact (componentSetoid D B).iseqv.refl x
  | symm _ _ _ ih => exact (componentSetoid D B).iseqv.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact (componentSetoid D B).iseqv.trans ih₁ ih₂

/-- Inserting an edge between distinct components identifies its endpoint
classes and leaves every other class distinct. -/
noncomputable def mergeComponents (D : GainDigraph V E G) (J : Finset E) (e : E)
    (h : ¬ (componentSetoid D (↑J)).r (D.tail e) (D.head e)) :
    Components D (↑(insert e J)) ≃
      {c : Components D (↑J) // c ≠ Quotient.mk _ (D.head e)} := by
  classical
  let κ : V → Components D (↑J) := Quotient.mk _
  let κ' : V → Components D (↑(insert e J)) := Quotient.mk _
  let a := κ (D.tail e)
  let b := κ (D.head e)
  have hab : a ≠ b := fun he => h (Quotient.exact he)
  let fold (c : Components D (↑J)) :
      {d : Components D (↑J) // d ≠ b} :=
    if hc : c = b then ⟨a,hab⟩ else ⟨c,hc⟩
  let into : Components D (↑J) → Components D (↑(insert e J)) :=
    Quotient.lift κ' (fun _ _ hxy =>
      Quotient.sound (component_mono D (fun _ he => Finset.mem_insert_of_mem he) hxy))
  have heb : into a = into b :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨e,Finset.mem_insert_self _ _,rfl,rfl⟩)
  have ht : Ties D (↑(insert e J)) (fold ∘ κ) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · change fold a = fold b
      simp [fold,hab]
    · apply congrArg fold
      exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨z,hz,rfl,rfl⟩)
  refine
    { toFun := Quotient.lift (fold ∘ κ) (fun _ _ hxy => ht.component_constant hxy)
      invFun := fun c => into c.1
      left_inv := ?_
      right_inv := ?_ }
  · intro c
    refine Quotient.inductionOn c (fun x => ?_)
    change into (fold (κ x)).1 = κ' x
    by_cases hx : κ x = b
    · rw [show (fold (κ x)).1 = a by simp [fold,hx]]
      exact heb.trans (congrArg into hx.symm)
    · simp [fold,hx,into,κ,κ']
  · rintro ⟨c,hc⟩
    revert hc
    refine Quotient.inductionOn c (fun x hx => ?_)
    change fold (κ x) = ⟨κ x,hx⟩
    simp [fold,hx]

noncomputable def componentsCard [Finite V] (D : GainDigraph V E G) (J : Finset E) :=
  Fintype.card (Components D (↑J))

theorem card_insert_component [Finite V] (D : GainDigraph V E G)
    (J : Finset E) (e : E)
    (h : ¬ (componentSetoid D (↑J)).r (D.tail e) (D.head e)) :
    componentsCard D (insert e J) + 1 = componentsCard D J := by
  classical
  let b : Components D (↑J) := Quotient.mk _ (D.head e)
  have he := Fintype.card_congr (mergeComponents D J e h)
  have hsub : Fintype.card {c : Components D (↑J) // c ≠ b} =
      ((Finset.univ : Finset (Components D (↑J))).erase b).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext c
    simp
  rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ] at he
  have hp : 0 < Fintype.card (Components D (↑J)) :=
    Fintype.card_pos_iff.mpr ⟨b⟩
  unfold componentsCard
  omega

theorem redundant_insert_components (D : GainDigraph V E G) (J : Finset E) (e : E)
    (he : (componentSetoid D (↑J)).r (D.tail e) (D.head e)) :
    componentSetoid D (↑(insert e J)) = componentSetoid D (↑J) := by
  apply Setoid.ext
  intro x y
  constructor
  · intro h
    change Relation.EqvGen (selectedEdge D (↑(insert e J))) x y at h
    induction h with
    | rel x y hxy =>
      obtain ⟨z,hz,rfl,rfl⟩ := hxy
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact he
      · exact Relation.EqvGen.rel _ _ ⟨z,hz,rfl,rfl⟩
    | refl x => exact (componentSetoid D (↑J)).iseqv.refl x
    | symm _ _ _ ih => exact (componentSetoid D (↑J)).iseqv.symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact (componentSetoid D (↑J)).iseqv.trans ih₁ ih₂
  · exact component_mono D (fun _ hz => Finset.mem_insert_of_mem hz)

theorem componentsCard_congr [Finite V] (D : GainDigraph V E G) {J K : Finset E}
    (h : componentSetoid D (↑J) = componentSetoid D (↑K)) :
    componentsCard D J = componentsCard D K := by
  have ht : Components D (↑J) = Components D (↑K) := congrArg Quotient h
  exact Fintype.card_congr (Equiv.cast ht)

theorem componentsCard_empty [Fintype V] (D : GainDigraph V E G) :
    componentsCard D ∅ = Fintype.card V := by
  have h {x y : V} (hxy : (componentSetoid D (↑(∅ : Finset E))).r x y) : x = y := by
    change Relation.EqvGen (selectedEdge D (↑(∅ : Finset E))) x y at hxy
    induction hxy with
    | rel x y h =>
      obtain ⟨e,he,_,_⟩ := h
      exact False.elim (Finset.notMem_empty e he)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact Fintype.card_congr
    { toFun := Quotient.lift id (fun _ _ hxy => h hxy)
      invFun := Quotient.mk _
      left_inv := fun c => Quotient.inductionOn c (fun _ => rfl)
      right_inv := fun _ => rfl }

theorem component_rank_bound [Fintype V] (D : GainDigraph V E G) (J : Finset E) :
    Fintype.card V ≤ J.card + componentsCard D J := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [componentsCard_empty D]
  | @insert e J he ih =>
    rw [Finset.card_insert_of_notMem he]
    by_cases h : (componentSetoid D (↑J)).r (D.tail e) (D.head e)
    · rw [componentsCard_congr D (redundant_insert_components D J e h)]
      omega
    · have := card_insert_component D J e h
      omega

theorem active_free_card [Fintype V] (D : GainDigraph V E G)
    (success J : Finset E) (hJ : J ⊆ success)
    (ha : ¬ (activeEdges D success J).Nonempty) :
    J.card + componentsCard D J = Fintype.card V := by
  classical
  induction hsize : J.card using Nat.strong_induction_on generalizing J with
  | h n ih =>
    by_cases hn : J.Nonempty
    · let e := J.min' hn
      have he : e ∈ J := Finset.min'_mem _ _
      let K := J.erase e
      have hK : K ⊆ J := Finset.erase_subset _ _
      have hCard : K.card < n := by
        rw [← hsize]
        exact Finset.card_erase_lt_of_mem he
      have hInactive : ¬ (activeEdges D success K).Nonempty := by
        rintro ⟨z,hz⟩
        have hz' : z ∈ success ∧ activeEdge D K z := Finset.mem_filter.mp hz
        have hG : (↑(Greater K z) : Set E) ⊆ ↑(Greater J z) := by
          intro a ha
          obtain ⟨hka,hza⟩ := Finset.mem_filter.mp ha
          exact Finset.mem_filter.mpr ⟨hK hka,hza⟩
        exact ha ⟨z,Finset.mem_filter.mpr ⟨hz'.1, component_mono D hG hz'.2⟩⟩
      have hrec := ih K.card hCard K (fun z hz => hJ (hK hz)) hInactive rfl
      have hGreat : Greater J e = K := by
        ext z
        simp only [Greater,K,Finset.mem_filter,Finset.mem_erase]
        exact ⟨fun ⟨hz,hl⟩ => ⟨ne_of_gt hl,hz⟩,
          fun ⟨hne,hz⟩ => ⟨hz,lt_of_le_of_ne (Finset.min'_le _ _ hz) hne.symm⟩⟩
      have hMerge : ¬ (componentSetoid D (↑K)).r (D.tail e) (D.head e) := by
        intro h
        have ha' : activeEdge D J e := by simpa [activeEdge,hGreat] using h
        exact ha ⟨e,Finset.mem_filter.mpr ⟨hJ he,ha'⟩⟩
      have hIns : insert e K = J := Finset.insert_erase he
      have hcomp := card_insert_component D K e hMerge
      have hcard := Finset.card_insert_of_notMem (show e ∉ K by simp [K])
      rw [hIns] at hcomp hcard
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simp [componentsCard_empty D]

/-- Every edge of a survivor is indispensable to the undirected component
partition. This is the forest criterion, including for multigraphs. -/
theorem active_free_forest [Fintype V] (D : GainDigraph V E G)
    (success J : Finset E) (hJ : J ⊆ success)
    (ha : ¬ (activeEdges D success J).Nonempty) (e : E) (he : e ∈ J) :
    ¬ (componentSetoid D (↑(J.erase e))).r (D.tail e) (D.head e) := by
  intro hr
  have hs := active_free_card D success J hJ ha
  have hb := component_rank_bound D (J.erase e)
  have hc := componentsCard_congr D (redundant_insert_components D (J.erase e) e hr)
  rw [Finset.insert_erase he] at hc
  have hLt := Finset.card_erase_lt_of_mem he
  omega

end Saf
