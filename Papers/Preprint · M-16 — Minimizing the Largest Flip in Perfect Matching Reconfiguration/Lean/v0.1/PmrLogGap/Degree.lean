import PmrLogGap.Gap

namespace PmrLogGap.Subdivision

open SiteGraph

variable {E V : Type*} {H : Source E V} {n : ℕ} (P : Ports H n)
    [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

private def portAdjacent (side : Bool) (kind : Local.Site) (i j : Fin 4) : Bool :=
  if side then (Local.adjMask kind i).testBit j.val else (Local.adjMask kind j).testBit i.val

private theorem terminal_off_rung_count :
    ∀ (side : Bool) (kind : Local.Site) (i : Fin 4), i.val < 3 →
      ((Finset.univ : Finset (Fin 4)).filter
        (fun j => j ≠ i ∧ portAdjacent side kind i j = true)).card ≤ 2 := by
  decide +kernel

private theorem interior_count :
    ∀ (side : Bool) (kind : Local.Site),
      ((Finset.univ : Finset (Fin 4)).filter
        (fun j => j ≠ 3 ∧ portAdjacent side kind 3 j = true)).card ≤ 3 := by
  decide +kernel

private def localAdj (side : Bool) (s : Site E V n)
    (x y : Shore (E := E) (V := V) (n := n)) : Prop :=
  ∃ i j : Fin 4, atLabel P s i = some x ∧ atLabel P s j = some y ∧
    portAdjacent side (P.kind s) i j = true

private theorem localAdj_iff (side : Bool) (s : Site E V n)
    (x y : Shore (E := E) (V := V) (n := n)) :
    localAdj P side s x y ↔ if side then localEdge P s x y else localEdge P s y x := by
  cases side with
  | true => rfl
  | false =>
    constructor
    · rintro ⟨i,j,hi,hj,h⟩
      exact ⟨j,i,hj,hi,h⟩
    · rintro ⟨j,i,hj,hi,h⟩
      exact ⟨i,j,hi,hj,h⟩

private noncomputable def localNeighbors (side : Bool) (s : Site E V n)
    (x : Shore (E := E) (V := V) (n := n)) : Finset (Shore (E := E) (V := V) (n := n)) := by
  classical
  exact Finset.univ.filter (fun y => y ≠ x ∧ localAdj P side s x y)

private theorem local_degree (N : Numbering P) (side : Bool) (s : Site E V n)
    (x : Shore (E := E) (V := V) (n := n)) (cap : ℕ)
    (hcap : ∀ i : Fin 4, atLabel P s i = some x →
      ((Finset.univ : Finset (Fin 4)).filter
        (fun j => j ≠ i ∧ portAdjacent side (P.kind s) i j = true)).card ≤ cap) :
    (localNeighbors P side s x).card ≤ cap := by
  classical
  by_cases h : ∃ i : Fin 4, atLabel P s i = some x
  · obtain ⟨i,hi⟩ := h
    let candidates := (Finset.univ : Finset (Fin 4)).filter
      (fun j => j ≠ i ∧ portAdjacent side (P.kind s) i j = true)
    have hsub : (localNeighbors P side s x).map ⟨some,fun _ _ h => Option.some.inj h⟩ ⊆
        candidates.image (atLabel P s) := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨hne,i',j,hi',hj,hadj⟩ := (Finset.mem_filter.mp hz).2
      have hsame := label_injective P N s i' i x hi' hi
      subst i'
      have hji : j ≠ i := by
        intro he
        subst j
        exact hne (Option.some.inj (hj.symm.trans hi))
      exact Finset.mem_image.mpr ⟨j,by simp [candidates,hji,hadj],hj⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_map] at hc
    exact hc.trans (Finset.card_image_le.trans (hcap i hi))
  · have he : localNeighbors P side s x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨_,i,_,hi,_,_⟩ := (Finset.mem_filter.mp hy).2
      exact h ⟨i,hi⟩
    simp [he]

noncomputable def neighbors (side : Bool) (x : Shore (E := E) (V := V) (n := n)) :
    Finset (Shore (E := E) (V := V) (n := n)) := by
  classical
  exact Finset.univ.filter (fun y =>
    if side then Edge (graph P) x y else Edge (graph P) y x)

private theorem rung_symm {x y : Shore (E := E) (V := V) (n := n)} : Rung x y ↔ Rung y x :=
  ⟨fun ⟨i,hx,hy⟩ => ⟨i,hy,hx⟩,fun ⟨i,hy,hx⟩ => ⟨i,hx,hy⟩⟩

private theorem mem_neighbors (side : Bool) (x y : Shore (E := E) (V := V) (n := n)) :
    y ∈ neighbors P side x ↔ Rung x y ∨ ∃ s, localAdj P side s x y := by
  classical
  cases side
  · simp only [neighbors,Finset.mem_filter,Finset.mem_univ,true_and,if_false,Edge,rung_symm]
    simp [localAdj_iff]
  · simp [neighbors,Edge,localAdj_iff,graph]

/-- Both shores of the constructed simple bipartite graph have
maximum degree at most five. A terminal has one shared rung and at
most two further neighbors at either site. -/
theorem maximum_degree_five (N : Numbering P) (side : Bool)
    (x : Shore (E := E) (V := V) (n := n)) : (neighbors P side x).card ≤ 5 := by
  classical
  cases x with
  | inr s =>
    have hsub : neighbors P side (.inr s) ⊆ localNeighbors P side s (.inr s) := by
      intro y hy
      rcases (mem_neighbors P side _ _).mp hy with ⟨j,h,_⟩ | ⟨t,i,j,hi,hj,ha⟩
      · contradiction
      · have hit := atLabel_incident P t i (.inr s) hi
        change s = t at hit
        subst t
        have hne : y ≠ .inr s := by
          intro h
          subst y
          have hi' := interior_label P s i hi
          have hj' := interior_label P s j hj
          rw [hi',hj'] at ha
          have hnone : ∀ side kind, portAdjacent side kind 3 3 = false := by decide +kernel
          rw [hnone] at ha
          contradiction
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne,i,j,hi,hj,ha⟩
    have hcap := local_degree P N side s (.inr s) 3 (fun i hi => by
      rw [interior_label P s i hi]
      exact interior_count side (P.kind s))
    exact (Finset.card_le_card hsub).trans (hcap.trans (by decide))
  | inl j =>
    have hlocal (s : Site E V n) : (localNeighbors P side s (.inl j)).card ≤ 2 := by
      apply local_degree P N side s (.inl j) 2
      intro i hi
      have hil : i.val < 3 := by
        by_contra h
        simp [atLabel,h] at hi
      exact terminal_off_rung_count side (P.kind s) i hil
    have hsub : neighbors P side (.inl j) ⊆
        {Sum.inl j} ∪ (localNeighbors P side (left H j) (.inl j) ∪
          localNeighbors P side (right H j) (.inl j)) := by
      intro y hy
      by_cases h : y = Sum.inl j
      · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr h)
      · rcases (mem_neighbors P side _ _).mp hy with ⟨i,hi,he⟩ | ⟨s,i,k,hi,hk,ha⟩
        · exact (h (he.trans hi.symm)).elim
        · have hm := Finset.mem_filter.mpr ⟨Finset.mem_univ y,h,i,k,hi,hk,ha⟩
          rcases (atLabel_incident P s i (.inl j) hi : Incident H s j) with rfl | rfl
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ hm)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ hm)
    have h₁ := Finset.card_le_card hsub
    have h₂ := Finset.card_union_le (s := ({Sum.inl j} : Finset (Shore (E := E) (V := V) (n := n))))
      (t := localNeighbors P side (left H j) (.inl j) ∪ localNeighbors P side (right H j) (.inl j))
    have h₃ := Finset.card_union_le (s := localNeighbors P side (left H j) (.inl j))
      (t := localNeighbors P side (right H j) (.inl j))
    rw [Finset.card_singleton] at h₂
    have hl := hlocal (left H j)
    have hr := hlocal (right H j)
    omega

end PmrLogGap.Subdivision
