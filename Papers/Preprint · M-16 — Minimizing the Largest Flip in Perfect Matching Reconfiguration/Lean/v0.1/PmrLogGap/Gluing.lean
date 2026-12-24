import PmrLogGap.Legality

namespace PmrLogGap.Local

def Present (s : Ports) (i : Fin 4) : Prop := i = 3 ∨ includes s i = true

theorem partner_present {site : Site} {s : Ports} {p : Partners} (h : Valid site s p)
    {i : Fin 4} (hi : Present s i) : Present s (partner p i) := by
  by_contra H
  have he := h.2.2 (partner p i)
  rw [if_neg H] at he
  have hh := h.2.1 (partner p i) i he
  exact H (hh.symm ▸ hi)

theorem partner_inactive {site : Site} {s : Ports} {p : Partners} (h : Valid site s p)
    {i : Fin 4} (hi : ¬ Present s i) : partner p i = i := by
  have he := h.2.2 i
  rwa [if_neg hi] at he

/-- A valid four-label permutation restricts to a perfect matching on
the interiors and present terminal pairs. -/
noncomputable def restrictedPartner {site : Site} {s : Ports} {p : Partners}
    (h : Valid site s p) : {i : Fin 4 // Present s i} ≃ {i : Fin 4 // Present s i} := by
  let f (i : {i : Fin 4 // Present s i}) := (⟨partner p i.val,partner_present h i.property⟩ :
    {i : Fin 4 // Present s i})
  have hi : Function.Injective f := fun i j h' => Subtype.ext
    (h.2.1 i.val j.val (congrArg Subtype.val h'))
  exact Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩

end PmrLogGap.Local

namespace PmrLogGap.Subdivision

open SiteGraph

variable {E V : Type*} {H : Source E V} {n : ℕ} (P : Ports H n)

structure CompleteNumbering extends Numbering P where
  everyLink : ∀ s j, Incident H s j → ∃ i, P.link s i = some j

abbrev Shore := SiteGraph.Vertex (Link E n) (Site E V n)

def assignmentSite (o : Link E n → Bool) : Shore (E := E) (V := V) (n := n) → Site E V n
  | .inl j => if o j then right H j else left H j
  | .inr s => s

def Assigned (o : Link E n → Bool) (s : Site E V n) (i : Fin 4) : Prop :=
  ∃ x, atLabel P s i = some x ∧ assignmentSite (H := H) o x = s

private theorem interior_assigned (o : Link E n → Bool) (s : Site E V n) :
    Assigned P o s 3 := ⟨.inr s, by simp [atLabel], rfl⟩

noncomputable def assignedMask (o : Link E n → Bool) (s : Site E V n) : Local.Ports := by
  classical
  exact bitMask (decide (Assigned P o s 0)) (decide (Assigned P o s 1)) (decide (Assigned P o s 2))

theorem assigned_present_iff (o : Link E n → Bool) (s : Site E V n) (i : Fin 4) :
    Local.Present (assignedMask P o s) i ↔ Assigned P o s i := by
  classical
  rw [Local.Present, assignedMask, bitMask_spec]
  fin_cases i <;> simp [interior_assigned P o s]

theorem assignment_incident (o : Link E n → Bool) (j : Link E n) :
    Incident H (assignmentSite o (.inl j)) j := by
  unfold assignmentSite Incident
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Retained port labels and the vertices assigned to that site are
in bijection, including its private interior. -/
noncomputable def siteLabels (N : CompleteNumbering P) (o : Link E n → Bool) (s : Site E V n) :
    {i : Fin 4 // Local.Present (assignedMask P o s) i} ≃
      {x : Shore (E := E) (V := V) (n := n) // assignmentSite (H := H) o x = s} := by
  classical
  let f (i : {i : Fin 4 // Local.Present (assignedMask P o s) i}) :
      {x : Shore (E := E) (V := V) (n := n) // assignmentSite (H := H) o x = s} :=
    ⟨Classical.choose ((assigned_present_iff P o s i.val).mp i.property),
      (Classical.choose_spec ((assigned_present_iff P o s i.val).mp i.property)).2⟩
  have hf (i : {i : Fin 4 // Local.Present (assignedMask P o s) i}) :
      atLabel P s i.val = some (f i).val :=
    (Classical.choose_spec ((assigned_present_iff P o s i.val).mp i.property)).1
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    have he := congrArg Subtype.val h
    exact Subtype.ext (label_injective P N.toNumbering s i.val j.val (f i).val
      (hf i) (he.symm ▸ hf j))
  · intro x
    have hex : ∃ i, atLabel P s i = some x.val := by
      rcases x with ⟨⟨j | t⟩,hx⟩
      · obtain ⟨i,hi⟩ := N.everyLink s j (by rw [← hx]; exact assignment_incident P o j)
        refine ⟨⟨i.val,by have := i.isLt; omega⟩,?_⟩
        simp [atLabel,i.isLt,hi]
      · change t = s at hx
        subst t
        exact ⟨3,by simp [atLabel]⟩
    obtain ⟨i, hi⟩ := hex
    let u : {i : Fin 4 // Local.Present (assignedMask P o s) i} :=
      ⟨i,(assigned_present_iff P o s i).mpr ⟨x.val,hi,x.property⟩⟩
    exact ⟨u,Subtype.ext (Option.some.inj ((hf u).symm.trans hi))⟩

theorem siteLabels_label (N : CompleteNumbering P) (o : Link E n → Bool) (s : Site E V n)
    (i : {i : Fin 4 // Local.Present (assignedMask P o s) i}) :
    atLabel P s i.val = some (siteLabels P N o s i).val :=
  (Classical.choose_spec ((assigned_present_iff P o s i.val).mp i.property)).1

def packed (o : Link E n → Bool) :
    Shore (E := E) (V := V) (n := n) ≃
      Σ s : Site E V n, {x : Shore (E := E) (V := V) (n := n) //
        assignmentSite (H := H) o x = s} where
  toFun x := ⟨assignmentSite o x,⟨x,rfl⟩⟩
  invFun p := p.2.val
  left_inv _ := rfl
  right_inv p := by
    obtain ⟨s,x,h⟩ := p
    subst s
    rfl

abbrev LocalChoices (o : Link E n → Bool) :=
  ∀ s : Site E V n, {p : Local.Partners // Local.Valid (P.kind s) (assignedMask P o s) p}

noncomputable def localOnSite (N : CompleteNumbering P) (o : Link E n → Bool)
    (c : LocalChoices P o) (s : Site E V n) :
    {x : Shore (E := E) (V := V) (n := n) // assignmentSite (H := H) o x = s} ≃
      {x : Shore (E := E) (V := V) (n := n) // assignmentSite (H := H) o x = s} :=
  (siteLabels P N o s).symm.trans
    ((Local.restrictedPartner (c s).property).trans (siteLabels P N o s))

/-- Glue the local matchings on the disjoint site fibers. Both shores
use the same assignment of whole terminal pairs to sites. -/
noncomputable def glue (N : CompleteNumbering P) (o : Link E n → Bool) (c : LocalChoices P o) :
    Matching (graph P) where
  partner := (packed (H := H) o).trans
    ((Equiv.sigmaCongrRight (localOnSite P N o c)).trans (packed (H := H) o).symm)
  edge := by
    intro x
    let s := assignmentSite (H := H) o x
    let i := (siteLabels P N o s).symm ⟨x,rfl⟩
    let j := Local.restrictedPartner (c s).property i
    right
    refine ⟨s, i.val, j.val, ?_, siteLabels_label P N o s j, ?_⟩
    · have hi := siteLabels_label P N o s i
      simpa only [i, Equiv.apply_symm_apply] using hi
    · have h := (c s).property.2.2 i.val
      rwa [if_pos i.property] at h

/-- Every legal orientation of the links therefore has at least one
perfect matching realization in the site graph. -/
theorem realizable_link_orientation (N : CompleteNumbering P) (o : Link E n → Bool)
    (h : ∀ s, Local.Incoming (P.kind s) (assignedMask P o s)) :
    Nonempty (Matching (graph P)) := by
  classical
  let c : LocalChoices P o := fun s =>
    ⟨Classical.choose ((Local.local_matching _ _).1.mpr (h s)),
      Classical.choose_spec ((Local.local_matching _ _).1.mpr (h s))⟩
  exact ⟨glue P N o c⟩

end PmrLogGap.Subdivision
