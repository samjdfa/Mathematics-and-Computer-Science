import PmrLogGap.ChainRoute

namespace PmrLogGap.Subdivision

open SiteGraph Projection

variable {E V : Type*} {H : Source E V} {n : ℕ} (P : Ports H n)
    [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

private abbrev Match := Matching (graph P)

theorem uniform_legal (N : ReductionNumbering P) (o : Orientation E) (h : LegalOrientation P o) :
    ∀ s, Local.Incoming (P.kind s) (assignedMask P (uniform o) s) := by
  intro s
  cases s with
  | inl v => rw [uniform_mask_original P]; exact h v
  | inr p =>
    obtain ⟨e,k⟩ := p
    apply relay_supplied_legal P N _ e k
    cases he : o e with
    | true =>
      refine ⟨(e,⟨k.val,by have := k.isLt; omega⟩),?_⟩
      have hk := k.isLt
      simp [assignmentSite,uniform,he,right,show k.val ≠ n+2 by omega]
    | false =>
      refine ⟨(e,⟨k.val+1,by have := k.isLt; omega⟩),?_⟩
      simp [assignmentSite,uniform,he,left]

noncomputable def endpointChoices (N : ReductionNumbering P) (o : Orientation E)
    (h : LegalOrientation P o) : LocalChoices P (uniform o) := by
  classical
  intro s
  exact ⟨Classical.choose ((Local.local_matching _ _).1.mpr (uniform_legal P N o h s)),
    Classical.choose_spec ((Local.local_matching _ _).1.mpr (uniform_legal P N o h s))⟩

noncomputable def encode (N : ReductionNumbering P) (o : Orientation E)
    (h : LegalOrientation P o) : Match P :=
  glue P N.toCompleteNumbering (uniform o) (endpointChoices P N o h)

private theorem glue_local_edge (N : CompleteNumbering P) (o : Link E n → Bool)
    (c : LocalChoices P o) (x : Shore (E := E) (V := V) (n := n)) :
    (graph P).localEdge (assignmentSite (H := H) o x) x ((glue P N o c).partner x) := by
  let s := assignmentSite (H := H) o x
  let i := (siteLabels P N o s).symm ⟨x,rfl⟩
  let j := Local.restrictedPartner (c s).property i
  have hi : (siteLabels P N o s i).val = x :=
    congrArg Subtype.val ((siteLabels P N o s).apply_symm_apply _)
  have he : (glue P N o c).partner x = (siteLabels P N o s j).val := by
    rw [← hi,glue_partner_at]
  refine ⟨i.val,j.val,?_,?_,?_⟩
  · simpa only [hi] using siteLabels_label P N o s i
  · rw [he]
    exact siteLabels_label P N o s j
  · have ht := (c s).property.2.2 i.val
    rwa [if_pos i.property] at ht

private theorem glue_partner_site (N : CompleteNumbering P) (o : Link E n → Bool)
    (c : LocalChoices P o) (x : Shore (E := E) (V := V) (n := n)) :
    assignmentSite (H := H) o ((glue P N o c).partner x) = assignmentSite (H := H) o x := by
  let s := assignmentSite (H := H) o x
  let i := (siteLabels P N o s).symm ⟨x,rfl⟩
  let j := Local.restrictedPartner (c s).property i
  have hi : (siteLabels P N o s i).val = x :=
    congrArg Subtype.val ((siteLabels P N o s).apply_symm_apply _)
  rw [← hi,glue_partner_at]
  exact (siteLabels P N o s j).property.trans (siteLabels P N o s i).property.symm

private theorem glue_owner_site (N : CompleteNumbering P) (o : Link E n → Bool)
    (c : LocalChoices P o) (x : Shore (E := E) (V := V) (n := n))
    (s : Site E V n) (hs : (glue P N o c).owner x = some s) :
    s = assignmentSite (H := H) o x := by
  have hnr : ¬ Rung x ((glue P N o c).partner x) := by
    intro hr
    have hh := ((glue P N o c).owner_none x).mpr hr
    rw [hs] at hh
    contradiction
  exact (graph P).unique_nonrung s _ _ _ hnr
    ((glue P N o c).owner_local hs) (glue_local_edge P N o c x)

theorem glue_balanced (N : CompleteNumbering P) (o : Link E n → Bool) (c : LocalChoices P o) :
    Balanced P (glue P N o c) := by
  intro j
  let M := glue P N o c
  have hr := rung_both M j
  have hb : blackOwner M j = whiteOwner M j := by
    cases hb : blackOwner M j with
    | none => exact (hr.mp hb).symm
    | some s =>
      cases hw : whiteOwner M j with
      | none =>
        have hc := hr.mpr hw
        rw [hb] at hc
        contradiction
      | some t =>
        have hs := glue_owner_site P N o c (.inl j) s hb
        have ht := glue_owner_site P N o c (M.partner.symm (.inl j)) t hw
        have he := glue_partner_site P N o c (M.partner.symm (.inl j))
        change assignmentSite (H := H) o (M.partner (M.partner.symm (.inl j))) = _ at he
        rw [Equiv.apply_symm_apply] at he
        exact congrArg some (hs.trans (he.trans ht.symm))
  exact fun h => h (congrArg (endOwner (ends P) j) hb)

theorem encode_extends (N : ReductionNumbering P) (o : Orientation E) (h : LegalOrientation P o) :
    Extends o (claims P (encode P N o h)) := by
  intro e bit he
  let M := encode P N o h
  cases bit with
  | false =>
    have hf := claimed_false P M e he
    let j : Link E n := (e,0)
    rw [← show ownerAt P M e j.2.val = linkOwners (ends P) M j from ownerAt_fin P M e j.2] at *
    have hf' : endOwner (ends P) j (blackOwner M j) = some false := by
      simpa only [ownerAt_fin,linkOwners] using hf
    have hinc (s) (ho : blackOwner M j = some s) : (graph P).incident s j :=
      ((graph P).local_at s _ _ (M.owner_local ho)).1
    have ho := (color_left (ends P) j _ hinc).mp hf'
    have hs := glue_owner_site P N.toCompleteNumbering (uniform o) (endpointChoices P N o h)
      (.inl j) (left H j) ho
    cases hb : o e with
    | false => rfl
    | true =>
      exact (distinct_endpoints H j (by simpa [assignmentSite,uniform,j,hb] using hs)).elim
  | true =>
    have hf := claimed_true P M e he
    let j : Link E n := (e,⟨n+2,by omega⟩)
    have hh := ownerAt_fin P M e j.2
    change ownerAt P M e (n+2) = linkOwners (ends P) M j at hh
    rw [hh] at hf
    have ho := (color_right (ends P) j _).mp hf
    have hs := glue_owner_site P N.toCompleteNumbering (uniform o) (endpointChoices P N o h)
      (.inl j) (right H j) ho
    cases hb : o e with
    | true => rfl
    | false =>
      exact (distinct_endpoints H j (by simpa [assignmentSite,uniform,j,hb] using hs.symm)).elim

theorem encode_forward (N : ReductionNumbering P) {a b : Orientation E}
    (ha : LegalOrientation P a) (hb : LegalOrientation P b)
    (h : Relation.ReflTransGen (Step (LegalOrientation P)) a b) :
    Relation.ReflTransGen (SquareFlip P) (encode P N a ha) (encode P N b hb) := by
  induction h with
  | refl => exact .refl
  | @tail x y _ he ih =>
    obtain ⟨hx,hy,rest⟩ := he
    exact (ih hx).trans (source_step_square_route P N x y ⟨hx,hy,rest⟩
      (endpointChoices P N x hx) (endpointChoices P N y hy))

/-- The mathematical gap in the reduction. Reachable source
orientations admit square routes. Conversely, even allowing arbitrary
matching moves that cost less than the chain length cannot connect
unreachable source orientations. -/
theorem combinatorial_gap (N : ReductionNumbering P) (a b : Orientation E)
    (ha : LegalOrientation P a) (hb : LegalOrientation P b) :
    (Relation.ReflTransGen (Step (LegalOrientation P)) a b →
      Relation.ReflTransGen (SquareFlip P) (encode P N a ha) (encode P N b hb)) ∧
    (Relation.ReflTransGen (fun M N => partnerCost P M N < n+3)
      (encode P N a ha) (encode P N b hb) →
        Relation.ReflTransGen (Step (LegalOrientation P)) a b) := by
  refine ⟨encode_forward P N ha hb, ?_⟩
  intro h
  have hbal := glue_balanced P N.toCompleteNumbering (uniform a) (endpointChoices P N a ha)
  exact short_route_sound P N.toCompleteNumbering.toNumbering _ _ hbal h a b
    (encode_extends P N a ha) (encode_extends P N b hb)

theorem order_formula :
    2 * Fintype.card (Shore (E := E) (V := V) (n := n)) =
      2*Fintype.card V + (4*(n+3)-2)*Fintype.card E := by
  simp only [Shore,SiteGraph.Vertex,Link,Site,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have h : 4*(n+3)-2 = 4*n+10 := by omega
  rw [h]
  ring

end PmrLogGap.Subdivision
