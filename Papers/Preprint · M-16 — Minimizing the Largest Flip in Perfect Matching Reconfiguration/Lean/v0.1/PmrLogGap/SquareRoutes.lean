import PmrLogGap.Gluing

namespace PmrLogGap.Subdivision

open SiteGraph

variable {E V : Type*} {H : Source E V} {n : ℕ} (P : Ports H n)

private abbrev Match := Matching (graph P)

/-- Two perfect matchings are joined by a square flip if they exchange
the distinct white partners of two black vertices. The four edges
form an alternating square in the site graph. -/
def SquareFlip (M N : Match P) : Prop :=
  ∃ x y, x ≠ y ∧ N.partner x = M.partner y ∧ N.partner y = M.partner x ∧
    ∀ z, z ≠ x → z ≠ y → N.partner z = M.partner z

theorem square_cost [Fintype E] [Fintype V] {M N : Match P} (h : SquareFlip P M N) :
    partnerCost P M N = 2 := by
  classical
  obtain ⟨x,y,hxy,hx,hy,hother⟩ := h
  have he : changedBlack P M N = {x,y} := by
    ext z
    simp only [changedBlack, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hz
      by_contra hn
      push_neg at hn
      exact hz (hother z hn.1 hn.2).symm
    · rintro (rfl | rfl)
      · rw [hx]
        exact fun he => hxy (M.partner.injective he)
      · rw [hy]
        exact fun he => hxy (M.partner.injective he.symm)
  change (changedBlack P M N).card = 2
  simp [he,hxy]

theorem glue_partner_at (N : CompleteNumbering P) (o : Link E n → Bool)
    (c : LocalChoices P o) (s : Site E V n)
    (i : {i : Fin 4 // Local.Present (assignedMask P o s) i}) :
    (glue P N o c).partner (siteLabels P N o s i).val =
      (siteLabels P N o s (Local.restrictedPartner (c s).property i)).val := by
  have he : packed (H := H) o (siteLabels P N o s i).val = ⟨s,siteLabels P N o s i⟩ := by
    apply (packed (H := H) o).symm.injective
    rw [Equiv.symm_apply_apply]
    rfl
  change ((packed (H := H) o).symm
    ((Equiv.sigmaCongrRight (localOnSite P N o c))
      ((packed (H := H) o) (siteLabels P N o s i).val))) = _
  simp [he,packed,localOnSite]

private theorem glue_same_at (N : CompleteNumbering P) (o : Link E n → Bool)
    (c d : LocalChoices P o) (s : Site E V n)
    (he : c s = d s) (x : Shore (E := E) (V := V) (n := n))
    (hx : assignmentSite (H := H) o x = s) : (glue P N o c).partner x = (glue P N o d).partner x := by
  let i := (siteLabels P N o s).symm ⟨x,hx⟩
  have hi : (siteLabels P N o s i).val = x := congrArg Subtype.val ((siteLabels P N o s).apply_symm_apply _)
  rw [← hi, glue_partner_at, glue_partner_at, he]

theorem square_update [DecidableEq (Site E V n)] (N : CompleteNumbering P)
    (o : Link E n → Bool) (c : LocalChoices P o) (s : Site E V n)
    (p q : {p : Local.Partners // Local.Valid (P.kind s) (assignedMask P o s) p})
    (h : Local.Square (P.kind s) (assignedMask P o s) p.val q.val) :
    SquareFlip P (glue P N o (Function.update c s p)) (glue P N o (Function.update c s q)) := by
  classical
  obtain ⟨hp,hq,i,j,hij,hi,hj,hsame⟩ := h
  have hiP : Local.Present (assignedMask P o s) i := by
    by_contra H
    have h₁ := Local.partner_inactive hp H
    have h₂ := Local.partner_inactive hq H
    exact hij.ne (hp.2.1 i j (h₁.trans (hj.trans h₂).symm))
  have hjP : Local.Present (assignedMask P o s) j := by
    by_contra H
    have h₁ := Local.partner_inactive hp H
    have h₂ := Local.partner_inactive hq H
    exact hij.ne (hp.2.1 i j ((hi.trans h₂).trans h₁.symm))
  let a : {i : Fin 4 // Local.Present (assignedMask P o s) i} := ⟨i,hiP⟩
  let b : {i : Fin 4 // Local.Present (assignedMask P o s) i} := ⟨j,hjP⟩
  let X := siteLabels P N o s
  refine ⟨(X a).val,(X b).val, ?_, ?_, ?_, ?_⟩
  · intro h
    exact hij.ne (congrArg Subtype.val (X.injective (Subtype.ext h)))
  · rw [glue_partner_at, glue_partner_at, Function.update_self, Function.update_self]
    exact congrArg (fun u => (X u).val) (Subtype.ext hj.symm)
  · rw [glue_partner_at, glue_partner_at, Function.update_self, Function.update_self]
    exact congrArg (fun u => (X u).val) (Subtype.ext hi.symm)
  · intro z hza hzb
    by_cases hsite : assignmentSite (H := H) o z = s
    · let u := X.symm ⟨z,hsite⟩
      have huz : (X u).val = z := congrArg Subtype.val (X.apply_symm_apply ⟨z,hsite⟩)
      have hui : u.val ≠ i := fun he => hza (huz.symm.trans
        (congrArg (fun u => (X u).val) (Subtype.ext he)))
      have huj : u.val ≠ j := fun he => hzb (huz.symm.trans
        (congrArg (fun u => (X u).val) (Subtype.ext he)))
      rw [← huz, glue_partner_at, glue_partner_at, Function.update_self, Function.update_self]
      exact congrArg (fun u => (X u).val) (Subtype.ext (hsame u.val hui huj).symm)
    · exact glue_same_at P N o _ _ (assignmentSite (H := H) o z)
        (by simp [Function.update_of_ne hsite]) z rfl

private theorem update_route [DecidableEq (Site E V n)] (N : CompleteNumbering P)
    (o : Link E n → Bool) (c : LocalChoices P o) (s : Site E V n)
    (p q : Local.Partners)
    (h : Relation.ReflTransGen (Local.Square (P.kind s) (assignedMask P o s)) p q)
    (hp : Local.Valid (P.kind s) (assignedMask P o s) p)
    (hq : Local.Valid (P.kind s) (assignedMask P o s) q) :
    Relation.ReflTransGen (SquareFlip P) (glue P N o (Function.update c s ⟨p,hp⟩))
      (glue P N o (Function.update c s ⟨q,hq⟩)) := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact (ih he.1).tail
      (square_update P N o c s ⟨_,he.1⟩ ⟨_,hq⟩ he)

/-- For a fixed legal link orientation, all matchings made from its
local choices communicate by square flips. -/
theorem same_orientation_square_route [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (N : CompleteNumbering P) (o : Link E n → Bool) (a b : LocalChoices P o) :
    Relation.ReflTransGen (SquareFlip P) (glue P N o a) (glue P N o b) := by
  classical
  have Haux (S : Finset (Site E V n)) (a : LocalChoices P o)
      (he : ∀ s, s ∉ S → a s = b s) :
      Relation.ReflTransGen (SquareFlip P) (glue P N o a) (glue P N o b) := by
    induction S using Finset.induction_on generalizing a with
    | empty =>
      have hh : a = b := funext (fun s => he s (by simp))
      subst a
      exact .refl
    | @insert s S hs ih =>
      let a' := Function.update a s (b s)
      have hlocal := (Local.local_matching (P.kind s) (assignedMask P o s)).2
        (a s).val (b s).val (a s).property (b s).property
      have hu := update_route P N o a s _ _ hlocal (a s).property (b s).property
      have hsame : Function.update a s (a s) = a := by
        funext t
        by_cases h : t = s
        · subst t
          simp
        · simp [h]
      rw [hsame] at hu
      refine hu.trans (ih a' ?_)
      intro t ht
      by_cases h : t = s
      · subst t
        simp [a']
      · simp [a',h,he t (by simpa [h] using ht)]
  exact Haux Finset.univ a (by simp)

end PmrLogGap.Subdivision
