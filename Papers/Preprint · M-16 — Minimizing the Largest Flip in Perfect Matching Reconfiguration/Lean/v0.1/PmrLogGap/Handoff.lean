import PmrLogGap.SquareRoutes

namespace PmrLogGap.Subdivision

open SiteGraph

variable {E V : Type*} {H : Source E V} {n : ℕ} (P : Ports H n)

private theorem assignment_same_away {o q : Link E n → Bool} {j : Link E n}
    (hsame : ∀ k, k ≠ j → o k = q k)
    (x : Shore (E := E) (V := V) (n := n)) (hx : x ≠ Sum.inl j) :
    assignmentSite (H := H) o x = assignmentSite (H := H) q x := by
  cases x with
  | inr x => rfl
  | inl k =>
    have hn : k ≠ j := fun h => hx (congrArg Sum.inl h)
    simp only [assignmentSite, hsame k hn]

private theorem assignment_changed_at {o q : Link E n → Bool} {j : Link E n}
    (h : o j ≠ q j) : assignmentSite (H := H) o (Sum.inl j) ≠
      assignmentSite (H := H) q (Sum.inl j) := by
  cases ho : o j <;> cases hq : q j
  · exact (h (ho.trans hq.symm)).elim
  · simpa [assignmentSite,ho,hq] using distinct_endpoints H j
  · simpa [assignmentSite,ho,hq] using (distinct_endpoints H j).symm
  · exact (h (ho.trans hq.symm)).elim

private theorem port_has_diagonal :
    ∀ (site : Local.Site) (i : Fin 4), i.val < 3 →
      (Local.adjMask site i).testBit i.val = true := by
  decide +kernel

theorem absent_relay_port (N : CompleteNumbering P) (o : Link E n → Bool)
    (s : Site E V n) (hkind : P.kind s = 2) :
    Local.includes (assignedMask P o s) 2 = false := by
  cases he : Local.includes (assignedMask P o s) 2 with
  | false => rfl
  | true =>
    obtain ⟨x,hx,_⟩ := (assigned_present_iff P o s 2).mp (Or.inr he)
    simp [atLabel,N.relay_absent s hkind] at hx

/-- Keep the same four-digit permutation when adding one terminal
pair to a site. Its former formal fixed point becomes the rung. -/
private theorem grow_port_set (N : CompleteNumbering P) {o q : Link E n → Bool} {j : Link E n}
    (hsame : ∀ k, k ≠ j → o k = q k)
    {s : Site E V n} (hs : assignmentSite (H := H) o (.inl j) ≠ s)
    (p : Local.Partners) (hp : Local.Valid (P.kind s) (assignedMask P o s) p) :
    Local.Valid (P.kind s) (assignedMask P q s) p := by
  refine ⟨absent_relay_port P N q s, hp.2.1, ?_⟩
  intro i
  have hkeep : Local.Present (assignedMask P o s) i → Local.Present (assignedMask P q s) i := by
    intro hi
    obtain ⟨x,hx,hsite⟩ := (assigned_present_iff P o s i).mp hi
    have hne : x ≠ .inl j := fun h => hs (h ▸ hsite)
    exact (assigned_present_iff P q s i).mpr
      ⟨x,hx,(assignment_same_away hsame x hne).symm.trans hsite⟩
  by_cases hq : Local.Present (assignedMask P q s) i
  · rw [if_pos hq]
    by_cases ho : Local.Present (assignedMask P o s) i
    · have h := hp.2.2 i
      rwa [if_pos ho] at h
    · rw [Local.partner_inactive hp ho]
      have hi : i.val < 3 := by
        have hi4 := i.isLt
        by_contra hn
        exact ho (Or.inl (Fin.ext (by omega)))
      exact port_has_diagonal (P.kind s) i hi
  · rw [if_neg hq]
    exact Local.partner_inactive hp (fun h => hq (hkeep h))

private theorem glue_fixed_label (N : CompleteNumbering P) (o : Link E n → Bool)
    (c : LocalChoices P o) (s : Site E V n)
    (i : {i : Fin 4 // Local.Present (assignedMask P o s) i})
    (hi : Local.partner (c s).val i.val = i.val) :
    (glue P N o c).partner (siteLabels P N o s i).val = (siteLabels P N o s i).val := by
  rw [glue_partner_at]
  exact congrArg (fun z => (siteLabels P N o s z).val) (Subtype.ext hi)

theorem matching_ext {M N : Matching (graph P)} (h : M.partner = N.partner) : M = N := by
  cases M
  cases N
  cases h
  rfl

/-- Two orientations differing on one link have a common perfect
matching. At each affected site use a matching for its smaller port
set and put the shared rung on the changing pair. -/
theorem shared_rung_matching (N : CompleteNumbering P) (o q : Link E n → Bool)
    (j : Link E n) (hneq : o j ≠ q j) (hsame : ∀ i, i ≠ j → o i = q i)
    (ho : ∀ s, Local.Incoming (P.kind s) (assignedMask P o s))
    (hq : ∀ s, Local.Incoming (P.kind s) (assignedMask P q s)) :
    ∃ a : LocalChoices P o, ∃ b : LocalChoices P q, glue P N o a = glue P N q b := by
  classical
  let s₀ := assignmentSite (H := H) o (.inl j)
  let s₁ := assignmentSite (H := H) q (.inl j)
  have hdiff : s₀ ≠ s₁ := assignment_changed_at hneq
  have H₀ (s) := (Local.local_matching _ _).1.mpr (ho s)
  have H₁ (s) := (Local.local_matching _ _).1.mpr (hq s)
  let base (s : Site E V n) : Local.Partners :=
    if s = s₀ then Classical.choose (H₁ s) else Classical.choose (H₀ s)
  have hbase₀ (s : Site E V n) (hs : s ≠ s₀) :
      Local.Valid (P.kind s) (assignedMask P o s) (base s) := by
    simpa only [base,if_neg hs] using Classical.choose_spec (H₀ s)
  have hbase₁ (s : Site E V n) (hs : s = s₀) :
      Local.Valid (P.kind s) (assignedMask P q s) (base s) := by
    simpa only [base,if_pos hs] using Classical.choose_spec (H₁ s)
  let a : LocalChoices P o := fun s => ⟨base s, by
    by_cases hs : s = s₀
    · apply grow_port_set P N (fun i hi => (hsame i hi).symm) (j := j) (s := s)
      · exact fun h => hdiff (hs.symm.trans h.symm)
      · exact hbase₁ s hs
    · exact hbase₀ s hs⟩
  let b : LocalChoices P q := fun s => ⟨base s, by
    by_cases hs : s = s₀
    · exact hbase₁ s hs
    · exact grow_port_set P N hsame hs.symm (base s) (hbase₀ s hs)⟩
  refine ⟨a,b,matching_ext P (Equiv.ext (fun x => ?_))⟩
  by_cases hx : x = Sum.inl j
  · subst x
    let i := (siteLabels P N o s₀).symm ⟨Sum.inl j,rfl⟩
    let k := (siteLabels P N q s₁).symm ⟨Sum.inl j,rfl⟩
    have hi : (siteLabels P N o s₀ i).val = Sum.inl j :=
      congrArg Subtype.val ((siteLabels P N o s₀).apply_symm_apply _)
    have hk : (siteLabels P N q s₁ k).val = Sum.inl j :=
      congrArg Subtype.val ((siteLabels P N q s₁).apply_symm_apply _)
    have hiLabel := siteLabels_label P N o s₀ i
    have hkLabel := siteLabels_label P N q s₁ k
    rw [hi] at hiLabel
    rw [hk] at hkLabel
    have hiOff : ¬ Local.Present (assignedMask P q s₀) i.val := by
      intro h
      obtain ⟨y,hy,hy'⟩ := (assigned_present_iff P q s₀ i.val).mp h
      have he := Option.some.inj (hy.symm.trans hiLabel)
      subst y
      exact hdiff hy'.symm
    have hkOff : ¬ Local.Present (assignedMask P o s₁) k.val := by
      intro h
      obtain ⟨y,hy,hy'⟩ := (assigned_present_iff P o s₁ k.val).mp h
      have he := Option.some.inj (hy.symm.trans hkLabel)
      subst y
      exact hdiff hy'
    have hfix₀ : Local.partner (a s₀).val i.val = i.val :=
      Local.partner_inactive (hbase₁ _ rfl) hiOff
    have hfix₁ : Local.partner (b s₁).val k.val = k.val :=
      Local.partner_inactive (hbase₀ _ hdiff.symm) hkOff
    exact (by simpa only [hi] using glue_fixed_label P N o a s₀ i hfix₀).trans
      (by simpa only [hk] using (glue_fixed_label P N q b s₁ k hfix₁).symm)
  · let s := assignmentSite (H := H) o x
    have hs : assignmentSite (H := H) q x = s := (assignment_same_away hsame x hx).symm
    let i := (siteLabels P N o s).symm ⟨x,rfl⟩
    let k := (siteLabels P N q s).symm ⟨x,hs⟩
    have hi : (siteLabels P N o s i).val = x := congrArg Subtype.val ((siteLabels P N o s).apply_symm_apply _)
    have hk : (siteLabels P N q s k).val = x := congrArg Subtype.val ((siteLabels P N q s).apply_symm_apply _)
    have hiLabel := siteLabels_label P N o s i
    have hkLabel := siteLabels_label P N q s k
    rw [hi] at hiLabel
    rw [hk] at hkLabel
    have hsameInput : i.val = k.val :=
      label_injective P N.toNumbering s _ _ x hiLabel hkLabel
    have hiOut := siteLabels_label P N o s (Local.restrictedPartner (a s).property i)
    have hkOut := siteLabels_label P N q s (Local.restrictedPartner (b s).property k)
    change atLabel P s (Local.partner (base s) i.val) = _ at hiOut
    change atLabel P s (Local.partner (base s) k.val) = _ at hkOut
    rw [hsameInput] at hiOut
    have hh := Option.some.inj (hiOut.symm.trans hkOut)
    simpa only [glue_partner_at P N o a s i |>.symm, glue_partner_at P N q b s k |>.symm, hi, hk]
      using hh

/-- Every legal single-link reversal lifts to a square route between
arbitrary matchings encoded by its two orientations. -/
theorem handoff_square_route [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (N : CompleteNumbering P) (o q : Link E n → Bool) (j : Link E n)
    (hneq : o j ≠ q j) (hsame : ∀ i, i ≠ j → o i = q i) (a : LocalChoices P o) (b : LocalChoices P q) :
    Relation.ReflTransGen (SquareFlip P) (glue P N o a) (glue P N q b) := by
  have ho s := (Local.local_matching (P.kind s) (assignedMask P o s)).1.mp ⟨_,(a s).property⟩
  have hq s := (Local.local_matching (P.kind s) (assignedMask P q s)).1.mp ⟨_,(b s).property⟩
  obtain ⟨a',b',h⟩ := shared_rung_matching P N o q j hneq hsame ho hq
  have h₁ := same_orientation_square_route P N o a a'
  have h₂ := same_orientation_square_route P N q b' b
  exact h₁.trans (h ▸ h₂)

end PmrLogGap.Subdivision
