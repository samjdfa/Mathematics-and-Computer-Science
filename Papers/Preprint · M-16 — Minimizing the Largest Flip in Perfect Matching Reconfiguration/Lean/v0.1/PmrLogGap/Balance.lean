import PmrLogGap.Subdivision

namespace PmrLogGap.Subdivision

open SiteGraph

variable {E V : Type*} {H : Source E V} {n : ℕ} (P : Ports H n)

private abbrev Match := Matching (graph P)

def Balanced (M : Match P) : Prop :=
  ∀ i, ¬ Chain.Split (linkOwners (ends P) M i)

noncomputable def ownerAt (M : Match P) (e : E) (j : ℕ) : Chain.Owners :=
  if h : j < n+3 then linkOwners (ends P) M (e,⟨j,h⟩)
  else ⟨none,none,Iff.rfl⟩

theorem ownerAt_fin (M : Match P) (e : E) (i : Fin (n+3)) :
    ownerAt P M e i.val = linkOwners (ends P) M (e,i) := by
  simp [ownerAt, i.isLt]

private theorem relay_right (e : E) (k : ℕ) (hk : k+1 < n+3) :
    right H (e,⟨k,by omega⟩) = (Sum.inr (e,⟨k,by omega⟩) : Site E V n) := by
  simp [right, show k ≠ n+2 by omega]

private theorem relay_left (e : E) (k : ℕ) (hk : k+1 < n+3) :
    left H (e,⟨k+1,hk⟩) = (Sum.inr (e,⟨k,by omega⟩) : Site E V n) := by
  simp [left]

private theorem relay_only (e : E) (k : ℕ) (hk : k+1 < n+3) (i : Link E n)
    (hi : Incident H (.inr (e,⟨k,by omega⟩)) i) :
    i = (e,⟨k,by omega⟩) ∨ i = (e,⟨k+1,hk⟩) := by
  obtain ⟨he,hk'|hk'⟩ := (relay_incident H e ⟨k,by omega⟩ i).mp hi
  · exact Or.inl (Prod.ext he.symm (Fin.ext hk'))
  · exact Or.inr (Prod.ext he.symm (Fin.ext hk'))

theorem chain_split_propagates [Fintype E] [Fintype V] (M : Match P)
    (e : E) (i : Fin (n+3)) (hi : Chain.Split (linkOwners (ends P) M (e,i))) :
    ∀ j : Fin (n+3), Chain.Split (linkOwners (ends P) M (e,j)) := by
  have hrelay (k : ℕ) (hk : k+1 < n+3) :
      Chain.charge (ownerAt P M e k) true + Chain.charge (ownerAt P M e (k+1)) false = 0 := by
    let a : Link E n := (e,⟨k,by omega⟩)
    let b : Link E n := (e,⟨k+1,hk⟩)
    have hr : (ends P).right a = Sum.inr (e, ⟨k,by omega⟩) := relay_right P e k hk
    have hl : (ends P).left b = Sum.inr (e, ⟨k,by omega⟩) := relay_left P e k hk
    have hab : a ≠ b := fun h => by
      have := congrArg (fun p : Link E n => p.2.val) h
      change k = k+1 at this
      omega
    have hr' := relay_conservation (ends P) M a b hab (hr.trans hl.symm)
      (fun j hj => relay_only P e k hk j (by simpa only [hr] using hj))
    simpa only [← ownerAt_fin P M e a.2, ← ownerAt_fin P M e b.2] using hr'
  intro j
  have hi' : Chain.Split (ownerAt P M e i.val) := by simpa only [ownerAt_fin] using hi
  have hj := Chain.split_propagates (n+3) (ownerAt P M e) hrelay i.isLt hi' j.val j.isLt
  simpa only [ownerAt_fin] using hj

theorem balanced_claims_cover [Fintype E] [Fintype V] (M : Match P) (hb : Balanced P M)
    (e : E) : Chain.CoveredRelays (n+3) (fun k => (ownerAt P M e k).black) := by
  intro k hk
  let a : Link E n := (e,⟨k,by omega⟩)
  let b : Link E n := (e,⟨k+1,hk⟩)
  have hr : (ends P).right a = Sum.inr (e, ⟨k,by omega⟩) := relay_right P e k hk
  have hl : (ends P).left b = Sum.inr (e, ⟨k,by omega⟩) := relay_left P e k hk
  have h := matching_covers_relay (ends P) M a b (no_interior_edge P) (hr.trans hl.symm)
    (fun j hj => relay_only P e k hk j (by simpa only [hr] using hj)) (hb a) (hb b)
  simpa only [← ownerAt_fin P M e a.2, ← ownerAt_fin P M e b.2] using h

/-- Starting with a split link, conservation at the first endpoint of
its chain forces a second split chain. -/
theorem second_split_chain [Fintype E] [Fintype V] (M : Match P)
    (e : E) (i : Fin (n+3)) (hi : Chain.Split (linkOwners (ends P) M (e,i))) :
    ∃ f, e ≠ f ∧ ∀ j : Fin (n+3), Chain.Split (linkOwners (ends P) M (f,j)) := by
  classical
  let first : Link E n := (e,0)
  let s : Site E V n := .inl (H.tail e)
  have hleft : (ends P).left first = s := by simp [ends, left, first, s]
  have hf := chain_split_propagates P M e i hi 0
  have hn : incidenceCharge M s first ≠ 0 := by
    rw [← hleft, ← left_charge (ends P) M first]
    exact (Chain.split_iff_charge _).mp hf
  obtain ⟨k,_,hk,hq⟩ := Chain.another_charged_chain Finset.univ (incidenceCharge M s)
    (conservation M s) (Finset.mem_univ first) hn
  have hsite : Incident H s k := by
    by_contra Hn
    exact hq (charge_zero_not_incident M s k Hn)
  have hne : e ≠ k.1 := by
    intro he
    have hfirst : Incident H s first := Or.inl hleft.symm
    exact hk (two_links_at_original H he.symm hsite hfirst)
  have hsplit : Chain.Split (linkOwners (ends P) M k) := by
    apply (Chain.split_iff_charge _).mpr
    rcases hsite with hs | hs
    · rw [left_charge]
      exact fun he => hq (hs.symm ▸ he)
    · intro he
      have hz : Chain.charge (linkOwners (ends P) M k) true = 0 := by
        rw [Chain.charge_opposite, he, neg_zero]
      rw [right_charge] at hz
      exact hq (hs.symm ▸ hz)
  exact ⟨k.1,hne,chain_split_propagates P M k.1 k.2 hsplit⟩

section Counting

variable [Fintype E] [Fintype V]

noncomputable def changedBlack (M N : Match P) :
    Finset (SiteGraph.Vertex (Link E n) (Site E V n)) := by
  classical
  exact Finset.univ.filter (fun x => M.partner x ≠ N.partner x)

noncomputable def changedWhite (M N : Match P) :
    Finset (SiteGraph.Vertex (Link E n) (Site E V n)) := by
  classical
  exact Finset.univ.filter (fun x => M.partner.symm x ≠ N.partner.symm x)

private theorem changedWhite_card (M N : Match P) :
    (changedWhite P M N).card = (changedBlack P M N).card := by
  classical
  have he : (changedBlack P M N).map M.partner.toEmbedding = changedWhite P M N := by
    apply Finset.ext
    intro y
    simp only [changedBlack, changedWhite, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x,hx,rfl⟩ hsame
      apply hx
      rw [Equiv.symm_apply_apply] at hsame
      exact (congrArg N.partner hsame).symm.trans (N.partner.apply_symm_apply _)
    · intro hy
      refine ⟨M.partner.symm y, ?_, M.partner.apply_symm_apply y⟩
      intro hs
      apply hy
      exact (congrArg N.partner.symm hs).symm.trans (by rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply])
  rw [← he, Finset.card_map]

/-- A flip of cost h changes h partners on the black shore. This is
also the number of removed matched edges of the flip. -/
noncomputable def partnerCost (M N : Match P) : ℕ := (changedBlack P M N).card

noncomputable def changedLinks (M N : Match P) : Finset (E × Fin (n+3) × Bool) := by
  classical
  exact Finset.univ.filter (fun t =>
    if t.2.2 then (Sum.inl (t.1,t.2.1)) ∈ changedWhite P M N
    else (Sum.inl (t.1,t.2.1)) ∈ changedBlack P M N)

theorem changedLinks_budget (M N : Match P) :
    (changedLinks P M N).card ≤ 2 * partnerCost P M N := by
  classical
  let mark (t : E × Fin (n+3) × Bool) :
      Bool × SiteGraph.Vertex (Link E n) (Site E V n) :=
    (t.2.2, Sum.inl (t.1,t.2.1))
  have hinj : Function.Injective mark := by
    rintro ⟨e,i,b⟩ ⟨e',i',b'⟩ h
    have he := Sum.inl.inj (congrArg Prod.snd h)
    have hb : b = b' := congrArg Prod.fst h
    cases he
    cases hb
    rfl
  let lefts := (changedBlack P M N).image (fun x => (false,x))
  let rights := (changedWhite P M N).image (fun x => (true,x))
  have hd : Disjoint lefts rights := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp hy
    have h := congrArg Prod.fst (ea.trans eb.symm)
    contradiction
  have hsub : (changedLinks P M N).image mark ⊆ lefts ∪ rights := by
    intro x hx
    obtain ⟨⟨e,i,b⟩, ht, rfl⟩ := Finset.mem_image.mp hx
    cases b with
    | false =>
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, by simpa [changedLinks] using ht,rfl⟩)
    | true =>
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, by simpa [changedLinks] using ht,rfl⟩)
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_union_of_disjoint hd] at h
  have hl : lefts.card = partnerCost P M N :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  have hr : rights.card = (changedWhite P M N).card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  rw [hl, hr, changedWhite_card] at h
  exact h.trans_eq (by simp [partnerCost, two_mul])

/-- Lemma 4 of the reduction: a move changing fewer than the chain
length matched edges cannot leave the balanced matchings. In fact the
argument applies to any pair of perfect matchings at this distance. -/
theorem short_move_preserves_balance (M N : Match P) (hM : Balanced P M)
    (hshort : partnerCost P M N < n+3) : Balanced P N := by
  classical
  intro ei hi
  obtain ⟨f,hne,hf⟩ := second_split_chain P N ei.1 ei.2 hi
  have he := chain_split_propagates P N ei.1 ei.2 hi
  have hs (a : E) (ha : a ∈ ({ei.1,f} : Finset E)) (i : Fin (n+3)) :
      Chain.Split (ownerAt P N a i.val) := by
    rw [ownerAt_fin]
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact he i
    · have := Finset.mem_singleton.mp ha
      subst a
      exact hf i
  have hb (a : E) (_ : a ∈ ({ei.1,f} : Finset E)) (i : Fin (n+3)) :
      ¬ Chain.Split (ownerAt P M a i.val) := by rw [ownerAt_fin]; exact hM (a,i)
  have hbound := Chain.two_split_chains_cost (n+3) (partnerCost P M N) ei.1 f hne
    (ownerAt P M) (ownerAt P N) (changedLinks P M N) (changedLinks_budget P M N) hb hs
    (fun a i hi => by
      rw [ownerAt_fin, ownerAt_fin] at hi
      have hd := changed_black_partner (ends P) M N (a,i) hi
      simpa [changedLinks, changedBlack] using hd)
    (fun a i hi => by
      rw [ownerAt_fin, ownerAt_fin] at hi
      have hd := changed_white_partner (ends P) M N (a,i) hi
      simpa [changedLinks, changedWhite] using hd)
  omega

end Counting

end PmrLogGap.Subdivision
