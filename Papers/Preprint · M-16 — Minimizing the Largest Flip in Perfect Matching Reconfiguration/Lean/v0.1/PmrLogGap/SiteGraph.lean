import PmrLogGap.Chain

open scoped BigOperators

namespace PmrLogGap.SiteGraph

variable {J S : Type*}

abbrev Vertex (J S : Type*) := J ⊕ S

/-- Both shores have one vertex per link and one private interior per
site. Local edges have a unique site unless they are shared rungs. -/
structure Graph (J S : Type*) where
  incident : S → J → Prop
  localEdge : S → Vertex J S → Vertex J S → Prop
  local_at : ∀ s x y, localEdge s x y →
    (x.elim (incident s) (· = s)) ∧ (y.elim (incident s) (· = s))
  unique_nonrung : ∀ s t x y, (¬ ∃ j, x = Sum.inl j ∧ y = Sum.inl j) →
    localEdge s x y → localEdge t x y → s = t

def Rung (x y : Vertex J S) : Prop := ∃ j, x = Sum.inl j ∧ y = Sum.inl j

def Edge (T : Graph J S) (x y : Vertex J S) : Prop :=
  Rung x y ∨ ∃ s, T.localEdge s x y

structure Matching (T : Graph J S) where
  partner : Vertex J S ≃ Vertex J S
  edge : ∀ x, Edge T x (partner x)

variable {T : Graph J S}

noncomputable def Matching.owner (M : Matching T) (x : Vertex J S) : Option S := by
  classical
  exact if h : Rung x (M.partner x) then none else
    some (Classical.choose ((M.edge x).resolve_left h))

theorem Matching.owner_none (M : Matching T) (x : Vertex J S) :
    M.owner x = none ↔ Rung x (M.partner x) := by
  classical
  unfold Matching.owner
  split <;> simp_all

theorem Matching.owner_local (M : Matching T) {x : Vertex J S} {s : S}
    (ho : M.owner x = some s) : T.localEdge s x (M.partner x) := by
  classical
  unfold Matching.owner at ho
  split at ho
  · contradiction
  · rename_i hn
    have hc := Classical.choose_spec ((M.edge x).resolve_left hn)
    exact (Option.some.inj ho) ▸ hc

theorem Matching.owner_black_interior (M : Matching T) (s : S) :
    M.owner (Sum.inr s) = some s := by
  cases h : M.owner (Sum.inr s) with
  | none =>
    obtain ⟨j,hj,_⟩ := (M.owner_none _).mp h
    contradiction
  | some t =>
    have ht : s = t := (T.local_at t _ _ (M.owner_local h)).1
    rw [ht]

theorem Matching.owner_white_interior (M : Matching T) (s : S) :
    M.owner (M.partner.symm (Sum.inr s)) = some s := by
  cases h : M.owner (M.partner.symm (Sum.inr s)) with
  | none =>
    obtain ⟨j,_,hj⟩ := (M.owner_none _).mp h
    rw [Equiv.apply_symm_apply] at hj
    contradiction
  | some t =>
    have ht := (T.local_at t _ _ (M.owner_local h)).2
    simpa using congrArg some (show t = s from (by simpa using ht : s = t).symm)

theorem owner_match_of_partner {M N : Matching T} {x : Vertex J S}
    (h : M.partner x = N.partner x) : M.owner x = N.owner x := by
  cases hm : M.owner x with
  | none =>
    have hr := (M.owner_none _).mp hm
    rw [h] at hr
    exact ((N.owner_none _).mpr hr).symm
  | some s =>
    cases hn : N.owner x with
    | none =>
      have hr := (N.owner_none _).mp hn
      rw [← h] at hr
      have := (M.owner_none _).mpr hr
      rw [hm] at this
      contradiction
    | some t =>
      have hr : ¬ Rung x (M.partner x) := by
        intro hr
        have := (M.owner_none _).mpr hr
        rw [hm] at this
        contradiction
      have hN := N.owner_local hn
      rw [← h] at hN
      exact congrArg some (T.unique_nonrung s t _ _ hr (M.owner_local hm) hN)

noncomputable def blackOwner (M : Matching T) (j : J) : Option S := M.owner (Sum.inl j)

noncomputable def whiteOwner (M : Matching T) (j : J) : Option S :=
  M.owner (M.partner.symm (Sum.inl j))

theorem rung_both (M : Matching T) (j : J) :
    blackOwner M j = none ↔ whiteOwner M j = none := by
  rw [blackOwner, whiteOwner, M.owner_none, M.owner_none]
  constructor
  · rintro ⟨k,hk,hp⟩
    have h : j = k := Sum.inl.inj hk
    subst k
    exact ⟨j, by rw [← hp, Equiv.symm_apply_apply], M.partner.apply_symm_apply _⟩
  · rintro ⟨k,hk,hp⟩
    rw [Equiv.apply_symm_apply] at hp
    have h : j = k := Sum.inl.inj hp
    subst k
    exact ⟨j, rfl, by rw [← hk, Equiv.apply_symm_apply]⟩

noncomputable def owns (a : Option S) (s : S) : ℤ := by
  classical
  exact if a = some s then 1 else 0

def incidenceCharge (M : Matching T) (s : S) (j : J) : ℤ :=
  owns (blackOwner M j) s - owns (whiteOwner M j) s

/-- Selected edges with a given owner cover equally many vertices of
the two shores, including exactly one interior on each shore. -/
theorem conservation [Fintype J] [Fintype S] (M : Matching T) (s : S) :
    (∑ j : J, incidenceCharge M s j) = 0 := by
  classical
  have hall : (∑ x : Vertex J S, owns (M.owner x) s) =
      ∑ y : Vertex J S, owns (M.owner (M.partner.symm y)) s := by
    refine Fintype.sum_equiv M.partner _ _ ?_
    intro x
    rw [Equiv.symm_apply_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hall
  have hinterior : (∑ t : S, owns (M.owner (Sum.inr t)) s) =
      ∑ t : S, owns (M.owner (M.partner.symm (Sum.inr t))) s := by
    apply Finset.sum_congr rfl
    intro t _
    rw [M.owner_black_interior, M.owner_white_interior]
  have hterminal : (∑ j : J, owns (blackOwner M j) s) =
      ∑ j : J, owns (whiteOwner M j) s := by
    change (∑ j : J, owns (M.owner (Sum.inl j)) s) =
      ∑ j : J, owns (M.owner (M.partner.symm (Sum.inl j))) s
    rw [← hinterior] at hall
    exact add_right_cancel hall
  simp only [incidenceCharge, Finset.sum_sub_distrib, hterminal, sub_self]

theorem charge_zero_not_incident (M : Matching T) (s : S) (j : J)
    (hn : ¬ T.incident s j) : incidenceCharge M s j = 0 := by
  classical
  have hb : blackOwner M j ≠ some s := by
    intro ho
    exact hn ((T.local_at s _ _ (M.owner_local ho)).1)
  have hw : whiteOwner M j ≠ some s := by
    intro ho
    have h := (T.local_at s _ _ (M.owner_local ho)).2
    rw [Equiv.apply_symm_apply] at h
    exact hn h
  simp [incidenceCharge, owns, hb, hw]

structure Ends (T : Graph J S) where
  left : J → S
  right : J → S
  distinct : ∀ j, left j ≠ right j
  exactly : ∀ s j, T.incident s j ↔ s = left j ∨ s = right j

noncomputable def endOwner (B : Ends T) (j : J) (o : Option S) : Option Bool := by
  classical
  exact o.map (fun s => decide (s = B.right j))

noncomputable def linkOwners (B : Ends T) (M : Matching T) (j : J) : Chain.Owners where
  black := endOwner B j (blackOwner M j)
  white := endOwner B j (whiteOwner M j)
  rung := by simpa [endOwner] using rung_both M j

theorem color_left (B : Ends T) (j : J) (o : Option S)
    (ho : ∀ s, o = some s → T.incident s j) :
    endOwner B j o = some false ↔ o = some (B.left j) := by
  classical
  cases o with
  | none => simp [endOwner]
  | some s =>
    rcases (B.exactly _ _).mp (ho s rfl) with rfl | rfl
    · simp [endOwner, B.distinct]
    · simp [endOwner, B.distinct, (B.distinct j).symm]

theorem color_right (B : Ends T) (j : J) (o : Option S) :
    endOwner B j o = some true ↔ o = some (B.right j) := by
  classical
  cases o <;> simp [endOwner]

theorem left_charge (B : Ends T) (M : Matching T) (j : J) :
    Chain.charge (linkOwners B M j) false = incidenceCharge M (B.left j) j := by
  classical
  have hb (s : S) (ho : blackOwner M j = some s) : T.incident s j :=
    (T.local_at s _ _ (M.owner_local ho)).1
  have hw (s : S) (ho : whiteOwner M j = some s) : T.incident s j := by
    have h := (T.local_at s _ _ (M.owner_local ho)).2
    simpa using h
  simp [Chain.charge, linkOwners, incidenceCharge, owns, color_left B j _ hb, color_left B j _ hw]

theorem right_charge (B : Ends T) (M : Matching T) (j : J) :
    Chain.charge (linkOwners B M j) true = incidenceCharge M (B.right j) j := by
  classical
  simp [Chain.charge, linkOwners, incidenceCharge, owns, color_right]

/-- At a relay between two links there are no other incident links. Its
two end charges cancel for every perfect matching of the site graph. -/
theorem relay_conservation [Fintype J] [Fintype S] (B : Ends T) (M : Matching T)
    (i j : J) (hij : i ≠ j) (hs : B.right i = B.left j)
    (honly : ∀ k, T.incident (B.right i) k → k = i ∨ k = j) :
    Chain.charge (linkOwners B M i) true + Chain.charge (linkOwners B M j) false = 0 := by
  classical
  have hsum : (∑ k ∈ ({i,j} : Finset J), incidenceCharge M (B.right i) k) = 0 := by
    rw [← conservation M (B.right i)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hnot
    apply charge_zero_not_incident
    intro hk
    exact hnot (by simpa using honly k hk)
  rw [right_charge, left_charge, ← hs]
  simpa [Finset.sum_insert, hij] using hsum

theorem changed_black_partner (B : Ends T) (M N : Matching T) (j : J)
    (h : (linkOwners B M j).black ≠ (linkOwners B N j).black) :
    M.partner (Sum.inl j) ≠ N.partner (Sum.inl j) := by
  intro he
  exact h (congrArg (endOwner B j) (owner_match_of_partner he))

theorem changed_white_partner (B : Ends T) (M N : Matching T) (j : J)
    (h : (linkOwners B M j).white ≠ (linkOwners B N j).white) :
    M.partner.symm (Sum.inl j) ≠ N.partner.symm (Sum.inl j) := by
  intro he
  have hp : M.partner (M.partner.symm (Sum.inl j)) = N.partner (M.partner.symm (Sum.inl j)) := by
    rw [Equiv.apply_symm_apply, he, Equiv.apply_symm_apply]
  have ho : whiteOwner M j = whiteOwner N j := by
    change M.owner (M.partner.symm (Sum.inl j)) = N.owner (N.partner.symm (Sum.inl j))
    exact (owner_match_of_partner hp).trans (congrArg N.owner he)
  exact h (congrArg (endOwner B j) ho)

end PmrLogGap.SiteGraph
