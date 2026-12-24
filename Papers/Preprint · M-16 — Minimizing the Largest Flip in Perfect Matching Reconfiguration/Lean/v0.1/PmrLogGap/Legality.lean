import PmrLogGap.Restriction

namespace PmrLogGap.Subdivision

open SiteGraph Projection

variable {E V : Type*} {H : Source E V} {n : ℕ} (P : Ports H n)
    [Fintype E] [Fintype V]

private abbrev Match := Matching (graph P)

def Supplies (o : Orientation E) (s : Site E V n) (j : Link E n) : Prop :=
  (o j.1 = false ∧ s = left H j) ∨ (o j.1 = true ∧ s = right H j)

def SuppliesPort (o : Orientation E) (s : Site E V n) (i : Fin 3) : Prop :=
  ∃ j, P.link s i = some j ∧ Supplies o s j

noncomputable def incomingMask (o : Orientation E) (s : Site E V n) : Local.Ports := by
  classical
  exact bitMask (decide (SuppliesPort P o s 0)) (decide (SuppliesPort P o s 1))
    (decide (SuppliesPort P o s 2))

/-- The local NCL inflow condition, with port 0 heavy at AND vertices. -/
def LegalOrientation (o : Orientation E) : Prop :=
  ∀ v : V, Local.Incoming (P.kind (.inl v)) (incomingMask P o (.inl v))

theorem and_inflow : ∀ a b c : Bool, Local.Incoming 0 (bitMask a b c) ↔
    2 ≤ 2*a.toNat + b.toNat + c.toNat := by decide +kernel

theorem or_inflow : ∀ a b c : Bool, Local.Incoming 1 (bitMask a b c) ↔
    2 ≤ 2*a.toNat + 2*b.toNat + 2*c.toNat := by decide +kernel

private theorem incoming_mono_bits (site : Local.Site) (a b c a' b' c' : Bool) :
    Local.Incoming site (bitMask a b c) →
    (a = true → a' = true) → (b = true → b' = true) → (c = true → c' = true) →
    (site = 2 → c' = false) → Local.Incoming site (bitMask a' b' c') := by
  revert site a b c a' b' c'
  decide +kernel

private theorem owned_link_supplied (M : Match P) (hM : Balanced P M)
    (o : Orientation E) (ho : Extends o (claims P M))
    (v : V) (j : Link E n) (hj : blackOwner M j = some (.inl v)) :
    Supplies o (.inl v) j := by
  have hsite : Incident H (.inl v) j := ((graph P).local_at (.inl v) _ _ (M.owner_local hj)).1
  rcases hsite with hL | hR
  · have hj0 : j.2.val = 0 := by
      unfold left at hL
      split at hL
      · assumption
      · contradiction
    have he : j = (j.1,0) := Prod.ext rfl (Fin.ext hj0)
    have hf : (linkOwners (ends P) M j).black = some false := by
      change endOwner (ends P) j (blackOwner M j) = some false
      rw [hj,hL]
      simp [endOwner,(ends P).distinct j]
    have hf' : (ownerAt P M j.1 0).black = some false := by
      have hh := ownerAt_fin P M j.1 (0 : Fin (n+3))
      simpa only [hh, ← he] using hf
    have hc : claims P M j.1 = some false := by simp [claims,hf']
    exact Or.inl ⟨ho j.1 false hc,hL⟩
  · have hlast : j.2.val = n+2 := by
      unfold right at hR
      split at hR
      · assumption
      · contradiction
    let k : Fin (n+3) := ⟨n+2,by omega⟩
    have he : j = (j.1,k) := Prod.ext rfl (Fin.ext hlast)
    have ht : (linkOwners (ends P) M j).black = some true := by
      change endOwner (ends P) j (blackOwner M j) = some true
      rw [hj,hR]
      simp [endOwner]
    have ht' : (ownerAt P M j.1 (n+2)).black = some true := by
      have hh := ownerAt_fin P M j.1 k
      change ownerAt P M j.1 (n+2) = _ at hh
      simpa only [hh, ← he] using ht
    have hn : (ownerAt P M j.1 0).black ≠ some false := by
      intro hz
      have h := Chain.no_opposite_claims (L := n+3) (by omega)
        (balanced_claims_cover P M hM j.1) hz
      exact h (by simpa only [show n+3-1 = n+2 by omega] using ht')
    have hc : claims P M j.1 = some true := by simp [claims,hn,ht']
    exact Or.inr ⟨ho j.1 true hc,hR⟩

private theorem kept_port_supplied (M : Match P) (hM : Balanced P M)
    (o : Orientation E) (ho : Extends o (claims P M))
    (v : V) (i : Fin 3) (hi : Kept P M (.inl v) ⟨i.val,by have := i.isLt; omega⟩) :
    SuppliesPort P o (.inl v) i := by
  obtain ⟨x,hx,hown⟩ := hi
  cases hp : P.link (.inl v) i with
  | none => simp [atLabel,i.isLt,hp] at hx
  | some j =>
    have he : x = Sum.inl j := by
      simpa [atLabel,i.isLt,hp,eq_comm] using hx
    subst x
    exact ⟨j,hp,owned_link_supplied P M hM o ho v j hown⟩

/-- Every orientation extending the claims of a balanced matching is
legal. The claimed pairs alone meet the site's NCL inflow requirement. -/
theorem extensions_legal (N : Numbering P) (M : Match P) (hM : Balanced P M)
    (o : Orientation E) (ho : Extends o (claims P M)) : LegalOrientation P o := by
  classical
  intro v
  let s : Site E V n := .inl v
  have hk := claimed_ports_legal P N M hM s
  rw [incomingMask]
  apply incoming_mono_bits (P.kind s)
    (decide (Kept P M s 0)) (decide (Kept P M s 1)) (decide (Kept P M s 2))
  · exact hk
  · exact fun h => decide_eq_true (kept_port_supplied P M hM o ho v 0 (of_decide_eq_true h))
  · exact fun h => decide_eq_true (kept_port_supplied P M hM o ho v 1 (of_decide_eq_true h))
  · exact fun h => decide_eq_true (kept_port_supplied P M hM o ho v 2 (of_decide_eq_true h))
  · intro h
    have hn : ¬ SuppliesPort P o s 2 := by
      rintro ⟨j,hj,_⟩
      rw [N.relay_absent s h] at hj
      contradiction
    simp [hn]

/-- Short-flip soundness for the actual matching construction, with
legality of all extensions derived from the local gadget theorem. -/
theorem short_route_sound [DecidableEq E] (N : Numbering P) (M M' : Match P)
    (hM : Balanced P M)
    (hroute : Relation.ReflTransGen (fun M N => partnerCost P M N < n+3) M M')
    (a b : Orientation E) (ha : Extends a (claims P M)) (hb : Extends b (claims P M')) :
    Relation.ReflTransGen (Step (LegalOrientation P)) a b :=
  short_route_projects P (LegalOrientation P) (fun m hm o ho => extensions_legal P N m hm o ho)
    M M' hM hroute a b ha hb

end PmrLogGap.Subdivision
