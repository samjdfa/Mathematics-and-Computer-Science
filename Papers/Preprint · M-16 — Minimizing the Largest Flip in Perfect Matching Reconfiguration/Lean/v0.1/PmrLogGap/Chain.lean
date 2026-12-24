import Mathlib

open scoped BigOperators

namespace PmrLogGap.Chain

/-- At each terminal, none denotes the rung and the two Boolean values
denote the owners on the left and right of the link. A rung takes both
terminals at once. -/
structure Owners where
  black : Option Bool
  white : Option Bool
  rung : black = none ↔ white = none

def charge (p : Owners) (side : Bool) : ℤ :=
  (if p.black = some side then 1 else 0) - (if p.white = some side then 1 else 0)

def Split (p : Owners) : Prop := p.black ≠ p.white

/-- Charges at the two ends of a link cancel, whether owned or on a rung. -/
theorem charge_opposite (p : Owners) : charge p true = -charge p false := by
  obtain ⟨b,w,hr⟩ := p
  cases b with
  | none =>
    have hw := hr.mp rfl
    simp [charge, hw]
  | some b =>
    cases w with
    | none => have hf := hr.mpr rfl; contradiction
    | some w => cases b <;> cases w <;> norm_num [charge, Split]

theorem split_iff_charge (p : Owners) : Split p ↔ charge p false ≠ 0 := by
  obtain ⟨b,w,hr⟩ := p
  cases b with
  | none =>
    have hw := hr.mp rfl
    simp [Split, charge, hw]
  | some b =>
    cases w with
    | none => have hf := hr.mpr rfl; contradiction
    | some w => cases b <;> cases w <;> norm_num [charge, Split]

/-- A relay has one link on either side. Its two incidence charges
sum to zero, so the charges measured from the left coincide. -/
theorem relay_charge (p q : Owners) (h : charge p true + charge q false = 0) :
    charge p false = charge q false := by
  rw [charge_opposite] at h
  omega

/-- If any link in a chain is split then every link in that chain is split. -/
theorem split_propagates (L : ℕ) (p : ℕ → Owners)
    (relay : ∀ i, i+1 < L → charge (p i) true + charge (p (i+1)) false = 0)
    {j : ℕ} (hj : j < L) (hs : Split (p j)) :
    ∀ i < L, Split (p i) := by
  have hc : ∀ i < L, charge (p i) false = charge (p 0) false := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      exact (relay_charge (p i) (p (i+1)) (relay i hi)).symm.trans (ih (by omega))
  intro i hi
  rw [split_iff_charge, hc i hi, ← hc j hj]
  exact (split_iff_charge _).mp hs

/-- At an original site a nonzero incidence requires a second nonzero
incidence to balance it. Applied to source edges, distinct incidences
belong to distinct chains because the source graph is loopless. -/
theorem another_charged_chain {E : Type*} (incident : Finset E) (q : E → ℤ)
    (hzero : (∑ e ∈ incident, q e) = 0) {e : E}
    (he : e ∈ incident) (hqe : q e ≠ 0) :
    ∃ f ∈ incident, f ≠ e ∧ q f ≠ 0 := by
  classical
  by_contra h
  have hz : ∀ f ∈ incident, f ≠ e → q f = 0 := by
    intro f hf hfe
    by_contra hqf
    exact h ⟨f, hf, hfe, hqf⟩
  have hm := Finset.sum_eq_single e hz (fun he' => (he' he).elim)
  exact hqe (hm.symm.trans hzero)

/-- Comparing a balanced link with a split link changes at least one
terminal's owner, so at least one of its matching partners changes. -/
theorem owner_changed {p q : Owners} (hp : ¬ Split p) (hq : Split q) :
    p.black ≠ q.black ∨ p.white ≠ q.white := by
  by_contra h
  push_neg at h
  have hp' : p.black = p.white := by simpa [Split] using hp
  exact hq (h.1.symm.trans (hp'.trans h.2))

/-- If all links in a set of chains become split, the number of changed
terminal partners is at least the number of links in those chains. -/
theorem changed_terminal_count {E : Type*} [DecidableEq E] (L : ℕ)
    (chains : Finset E) (old new : E → ℕ → Owners)
    (changed : Finset (E × Fin L × Bool))
    (hbal : ∀ e ∈ chains, ∀ i : Fin L, ¬ Split (old e i.val))
    (hsplit : ∀ e ∈ chains, ∀ i : Fin L, Split (new e i.val))
    (hblack : ∀ e (i : Fin L), (old e i.val).black ≠ (new e i.val).black → (e,i,false) ∈ changed)
    (hwhite : ∀ e (i : Fin L), (old e i.val).white ≠ (new e i.val).white → (e,i,true) ∈ changed) :
    chains.card * L ≤ changed.card := by
  let forgetColor (x : E × Fin L × Bool) : E × Fin L := (x.1,x.2.1)
  have hsub : chains.product (Finset.univ : Finset (Fin L)) ⊆ changed.image forgetColor := by
    rintro ⟨e,i⟩ hi
    have he := (Finset.mem_product.mp hi).1
    rcases owner_changed (hbal e he i) (hsplit e he i) with hb | hw
    · exact Finset.mem_image.mpr ⟨(e,i,false), hblack e i hb, rfl⟩
    · exact Finset.mem_image.mpr ⟨(e,i,true), hwhite e i hw, rfl⟩
  calc
    chains.card * L = (chains.product (Finset.univ : Finset (Fin L))).card := by simp
    _ ≤ (changed.image forgetColor).card := Finset.card_le_card hsub
    _ ≤ changed.card := Finset.card_image_le

/-- Two distinct split chains force a flip to pay at least L. The
budget on changed terminals follows from a flip of cost h changing
exactly 2h vertex partners, including any partners at interiors. -/
theorem two_split_chains_cost {E : Type*} [DecidableEq E] (L h : ℕ)
    (e f : E) (hef : e ≠ f) (old new : E → ℕ → Owners)
    (changed : Finset (E × Fin L × Bool)) (hbudget : changed.card ≤ 2*h)
    (hbal : ∀ a ∈ ({e,f} : Finset E), ∀ i : Fin L, ¬ Split (old a i.val))
    (hsplit : ∀ a ∈ ({e,f} : Finset E), ∀ i : Fin L, Split (new a i.val))
    (hblack : ∀ a (i : Fin L), (old a i.val).black ≠ (new a i.val).black → (a,i,false) ∈ changed)
    (hwhite : ∀ a (i : Fin L), (old a i.val).white ≠ (new a i.val).white → (a,i,true) ∈ changed) :
    L ≤ h := by
  have hb := changed_terminal_count L {e,f} old new changed hbal hsplit hblack hwhite
  have hcard : ({e,f} : Finset E).card = 2 := by simp [hef]
  rw [hcard] at hb
  omega

end PmrLogGap.Chain
