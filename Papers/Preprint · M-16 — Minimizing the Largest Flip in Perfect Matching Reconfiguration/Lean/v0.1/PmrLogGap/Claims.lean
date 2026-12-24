import PmrLogGap.SiteGraph

open scoped BigOperators

namespace PmrLogGap.Chain

/-- In a balanced matching the two terminals of each link have the
same optional owner. A relay must own at least one of its pairs. -/
def CoveredRelays (L : ℕ) (owner : ℕ → Option Bool) : Prop :=
  ∀ i, i+1 < L → owner i = some true ∨ owner (i+1) = some false

theorem left_claim_forces {L : ℕ} {owner : ℕ → Option Bool}
    (hc : CoveredRelays L owner) (h : owner 0 = some false) :
    ∀ i < L, owner i = some false := by
  intro i
  induction i with
  | zero => exact fun _ => h
  | succ i ih =>
    intro hi
    rcases hc i hi with hold | hnext
    · rw [ih (by omega)] at hold
      contradiction
    · exact hnext

theorem right_claim_forces {L : ℕ} {owner : ℕ → Option Bool}
    (hc : CoveredRelays L owner) (h : owner (L-1) = some true) :
    ∀ i < L, owner i = some true := by
  have aux (k : ℕ) : ∀ i < L, L-1-i = k → owner i = some true := by
    induction k with
    | zero =>
      intro i hi hk
      have he : i = L-1 := by omega
      simpa only [he] using h
    | succ k ih =>
      intro i hi hk
      have hnext : owner (i+1) = some true := ih (i+1) (by omega) (by omega)
      rcases hc i (by omega) with hl | hr
      · exact hl
      · rw [hnext] at hr
        contradiction
  exact fun i hi => aux _ i hi rfl

theorem no_opposite_claims {L : ℕ} (hL : 0 < L) {owner : ℕ → Option Bool}
    (hc : CoveredRelays L owner) (hl : owner 0 = some false) :
    owner (L-1) ≠ some true := by
  rw [left_claim_forces hc hl (L-1) (by omega)]
  decide

/-- Passing from a left claim to a right claim changes both partners on
all links. The two shore counts sum to at least twice the chain length. -/
theorem opposite_claim_cost (L h : ℕ) (p q : ℕ → Owners)
    (hbp : ∀ i < L, ¬ Split (p i)) (hbq : ∀ i < L, ¬ Split (q i))
    (hcp : CoveredRelays L (fun i => (p i).black))
    (hcq : CoveredRelays L (fun i => (q i).black))
    (hp : (p 0).black = some false) (hq : (q (L-1)).black = some true)
    (changed : Finset (Fin L × Bool)) (hbudget : changed.card ≤ 2*h)
    (hblack : ∀ i : Fin L, (p i.val).black ≠ (q i.val).black → (i,false) ∈ changed)
    (hwhite : ∀ i : Fin L, (p i.val).white ≠ (q i.val).white → (i,true) ∈ changed) : L ≤ h := by
  have heq : changed = Finset.univ := by
    apply Finset.eq_univ_of_forall
    rintro ⟨i,b⟩
    have h₁ := left_claim_forces hcp hp i.val i.isLt
    have h₂ := right_claim_forces hcq hq i.val i.isLt
    have hd : (p i.val).black ≠ (q i.val).black := by rw [h₁,h₂]; decide
    have hpd : (p i.val).black = (p i.val).white := by simpa [Split] using hbp i.val i.isLt
    have hqd : (q i.val).black = (q i.val).white := by simpa [Split] using hbq i.val i.isLt
    cases b with
    | false => exact hblack i hd
    | true => exact hwhite i (by simpa only [← hpd, ← hqd] using hd)
  have hcard : changed.card = L*2 := by rw [heq]; simp
  omega

end PmrLogGap.Chain

namespace PmrLogGap.SiteGraph

variable {J S : Type*} {T : Graph J S}

/-- A private interior must be matched to an owned terminal whenever
the site has no edge between its two interiors. -/
theorem site_owns_terminal (M : Matching T)
    (hinterior : ∀ s, ¬ T.localEdge s (Sum.inr s) (Sum.inr s)) (s : S) :
    ∃ j, T.incident s j ∧ whiteOwner M j = some s := by
  have ho := M.owner_black_interior s
  have hl := M.owner_local ho
  cases hy : M.partner (Sum.inr s) with
  | inl j =>
    have hj := (T.local_at s _ _ hl).2
    rw [hy] at hj
    refine ⟨j, hj, ?_⟩
    have he : M.partner.symm (Sum.inl j) = Sum.inr s := by rw [← hy, Equiv.symm_apply_apply]
    simpa only [whiteOwner, he] using ho
  | inr t =>
    have ht := (T.local_at s _ _ hl).2
    rw [hy] at ht hl
    exact (hinterior s (by simpa only [show t = s from ht] using hl)).elim

/-- In a balanced matching a relay owns one of its adjacent pairs. -/
theorem matching_covers_relay (B : Ends T) (M : Matching T) (i j : J)
    (hinterior : ∀ s, ¬ T.localEdge s (Sum.inr s) (Sum.inr s))
    (hs : B.right i = B.left j)
    (honly : ∀ k, T.incident (B.right i) k → k = i ∨ k = j)
    (hi : ¬ Chain.Split (linkOwners B M i)) (hj : ¬ Chain.Split (linkOwners B M j)) :
    (linkOwners B M i).black = some true ∨ (linkOwners B M j).black = some false := by
  obtain ⟨k, hk, ho⟩ := site_owns_terminal M hinterior (B.right i)
  rcases honly k hk with rfl | rfl
  · have he : (linkOwners B M i).black = (linkOwners B M i).white := by simpa [Chain.Split] using hi
    left
    rw [he]
    change endOwner B i (whiteOwner M i) = some true
    exact (color_right B i _).mpr ho
  · have he : (linkOwners B M j).black = (linkOwners B M j).white := by simpa [Chain.Split] using hj
    right
    rw [he]
    change endOwner B j (whiteOwner M j) = some false
    rw [hs] at ho
    apply (color_left B j _ ?_).mpr ho
    intro s h
    have hm := (T.local_at s _ _ (M.owner_local h)).2
    simpa using hm

end PmrLogGap.SiteGraph

namespace PmrLogGap.Projection

variable {E : Type*}

abbrev Orientation (E : Type*) := E → Bool
abbrev Partial (E : Type*) := E → Option Bool

def Extends (o : Orientation E) (p : Partial E) : Prop :=
  ∀ e b, p e = some b → o e = b

def Compatible (p q : Partial E) : Prop :=
  ∀ e b c, p e = some b → q e = some c → b = c

def Step (legal : Orientation E → Prop) (a b : Orientation E) : Prop :=
  legal a ∧ legal b ∧ ∃ e, a e ≠ b e ∧ ∀ f, f ≠ e → a f = b f

theorem common_extension (p q : Partial E) (h : Compatible p q) :
    ∃ o : Orientation E, Extends o p ∧ Extends o q := by
  let o : Orientation E := fun e => (p e |>.orElse (fun _ => q e)).getD false
  refine ⟨o, ?_, ?_⟩
  · intro e b hb
    simp [o, hb]
  · intro e c hc
    cases hb : p e with
    | none => simp [o, hb, hc]
    | some b => simp [o, hb, h e b c hb hc]

/-- Free source edges can be reoriented one at a time. The legality
of every extension keeps all of these intermediate orientations legal. -/
theorem extensions_connected [Fintype E] [DecidableEq E] (p : Partial E)
    (legal : Orientation E → Prop) (hl : ∀ a, Extends a p → legal a)
    (a b : Orientation E) (ha : Extends a p) (hb : Extends b p) :
    Relation.ReflTransGen (Step legal) a b := by
  classical
  have H (s : Finset E) (a : Orientation E) (ha : Extends a p)
      (he : ∀ e, e ∉ s → a e = b e) : Relation.ReflTransGen (Step legal) a b := by
    induction s using Finset.induction_on generalizing a with
    | empty =>
      have h : a = b := funext (fun e => he e (by simp))
      subst a
      exact .refl
    | @insert e s heS ih =>
      let a' := Function.update a e (b e)
      have ha' : Extends a' p := by
        intro f bit hf
        by_cases hfe : f = e
        · subst f
          simp [a', hb e bit hf]
        · simp [a', hfe, ha f bit hf]
      have he' : ∀ f, f ∉ s → a' f = b f := by
        intro f hf
        by_cases hfe : f = e
        · subst f
          simp [a']
        · simp [a', hfe, he f (by simpa [hfe] using hf)]
      have ht := ih a' ha' he'
      by_cases h : a e = b e
      · have hsame : a' = a := by
          funext f
          by_cases hfe : f = e
          · subst f
            simp [a', h]
          · simp [a', hfe]
        simpa only [hsame] using ht
      · refine (Relation.ReflTransGen.single ?_).trans ht
        exact ⟨hl a ha, hl a' ha', e, by simpa [a'] using h, fun f hf => by simp [a', hf]⟩
  exact H Finset.univ a ha (by simp)

/-- A compatible pair of partial orientations has all of its legal
extensions in the same source component. -/
theorem compatible_extensions_connected [Fintype E] [DecidableEq E]
    (p q : Partial E) (legal : Orientation E → Prop) (h : Compatible p q)
    (hp : ∀ a, Extends a p → legal a) (hq : ∀ a, Extends a q → legal a)
    (a b : Orientation E) (ha : Extends a p) (hb : Extends b q) :
    Relation.ReflTransGen (Step legal) a b := by
  obtain ⟨o, ho, ho'⟩ := common_extension p q h
  exact (extensions_connected p legal hp a o ha ho).trans
    (extensions_connected q legal hq o b ho' hb)

end PmrLogGap.Projection
