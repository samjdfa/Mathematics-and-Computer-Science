import Saf.Cover

namespace Saf

variable {V E G : Type*} [Group G]

def Reduced (D : GainDigraph V E G) (A : Set E) : Prop :=
  ∀ e ∈ A, ¬ BalancedShortcut D A e

def core (D : GainDigraph V E G) (A : Set E) : Set E :=
  {e | e ∈ A ∧ ¬ BalancedShortcut D A e}

private theorem GainWalk.one {D : GainDigraph V E G} {A : Set E} {e : E} (he : e ∈ A) :
    GainWalk D A (D.tail e) (D.head e) (D.gain e) 1 := by
  simpa only [mul_one] using GainWalk.cons e he (GainWalk.nil (D := D) (A := A) (D.head e))

private theorem GainWalk.append {D : GainDigraph V E G} {A : Set E} {x y z : V}
    {g h : G} {n m : ℕ} (p : GainWalk D A x y g n) (q : GainWalk D A y z h m) :
    GainWalk D A x z (g*h) (n+m) := by
  revert z h m
  induction p with
  | nil =>
    intro z h m q
    simpa only [one_mul, Nat.zero_add] using q
  | @cons e y g n he p ih =>
    intro z h m q
    simpa only [mul_assoc, Nat.succ_add] using GainWalk.cons e he (ih z h m q)

private theorem GainWalk.mono {D : GainDigraph V E G} {A B : Set E} {x y : V}
    {g : G} {n : ℕ} (p : GainWalk D A x y g n) (hAB : A ⊆ B) : GainWalk D B x y g n := by
  induction p with
  | nil x => exact .nil x
  | @cons e y g n he p ih => exact .cons e (hAB he) ih

theorem GainWalk.rank_bounds {D : GainDigraph V E G} {A : Set E} {x y : V}
    {g : G} {n : ℕ} (p : GainWalk D A x y g n) (rank : V → ℕ)
    (hr : ∀ e, rank (D.tail e) < rank (D.head e)) :
    rank x ≤ rank y ∧ (0 < n → rank x < rank y) := by
  induction p with
  | nil => exact ⟨le_rfl, by omega⟩
  | @cons e y g n he p ih =>
    have h := (hr e).trans_le ih.1
    exact ⟨h.le,fun _ => h⟩

private theorem GainWalk.replace_bounded {D : GainDigraph V E G} {A B : Set E}
    {x y : V} {g : G} {n : ℕ} (p : GainWalk D A x y g n) (rank : V → ℕ)
    (hr : ∀ e, rank (D.tail e) < rank (D.head e))
    (hf : ∀ e ∈ A, rank (D.head e) - rank (D.tail e) ≤ rank y - rank x →
      ∃ m, 0 < m ∧ GainWalk D B (D.tail e) (D.head e) (D.gain e) m) :
    ∃ m, n ≤ m ∧ GainWalk D B x y g m := by
  induction p with
  | nil x => exact ⟨0, le_rfl, .nil x⟩
  | @cons e y g n he p ih =>
    have hb := (p.rank_bounds rank hr).1
    have hc := hr e
    obtain ⟨a, ha, pa⟩ := hf e he (by omega)
    obtain ⟨b, hb', pb⟩ := ih (fun f hf' hgap => hf f hf' (by omega))
    exact ⟨a+b, by omega, pa.append pb⟩

theorem core_reduced (D : GainDigraph V E G) (A : Set E) : Reduced D (core D A) := by
  intro e he
  rintro ⟨n, hn, p⟩
  exact he.2 ⟨n, hn, p.mono (fun _ hf => hf.1)⟩

/-- Eliminate shortcuts by induction on the difference of the endpoint
ranks. Every constituent edge of a bypass has a smaller difference. -/
theorem core_generates (D : GainDigraph V E G) (A : Set E) (rank : V → ℕ)
    (hr : ∀ e, rank (D.tail e) < rank (D.head e)) (e : E) (he : e ∈ A) :
    ∃ n, 0 < n ∧ GainWalk D (core D A) (D.tail e) (D.head e) (D.gain e) n := by
  classical
  have H (k : ℕ) : ∀ e ∈ A, rank (D.head e) - rank (D.tail e) = k →
      ∃ n, 0 < n ∧ GainWalk D (core D A) (D.tail e) (D.head e) (D.gain e) n := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro e he hk
      by_cases hs : BalancedShortcut D A e
      · obtain ⟨n, hn, p⟩ := hs
        have hreplace {x y g n} (p : GainWalk D A x y g n) (hlong : 2 ≤ n) :
            ∃ m, 0 < m ∧ GainWalk D (core D A) x y g m ∨
              rank y - rank x ≠ k := by
          cases p with
          | nil => omega
          | @cons f y g n hf rest =>
            by_cases hdiff : rank y - rank (D.tail f) = k
            · have hf' := hr f
              have hr' := (rest.rank_bounds rank hr).2 (by omega)
              obtain ⟨a, ha, pa⟩ := ih _ (by omega) f hf rfl
              obtain ⟨b, hb, pb⟩ := rest.replace_bounded rank hr (fun j hj hgap =>
                ih _ (by omega) j hj rfl)
              exact ⟨a+b, Or.inl ⟨by omega, pa.append pb⟩⟩
            · exact ⟨0, Or.inr hdiff⟩
        obtain ⟨m, hm | hm⟩ := hreplace p hn
        · exact ⟨m, hm⟩
        · exact (hm hk).elim
      · exact ⟨1, by decide, GainWalk.one ⟨he,hs⟩⟩
  exact H _ e he rfl

/-- Any set of arcs implied by another arc set has its lifted order
contained in the latter order. -/
theorem lifted_order_le (D : GainDigraph V E G) {A B : Set E}
    (h : ∀ e ∈ A, ∃ n, 0 < n ∧ GainWalk D B (D.tail e) (D.head e) (D.gain e) n)
    (rank : V → ℕ) (hr : ∀ e, rank (D.tail e) < rank (D.head e))
    {x y : V × G} (p : LiftLess D A x y) : LiftLess D B x y := by
  obtain ⟨n, hn, pn⟩ := p
  obtain ⟨g, pg, hg⟩ := LiftArc.project pn
  obtain ⟨m, hm, pm⟩ := pg.replace_bounded rank hr (fun e he _ => h e he)
  have pl := pm.lift y.2
  exact ⟨m, hn.trans_le hm, by simpa only [← hg, Prod.eta] using pl⟩

theorem core_order (D : GainDigraph V E G) (A : Set E) (rank : V → ℕ)
    (hr : ∀ e, rank (D.tail e) < rank (D.head e)) (x y : V × G) :
    LiftLess D (core D A) x y ↔ LiftLess D A x y :=
  ⟨lifted_order_le D (fun _ he => ⟨1, by decide, GainWalk.one he.1⟩) rank hr,
    lifted_order_le D (core_generates D A rank hr) rank hr⟩

private theorem GainWalk.single_edge {D : GainDigraph V E G} {A : Set E} {x y : V} {g : G}
    (p : GainWalk D A x y g 1) :
    ∃ e ∈ A, D.tail e = x ∧ D.head e = y ∧ D.gain e = g := by
  cases p with
  | @cons e y g n he p =>
    cases p with
    | nil => exact ⟨e, he, rfl, rfl, (mul_one _).symm⟩

/-- For a simple acyclic gain digraph the arc sets giving the same
labelled lifted order are exactly the sets between the cover arcs and
their closure by balanced shortcuts. -/
theorem closure_by_paths (D : GainDigraph V E G) (A A' : Set E) (rank : V → ℕ)
    (hr : ∀ e, rank (D.tail e) < rank (D.head e))
    (hsimple : ∀ e f, D.tail e = D.tail f → D.head e = D.head f → e = f) :
    (∀ x y, LiftLess D A x y ↔ LiftLess D A' x y) ↔
      core D A ⊆ A' ∧ A' ⊆ core D A ∪ {e | BalancedShortcut D (core D A) e} := by
  have one_iff (B : Set E) (e : E)
      (p : GainWalk D B (D.tail e) (D.head e) (D.gain e) 1) : e ∈ B := by
    obtain ⟨f, hf, htail, hhead, _⟩ := p.single_edge
    simpa only [hsimple f e htail hhead] using hf
  have liftE (B : Set E) (e : E) (he : e ∈ B) :
      LiftLess D B (D.tail e, D.gain e*1) (D.head e,1) :=
    ⟨1, by decide, (GainWalk.one he).lift 1⟩
  constructor
  · intro h
    constructor
    · intro e he
      obtain ⟨n, hn, pn⟩ := (h _ _).mp (liftE A e he.1)
      by_cases h1 : n = 1
      · exact one_iff A' e (lifted_walk_iff.mp (h1 ▸ pn))
      · have cover := (lift_cover_iff_no_shortcut D A e he.1 1).mpr he.2
        obtain ⟨y, m, hm, hp, hq⟩ := pn.split_positive (by omega)
        exact (cover.2 ⟨y, (h _ _).mpr ⟨1, by decide, hp⟩, (h _ _).mpr ⟨m, hm, hq⟩⟩).elim
    · intro e he
      obtain ⟨n, hn, pn⟩ :=
        (core_order D A rank hr _ _).mpr ((h _ _).mpr (liftE A' e he))
      have pg := lifted_walk_iff.mp pn
      by_cases h1 : n = 1
      · exact Or.inl (one_iff _ _ (h1 ▸ pg))
      · exact Or.inr ⟨n, by omega, pg⟩
  · rintro ⟨hB, hA'⟩ x y
    refine (core_order D A rank hr x y).symm.trans ⟨?_, ?_⟩
    · exact lifted_order_le D (fun e he => ⟨1, by decide, GainWalk.one (hB he)⟩) rank hr
    · apply lifted_order_le D _ rank hr
      intro e he
      rcases hA' he with heB | ⟨n,hn,p⟩
      · exact ⟨1, by decide, GainWalk.one heB⟩
      · exact ⟨n, by omega, p⟩

/-- The selected arcs impose the same level equalities after
shortcut elimination, even before imposing monotonicity on all arcs. -/
theorem core_tied_levels {L : Type*} (D : GainDigraph V E G) (A : Set E)
    (rank : V → ℕ) (hr : ∀ e, rank (D.tail e) < rank (D.head e)) (f : V → L) :
    (∀ e ∈ core D A, f (D.tail e) = f (D.head e)) ↔
      ∀ e ∈ A, f (D.tail e) = f (D.head e) := by
  refine ⟨?_, fun h e he => h e he.1⟩
  intro h e he
  obtain ⟨n, _, p⟩ := core_generates D A rank hr e he
  have invariant {x y g n} (p : GainWalk D (core D A) x y g n) : f x = f y := by
    induction p with
    | nil => rfl
    | @cons e y g n he p ih => exact (h e he).trans ih
  exact invariant p

end Saf
