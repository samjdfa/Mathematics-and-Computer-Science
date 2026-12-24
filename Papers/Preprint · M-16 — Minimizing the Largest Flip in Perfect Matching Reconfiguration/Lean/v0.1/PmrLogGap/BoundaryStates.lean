import PmrLogGap.BoundaryMass

open scoped BigOperators

namespace PmrLogGap.Boundary

variable {E : Type*} [DecidableEq E] [Fintype E]

/-- Indexed by the final block of the prefix. An edge is present
at a cut only while exactly one of its endpoint blocks has passed. -/
structure CrossingTrace (lo hi : E → ℕ) where
  atCut : ℕ → Finset E
  valid : ∀ k e, e ∈ atCut k → lo e ≤ k ∧ k < hi e
  persistent : ∀ k e, lo e ≤ k → k+1 < hi e →
    (e ∈ atCut k ↔ e ∈ atCut (k+1))

namespace CrossingTrace

variable {lo hi : E → ℕ}

theorem between (P : CrossingTrace lo hi) {e : E} {a b : ℕ}
    (ha : lo e ≤ a) (hab : a ≤ b) (hb : b < hi e) :
    e ∈ P.atCut a ↔ e ∈ P.atCut b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    exact (ih (by omega)).trans (P.persistent b e (ha.trans hab) hb)

theorem cut_iff_first (P : CrossingTrace lo hi) {e : E} {k : ℕ} :
    e ∈ P.atCut k ↔ lo e ≤ k ∧ k < hi e ∧ e ∈ P.atCut (lo e) := by
  constructor
  · intro h
    obtain ⟨hl,hr⟩ := P.valid k e h
    exact ⟨hl,hr,(P.between le_rfl hl hr).mpr h⟩
  · rintro ⟨hl,hr,h⟩
    exact (P.between le_rfl hl hr).mp h

noncomputable def chosen (P : CrossingTrace lo hi) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => e ∈ P.atCut (lo e))

theorem crosses_from_chosen (P : CrossingTrace lo hi) {e : E} {k : ℕ} :
    e ∈ P.atCut k ↔ lo e ≤ k ∧ k < hi e ∧ e ∈ P.chosen := by
  rw [cut_iff_first]
  simp [chosen]

def prior (P : CrossingTrace lo hi) : ℕ → Finset E
  | 0 => ∅
  | k+1 => P.atCut k

def firstMismatch (P Q : CrossingTrace lo hi) (k : ℕ) : Finset E :=
  Q.atCut k \ P.atCut k \ Q.prior k

/-- An inter-block disagreement is charged at the first cut of
its second-matching edge. Persistence decides its status in the
first matching at that same cut. -/
theorem mem_firstMismatch (P Q : CrossingTrace lo hi) (k : ℕ) (e : E) :
    e ∈ firstMismatch P Q k ↔ e ∈ Q.chosen \ P.chosen ∧ lo e = k := by
  simp only [firstMismatch,Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hQ,hP⟩,hPrev⟩
    obtain ⟨hl,hr,he⟩ := Q.crosses_from_chosen.mp hQ
    have hn : e ∉ P.chosen := fun h => hP (P.crosses_from_chosen.mpr ⟨hl,hr,h⟩)
    refine ⟨⟨he,hn⟩,?_⟩
    cases k with
    | zero => omega
    | succ k =>
      by_contra hk
      have hPrev' : e ∈ Q.atCut k :=
        Q.crosses_from_chosen.mpr ⟨by omega,by omega,he⟩
      exact hPrev hPrev'
  · rintro ⟨⟨hQ,hP⟩,rfl⟩
    have hFirst : e ∈ Q.atCut (lo e) := (Finset.mem_filter.mp hQ).2
    refine ⟨⟨hFirst,fun h => hP (P.crosses_from_chosen.mp h).2.2⟩,?_⟩
    generalize hk : lo e = k
    cases k with
    | zero => simp [prior]
    | succ j =>
      intro h
      have H := (Q.valid _ _ h).1
      omega

/-- The accumulated transition charge is exactly the directional
difference of the reconstructed crossing edge sets. -/
theorem mismatch_sum (P Q : CrossingTrace lo hi) (m : ℕ)
    (h : ∀ e, hi e ≤ m) :
    (∑ k ∈ Finset.range m, (firstMismatch P Q k).card) = (Q.chosen \ P.chosen).card := by
  classical
  let S := Q.chosen \ P.chosen
  have he (k : ℕ) : firstMismatch P Q k = S.filter (fun e => lo e = k) := by
    ext e
    simp only [mem_firstMismatch,Finset.mem_filter,S]
  simp only [he,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e he => ?_)
  have hFirst : e ∈ Q.atCut (lo e) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
  have hlt : lo e < m := (Q.valid _ _ hFirst).2.trans_le (h e)
  rw [Finset.sum_eq_single (lo e)]
  · simp
  · exact fun k _ hk => if_neg hk.symm
  · exact fun hn => (hn (Finset.mem_range.mpr hlt)).elim

end CrossingTrace

/-- A table path retains an actual witness for every transition.
The middle state is the one stored at the cut between the two
blocks. -/
inductive TablePath {S : Type*} (legal : ℕ → S → S → ℕ → Prop) (start : S) :
    ℕ → S → ℕ → Prop
  | empty : TablePath legal start 0 start 0
  | extend {i p q a b} : TablePath legal start i p a → legal i p q b →
      TablePath legal start (i+1) q (a+b)

noncomputable def bestEntry {S : Type*} (legal : ℕ → S → S → ℕ → Prop)
    (start : S) (i : ℕ) (q : S) : Option ℕ := by
  classical
  exact if h : ∃ n, TablePath legal start i q n then some (Nat.find h) else none

theorem bestEntry_witness {S : Type*} (legal : ℕ → S → S → ℕ → Prop)
    (start : S) (i : ℕ) (q : S) (a : ℕ) :
    bestEntry legal start i q = some a ↔
      TablePath legal start i q a ∧ ∀ b, TablePath legal start i q b → a ≤ b := by
  classical
  unfold bestEntry
  split
  next h =>
    simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨Nat.find_spec h,fun _ hb => Nat.find_min' h hb⟩
    · rintro ⟨ha,hmin⟩
      exact Nat.le_antisymm (Nat.find_min' h ha) (hmin _ (Nat.find_spec h))
  next hn =>
    simp only [Option.none_eq_some,false_iff,not_and]
    exact fun h => (hn ⟨a,h⟩).elim

/-- A finite entry at cut i+1 is the minimum predecessor cost
plus a witnessed local transition cost. -/
theorem bestEntry_step {S : Type*} (legal : ℕ → S → S → ℕ → Prop)
    (start : S) (i : ℕ) (q : S) (v : ℕ) :
    bestEntry legal start (i+1) q = some v ↔
      (∃ p a b, bestEntry legal start i p = some a ∧ legal i p q b ∧ v = a+b) ∧
      ∀ p a b, bestEntry legal start i p = some a → legal i p q b → v ≤ a+b := by
  classical
  rw [bestEntry_witness]
  constructor
  · rintro ⟨h,hmin⟩
    constructor
    · cases h with
      | @extend _ p _ a b old step =>
        let H : ∃ c, TablePath legal start i p c := ⟨a,old⟩
        let c := Nat.find H
        have hc := Nat.find_spec H
        have hBest := (bestEntry_witness legal start i p c).mpr ⟨hc,fun _ hb => Nat.find_min' H hb⟩
        have hle := Nat.find_min' H old
        have hBack := hmin (c+b) (.extend hc step)
        exact ⟨p,c,b,hBest,step,by omega⟩
    · intro p a b hp hstep
      exact hmin _ (.extend ((bestEntry_witness legal start i p a).mp hp).1 hstep)
  · rintro ⟨⟨p,a,b,hp,hstep,rfl⟩,hmin⟩
    refine ⟨.extend ((bestEntry_witness legal start i p a).mp hp).1 hstep,?_⟩
    intro w hw
    cases hw with
    | @extend _ p' _ a' b' old step =>
      let H : ∃ c, TablePath legal start i p' c := ⟨a',old⟩
      let c := Nat.find H
      have hc := (bestEntry_witness legal start i p' c).mpr
        ⟨Nat.find_spec H,fun _ hb => Nat.find_min' H hb⟩
      exact (hmin p' c b' hc step).trans (Nat.add_le_add_right (Nat.find_min' H old) b')

end PmrLogGap.Boundary
