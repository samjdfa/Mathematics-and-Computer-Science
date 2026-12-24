import Mathlib.Data.Finset.Card

namespace MMS.Rounding

variable {A C : Type*}

def atMost (k : ℕ) (r : A × ℕ) : Bool := decide (r.2 ≤ k)

private theorem filter_drop_length (l : List (A × ℕ)) (hs : l.Pairwise (fun a b => a.2 ≤ b.2))
    (d k : ℕ) : ((l.drop d).filter (atMost k)).length = (l.filter (atMost k)).length - d := by
  induction d generalizing l with
  | zero => simp
  | succ d ih =>
    cases l with
    | nil => simp
    | cons r rs =>
      obtain ⟨hr, hsr⟩ := List.pairwise_cons.mp hs
      rw [List.drop_succ_cons, ih rs hsr]
      by_cases h : r.2 ≤ k
      · simp [List.filter_cons, atMost, h]
      · have hz : rs.filter (atMost k) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro a ha
          have hle := hr a ha
          simp [atMost, show ¬ a.2 ≤ k by omega]
        simp [List.filter_cons, atMost, h, hz]

/-- Remove the agents responsible for the first D requests in rank
order. Every remaining rank prefix now fits its original supply. -/
theorem remove_prefix [DecidableEq A] (l : List (A × ℕ)) (D : ℕ)
    (hs : l.Pairwise (fun a b => a.2 ≤ b.2))
    (hprefix : ∀ k, (l.filter (atMost k)).length ≤ k + D) :
    ∃ removed : Finset A, removed.card ≤ D ∧
      ∀ k, ((l.filter fun r => decide (r.1 ∉ removed)).filter (atMost k)).length ≤ k := by
  let removed := ((l.take D).map Prod.fst).toFinset
  refine ⟨removed, ?_, ?_⟩
  · have h := List.toFinset_card_le ((l.take D).map Prod.fst)
    simpa [removed, List.length_take] using h.trans (by simp :
      ((l.take D).map Prod.fst).length ≤ D)
  · intro k
    have hnone : (l.take D).filter (fun r => decide (r.1 ∉ removed)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r hr
      have hm : r.1 ∈ removed := by
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)
      simp [hm]
    have htrim : l.filter (fun r => decide (r.1 ∉ removed)) =
        (l.drop D).filter (fun r => decide (r.1 ∉ removed)) := by
      calc
        _ = ((l.take D ++ l.drop D).filter (fun r => decide (r.1 ∉ removed))) := by
          rw [List.take_append_drop]
        _ = _ := by rw [List.filter_append, hnone, List.nil_append]
    rw [htrim]
    have hsub : List.Sublist
        (((l.drop D).filter (fun r => decide (r.1 ∉ removed))).filter (atMost k))
        ((l.drop D).filter (atMost k)) := List.filter_sublist.filter _
    have hc := hsub.length_le
    rw [filter_drop_length l hs D k] at hc
    have hp := hprefix k
    omega

/-- Fill sorted requests consecutively, starting with the next
available rank. Each pair stores the delivered rank and its request. -/
def fill (a : ℕ) : List (A × ℕ) → List (ℕ × (A × ℕ))
  | [] => []
  | r :: rs => (a+1,r) :: fill (a+1) rs

theorem fill_promises (l : List (A × ℕ)) (a : ℕ)
    (hs : l.Pairwise (fun r s => r.2 ≤ s.2))
    (hprefix : ∀ k, 0 < (l.filter (atMost k)).length → a + (l.filter (atMost k)).length ≤ k) :
    ∀ z ∈ fill a l, z.1 ≤ z.2.2 := by
  induction l generalizing a with
  | nil => simp [fill]
  | cons r rs ih =>
    obtain ⟨hr, hrs⟩ := List.pairwise_cons.mp hs
    have hcons : ∀ k, r.2 ≤ k →
        ((r :: rs).filter (atMost k)).length = (rs.filter (atMost k)).length + 1 := by
      intro k hk
      simp [List.filter_cons, atMost, hk]
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · change a + 1 ≤ r.2
      have hp := hprefix r.2 (by rw [hcons _ le_rfl]; omega)
      rw [hcons _ le_rfl] at hp
      omega
    · apply ih (a+1) hrs _ z hz
      intro k hk
      obtain ⟨r', hr'⟩ : ∃ t, t ∈ rs.filter (atMost k) :=
        List.exists_mem_of_ne_nil _ (by
          intro h
          rw [h] at hk
          exact (Nat.lt_irrefl 0) hk)
      have hr'm := List.mem_filter.mp hr'
      have hkr' : r'.2 ≤ k := of_decide_eq_true hr'm.2
      have hkr := (hr r' hr'm.1).trans hkr'
      have hp := hprefix k (by rw [hcons k hkr]; omega)
      rw [hcons k hkr] at hp
      omega

theorem fill_ranks (l : List (A × ℕ)) (a : ℕ) :
    (fill a l).map Prod.fst = List.range' (a+1) l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons r rs ih =>
    simp [fill, List.range'_succ, ih, Nat.add_comm]

/-- A forbidden set meeting each triple in a disjoint family must
have at least as many goods as there are triples. -/
theorem disjoint_family_avoids [DecidableEq C] (triples : Finset (Finset C)) (used : Finset C)
    (hp : ∀ x ∈ triples, ∀ y ∈ triples, x ≠ y → Disjoint x y)
    (hcard : used.card < triples.card) :
    ∃ t ∈ triples, Disjoint t used := by
  classical
  induction triples using Finset.induction_on generalizing used with
  | empty => simp at hcard
  | @insert b bs hb ih =>
    by_cases h : Disjoint b used
    · exact ⟨b, Finset.mem_insert_self _ _, h⟩
    · have hx : ∃ g, g ∈ b ∧ g ∈ used := by
        by_contra hn
        exact h (Finset.disjoint_left.mpr (fun x hx hy => hn ⟨x,hx,hy⟩))
      obtain ⟨g, hgb, hgu⟩ := hx
      have hcard' : (used.erase g).card < bs.card := by
        rw [Finset.card_erase_of_mem hgu]
        rw [Finset.card_insert_of_not_mem hb] at hcard
        have hpos := Finset.card_pos.mpr ⟨g,hgu⟩
        omega
      obtain ⟨c, hc, hdis⟩ := ih (used.erase g)
        (fun x hx y hy => hp x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)) hcard'
      exact ⟨c, Finset.mem_insert_of_mem hc, Finset.disjoint_left.mpr (by
        intro x hxc hxu
        by_cases he : x = g
        · subst x
          have hbc : Disjoint b c := hp b (Finset.mem_insert_self _ _) c
            (Finset.mem_insert_of_mem hc) (fun h => hb (h.symm ▸ hc))
          exact Finset.disjoint_left.mp hbc hgb hxc
        · exact Finset.disjoint_left.mp hdis hxc (Finset.mem_erase.mpr ⟨he,hxu⟩))⟩

/-- Serve the set-aside agents by disjoint triples from their own
partitions. The occupied set is threaded through the choices. -/
theorem select_disjoint_triples [DecidableEq C] (agents : List A) (n : ℕ)
    (parts : A → Finset (Finset C))
    (hcard : ∀ a ∈ agents, (parts a).card = n)
    (htriple : ∀ a ∈ agents, ∀ t ∈ parts a, t.card = 3)
    (hpair : ∀ a ∈ agents, ∀ x ∈ parts a, ∀ y ∈ parts a, x ≠ y → Disjoint x y)
    (used : Finset C) (hroom : used.card + 3*agents.length ≤ n) :
    ∃ bundles : List (A × Finset C), bundles.map Prod.fst = agents ∧
      (∀ z ∈ bundles, z.2 ∈ parts z.1 ∧ Disjoint z.2 used) ∧
      bundles.Pairwise (fun u v => Disjoint u.2 v.2) := by
  induction agents generalizing used with
  | nil => exact ⟨[],rfl,by simp,.nil⟩
  | cons a as ih =>
    have hspace : used.card < (parts a).card := by
      rw [hcard a (by simp)]
      simp only [List.length_cons] at hroom
      omega
    obtain ⟨b, hb, hbu⟩ := disjoint_family_avoids (parts a) used (hpair a (by simp)) hspace
    have hb3 := htriple a (by simp) b hb
    have hnext : (b ∪ used).card + 3*as.length ≤ n := by
      rw [Finset.card_union_of_disjoint hbu, hb3]
      simp only [List.length_cons] at hroom
      omega
    obtain ⟨bs, hbs, huse, hdis⟩ := ih
      (fun a ha => hcard a (List.mem_cons_of_mem _ ha))
      (fun a ha => htriple a (List.mem_cons_of_mem _ ha))
      (fun a ha => hpair a (List.mem_cons_of_mem _ ha)) (b ∪ used) hnext
    refine ⟨(a,b)::bs, by simp [hbs], ?_, List.pairwise_cons.mpr ⟨?_,hdis⟩⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hb,hbu⟩
      · exact ⟨(huse z hz).1, (huse z hz).2.mono_right Finset.subset_union_right⟩
    · intro z hz
      exact ((huse z hz).2.mono_right Finset.subset_union_left).symm

end MMS.Rounding
