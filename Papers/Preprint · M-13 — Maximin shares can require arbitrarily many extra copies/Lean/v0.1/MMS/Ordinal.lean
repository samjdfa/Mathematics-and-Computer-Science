import MMS.Paper
import MMS.Discard

namespace MMS.Paper

theorem extra_prefix_le (m : ℕ) (xs ys : Bundle)
    (hx : ∀ g ∈ xs, g < m) :
    extra m (xs ++ ys) ≤ extra m ys + xs.length := by
  induction xs with
  | nil => simp
  | cons g xs ih =>
    rw [List.cons_append, extra_cons _ _ _ (hx g (by simp)), List.length_cons]
    have ht := ih (fun x hx' => hx x (List.mem_cons_of_mem _ hx'))
    split <;> omega

private theorem extra_perm {m : ℕ} {xs ys : Bundle} (h : List.Perm xs ys) :
    extra m xs = extra m ys := by
  simp only [extra, h.count_eq]

theorem extra_of_nodup (m : ℕ) (xs : Bundle) (hn : xs.Nodup)
    (hx : ∀ x ∈ xs, x < m) : extra m xs = 0 := by
  induction xs with
  | nil => exact extra_nil m
  | cons x xs ih =>
    obtain ⟨hnot, ht⟩ := List.nodup_cons.mp hn
    rw [extra_cons _ _ _ (hx x (by simp)), if_neg hnot,
      ih ht (fun y hy => hx y (List.mem_cons_of_mem _ hy)), Nat.zero_add]

theorem valid_of_nodup (m : ℕ) (b : Bundle) (hn : b.Nodup)
    (hr : ∀ g ∈ b, g < m) : validBundle m b = true := by
  induction b with
  | nil => rfl
  | cons g b ih =>
    obtain ⟨hg, hb⟩ := List.nodup_cons.mp hn
    have hlt : g < m := hr g (by simp)
    simp [validBundle, hlt, hg, ih hb (fun x hx => hr x (List.mem_cons_of_mem _ hx))]

private theorem Profile.valid_triple {r : ℕ} {ε : ℝ} {v : Utility}
    (hv : Profile r ε v) (hr : 0 < r) :
    ∃ b : Bundle, b.length = 3 ∧ validBundle (3*r) b = true ∧ total v b = 1 := by
  obtain ⟨p, hp, hall⟩ := hv.2.1
  cases p with
  | nil => have := hp.1; simp at this; omega
  | cons b p =>
    obtain ⟨hlen, hval⟩ := hall b (by simp)
    have hperm := hp.2
    have hn : (b ++ flatten p).Nodup := hperm.nodup_iff.mpr List.nodup_range
    refine ⟨b, hlen, valid_of_nodup _ b ((List.sublist_append_left b _).nodup hn) ?_, hval⟩
    intro g hg
    exact List.mem_range.mp (hperm.mem_iff.mp (List.mem_append_left _ hg))

private theorem flatten_repeated_triple (b : Bundle) (hb : b.length = 3) (k : ℕ) :
    (flatten (List.replicate k b)).length = 3*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, flatten, List.length_append, hb, ih]; omega

/-- Fill the missing places in both groups using a triple from each group's exact partition. -/
theorem complete_groups {r : ℕ} {ε : ℝ} {v w : Utility}
    (hr : 0 < r) (hv : Profile r ε v) (hw : Profile r ε w)
    (p q : Allocation) (hp : p.length ≤ r/2) (hq : q.length ≤ r-r/2)
    (ha : validAllocation (3*r) (p ++ q) = true)
    (hpv : ∀ b ∈ p, 1 ≤ total v b) (hqw : ∀ b ∈ q, 1 ≤ total w b) :
    ∃ P Q : Allocation,
      P.length = r/2 ∧ Q.length = r-r/2 ∧
      validAllocation (3*r) (P ++ Q) = true ∧
      (∀ b ∈ P, 1 ≤ total v b) ∧ (∀ b ∈ Q, 1 ≤ total w b) ∧
      copyCost (3*r) (P ++ Q) ≤ copyCost (3*r) (p ++ q) + 3*(r-p.length-q.length) := by
  obtain ⟨b, hb, hbvalid, hbv⟩ := hv.valid_triple hr
  obtain ⟨c, hc, hcvalid, hcw⟩ := hw.valid_triple hr
  let A := List.replicate (r/2-p.length) b
  let B := List.replicate (r-r/2-q.length) c
  have hb' : ∀ z ∈ A, z = b := fun _ hz => (List.mem_replicate.mp hz).2
  have hc' : ∀ z ∈ B, z = c := fun _ hz => (List.mem_replicate.mp hz).2
  have ha' : ∀ z ∈ p ++ q, validBundle (3*r) z = true := List.all_eq_true.mp ha
  refine ⟨A ++ p, B ++ q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [A, List.length_append, List.length_replicate]; omega
  · simp only [B, List.length_append, List.length_replicate]; omega
  · apply List.all_eq_true.mpr
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · rcases List.mem_append.mp hz with hz | hz
      · simpa only [hb' z hz] using hbvalid
      · exact ha' z (List.mem_append_left _ hz)
    · rcases List.mem_append.mp hz with hz | hz
      · simpa only [hc' z hz] using hcvalid
      · exact ha' z (List.mem_append_right _ hz)
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · rw [hb' z hz, hbv]
    · exact hpv z hz
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · rw [hc' z hz, hcw] <;> exact le_rfl
    · exact hqw z hz
  · have hperm : List.Perm (flatten ((A ++ p) ++ (B ++ q)))
        ((flatten A ++ flatten B) ++ flatten (p ++ q)) := by
      simpa only [flat_app, List.append_assoc] using
        (List.perm_append_comm_assoc (flatten p) (flatten B) (flatten q)).append_left (flatten A)
    have hA : validAllocation (3*r) A = true :=
      List.all_eq_true.mpr (fun z hz => by rw [hb' z hz]; exact hbvalid)
    have hB : validAllocation (3*r) B = true :=
      List.all_eq_true.mpr (fun z hz => by rw [hc' z hz]; exact hcvalid)
    have hbound := extra_prefix_le (3*r) (flatten A ++ flatten B) (flatten (p ++ q))
      (fun z hz => (List.mem_append.mp hz).elim (flat_valid hA z) (flat_valid hB z))
    rw [List.length_append, flatten_repeated_triple b hb, flatten_repeated_triple c hc] at hbound
    rw [cost_eq, cost_eq, extra_perm hperm]
    omega

/-- Corollary 1. The profiles are for r bundles over the original 3r goods,
while the proposed disjoint allocation serves the two groups of n agents. -/
theorem corollary_one (ε : ℝ) (he : 0 < ε) (n h : ℕ) (_hn : 2 ≤ n)
    (hlog : 6 ≤ logStar (n+h)) (hsmall : 1332*h < logStar (n+h)-3) :
    ∃ v w : Utility, Profile (n+h) ε v ∧ Profile (n+h) ε w ∧
      ¬ ∃ p q : Allocation, p.length = n/2 ∧ q.length = n-n/2 ∧
        validAllocation (3*(n+h)) (p ++ q) = true ∧ (flatten (p ++ q)).Nodup ∧
        (∀ b ∈ p, 1 ≤ total v b) ∧ (∀ b ∈ q, 1 ≤ total w b) := by
  obtain ⟨v, w, hv, hw, hcost⟩ := theorem_one ε he (n+h) hlog
  refine ⟨v, w, hv, hw, ?_⟩
  rintro ⟨p, q, hp, hq, ha, hd, hpv, hqw⟩
  obtain ⟨P, Q, hP, hQ, hvalid, hPv, hQw, hbound⟩ :=
    complete_groups (by omega) hv hw p q (by omega) (by omega) ha hpv hqw
  have hlower := hcost P Q hP hQ hvalid hPv hQw
  have hadd : n+h-p.length-q.length = h := by omega
  rw [hadd] at hbound
  have hc := ordinal_budget (logStar (n+h)) h (copyCost (3*(n+h)) (p ++ q))
    (hlower.trans (Nat.mul_le_mul_left 444 hbound)) hsmall
  rw [cost_eq, extra_of_nodup _ _ hd (flat_valid ha)] at hc
  exact (Nat.lt_irrefl 0) hc

/-- The number of agents below one in a disjoint allocation satisfies
the shortfall bound in the manuscript. -/
theorem shortfall_of_disjoint {n : ℕ} {ε : ℝ} {v w : Utility}
    (hn : 0 < n) (hv : Profile n ε v) (hw : Profile n ε w)
    (hcost : ∀ P Q : Allocation, P.length = n/2 → Q.length = n-n/2 →
      validAllocation (3*n) (P ++ Q) = true →
      (∀ b ∈ P, 1 ≤ total v b) → (∀ b ∈ Q, 1 ≤ total w b) →
      logStar n-3 ≤ 444*copyCost (3*n) (P ++ Q))
    (p q : Allocation) (hp : p.length = n/2) (hq : q.length = n-n/2)
    (ha : validAllocation (3*n) (p ++ q) = true) (hd : (flatten (p ++ q)).Nodup) :
    logStar n-3 ≤ 1332*
      ((p.filter fun b => decide (total v b < 1)).length +
       (q.filter fun b => decide (total w b < 1)).length) := by
  let p' := p.filter fun b => decide (1 ≤ total v b)
  let q' := q.filter fun b => decide (1 ≤ total w b)
  have hsP : List.Sublist p' p := List.filter_sublist
  have hsQ : List.Sublist q' q := List.filter_sublist
  have hsub : List.Sublist (p' ++ q') (p ++ q) := hsP.append hsQ
  have hvalid : validAllocation (3*n) (p' ++ q') = true :=
    List.all_eq_true.mpr (fun b hb => List.all_eq_true.mp ha b (hsub.subset hb))
  have hzero : copyCost (3*n) (p' ++ q') = 0 := by
    rw [cost_eq, extra_of_nodup _ _ ((flat_sub hsub).nodup hd) (flat_valid hvalid)]
  obtain ⟨P, Q, hP, hQ, ha', hPv, hQw, hbound⟩ :=
    complete_groups hn hv hw p' q' (hsP.length_le.trans hp.le)
      (hsQ.length_le.trans hq.le) hvalid
      (fun b hb => of_decide_eq_true (List.mem_filter.mp hb).2)
      (fun b hb => of_decide_eq_true (List.mem_filter.mp hb).2)
  have split_length (u : Utility) (a : Allocation) :
      a.length = (a.filter fun b => decide (1 ≤ total u b)).length +
        (a.filter fun b => decide (total u b < 1)).length := by
    induction a with
    | nil => rfl
    | cons b a ih =>
      by_cases h : 1 ≤ total u b
      · simp [h, not_lt_of_ge h]; omega
      · simp [h, lt_of_not_ge h]; omega
  have hlower := hcost P Q hP hQ ha' hPv hQw
  have hpl := split_length v p
  have hql := split_length w q
  change p.length = p'.length + _ at hpl
  change q.length = q'.length + _ at hql
  omega

end MMS.Paper
