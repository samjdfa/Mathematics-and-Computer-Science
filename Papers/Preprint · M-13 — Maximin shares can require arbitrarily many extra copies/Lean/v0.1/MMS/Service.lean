import MMS.Ordinal
import MMS.Ordered

namespace MMS

open List

variable {A : Type*}

/-- Keep whole bundles. Each bundle removed has an overlap with the
rest of the original allocation, which pays for its removal. -/
theorem serve_without_copies (m : ℕ) (p : List (A × Bundle))
    (hv : validAllocation m (p.map Prod.snd) = true) :
    ∃ q : List (A × Bundle), q <+ p ∧ (flatten (q.map Prod.snd)).Nodup ∧
      p.length-q.length ≤ copyCost m (p.map Prod.snd) := by
  induction p with
  | nil => exact ⟨[],.slnil,by simp [flatten],by simp⟩
  | cons x xs ih =>
    have hvalid : validBundle m x.2 = true ∧ validAllocation m (xs.map Prod.snd) = true := by
      simpa [validAllocation] using hv
    obtain ⟨q,hq,hn,hl⟩ := ih hvalid.2
    have hgood := valid_mem hvalid.1
    rw [cost_eq] at hl
    by_cases hd : List.Disjoint x.2 (flatten (xs.map Prod.snd))
    · have hd' : List.Disjoint x.2 (flatten (q.map Prod.snd)) :=
        fun i hi hj => hd hi ((flat_sub (hq.map Prod.snd)).subset hj)
      have hmon := extra_mono m (List.sublist_append_right x.2 (flatten (xs.map Prod.snd)))
      refine ⟨x::q,hq.cons₂ x,List.nodup_append.mpr ⟨hgood.1,hn,hd'⟩,?_⟩
      rw [cost_eq]
      simp only [List.length_cons, List.map_cons, flatten]
      omega
    · have h := overlap_cost m x.2 (flatten (xs.map Prod.snd)) hd hgood.2
      refine ⟨q,hq.cons x,hn,?_⟩
      rw [cost_eq]
      simp only [List.length_cons,List.map_cons,flatten]
      omega

private theorem sublist_missing {T : Type*} {p q : List T} (h : q <+ p) :
    ∃ removed : List T, (q ++ removed).Perm p ∧ removed.length = p.length-q.length := by
  induction h with
  | slnil => exact ⟨[],.nil,rfl⟩
  | @cons l₁ l₂ a h ih =>
    obtain ⟨r,hr,hlen⟩ := ih
    refine ⟨a::r, List.perm_middle.trans (hr.cons a), ?_⟩
    have := h.length_le
    simp only [List.length_cons]
    omega
  | @cons₂ l₁ l₂ a h ih =>
    obtain ⟨r,hr,hlen⟩ := ih
    exact ⟨r,hr.cons a,by simpa using hlen⟩

def CopyBudget (m : ℕ) (all : List A) (good : A → Bundle → Prop) (c : ℕ) : Prop :=
  ∃ p : List (A × Bundle), (p.map Prod.fst).Perm all ∧
    validAllocation m (p.map Prod.snd) = true ∧
    (∀ z ∈ p, good z.1 z.2) ∧ copyCost m (p.map Prod.snd) ≤ c

/-- Recipients in missing do not have a qualifying bundle. Giving each
of them an empty bundle makes this a full disjoint allocation. -/
def ShortfallBudget (m : ℕ) (all : List A) (good : A → Bundle → Prop) (k : ℕ) : Prop :=
  ∃ p : List (A × Bundle), ∃ missing : List A,
    (p.map Prod.fst ++ missing).Perm all ∧ validAllocation m (p.map Prod.snd) = true ∧
      (flatten (p.map Prod.snd)).Nodup ∧ (∀ z ∈ p, good z.1 z.2) ∧ missing.length ≤ k

theorem shortfall_of_copies {m : ℕ} {all : List A} {good : A → Bundle → Prop} {c : ℕ}
    (h : CopyBudget m all good c) : ShortfallBudget m all good c := by
  obtain ⟨p,hp,hv,hgood,hc⟩ := h
  obtain ⟨q,hq,hn,hbound⟩ := serve_without_copies m p hv
  obtain ⟨r,hperm,hlen⟩ := sublist_missing hq
  refine ⟨q,r.map Prod.fst,?_ ,?_,hn,fun z hz => hgood z (hq.subset hz),?_⟩
  · simpa only [List.map_append] using (hperm.map Prod.fst).trans hp
  · exact List.all_eq_true.mpr (fun x hx =>
      List.all_eq_true.mp hv x ((hq.map Prod.snd).subset hx))
  · rw [List.length_map,hlen]
    exact hbound.trans hc

theorem copies_of_shortfall {m : ℕ} {all : List A} {good : A → Bundle → Prop} {k : ℕ}
    (h : ShortfallBudget m all good k)
    (triples : ∀ a ∈ all, ∃ b : Bundle, b.length = 3 ∧ validBundle m b = true ∧ good a b) :
    CopyBudget m all good (3*k) := by
  obtain ⟨p,absent,hp,hv,hn,hgood,hk⟩ := h
  have habsent (a : A) (ha : a ∈ absent) :
      ∃ b : Bundle, b.length = 3 ∧ validBundle m b = true ∧ good a b :=
    triples a (hp.mem_iff.mp (List.mem_append_right _ ha))
  have hf (recipients : List A) (htrip : ∀ a ∈ recipients, ∃ b : Bundle,
      b.length = 3 ∧ validBundle m b = true ∧ good a b) :
      ∃ r : List (A × Bundle), r.map Prod.fst = recipients ∧
      validAllocation m (r.map Prod.snd) = true ∧
      (∀ z ∈ r, good z.1 z.2) ∧ (flatten (r.map Prod.snd)).length = 3*recipients.length := by
    induction recipients with
    | nil => exact ⟨[],rfl,rfl,by simp,rfl⟩
    | cons a as ih =>
      obtain ⟨b,hb,hvb,hgb⟩ := htrip a (by simp)
      have hi := ih (fun a ha => htrip a (List.mem_cons_of_mem _ ha))
      obtain ⟨r,hr,hvr,hgr,hlr⟩ := hi
      refine ⟨(a,b)::r, by simp [hr], ?_, ?_, ?_⟩
      · change (validBundle m b && validAllocation m (r.map Prod.snd)) = true
        simp only [hvb, hvr, Bool.true_and]
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hgb
        · exact hgr z hz
      · simp only [List.map_cons,flatten,List.length_append,hb,hlr,List.length_cons]
        omega
  obtain ⟨r,hr,hvr,hgr,hlr⟩ := hf absent habsent
  refine ⟨r ++ p, ?_, ?_, ?_, ?_⟩
  · rw [List.map_append,hr]
    exact List.perm_append_comm.trans hp
  · change ((r ++ p).map Prod.snd).all (validBundle m) = true
    rw [List.map_append, List.all_append]
    change (validAllocation m (r.map Prod.snd) && validAllocation m (p.map Prod.snd)) = true
    simp only [hvr, hv, Bool.true_and]
  · intro z hz
    exact (List.mem_append.mp hz).elim (hgr z) (hgood z)
  · rw [List.map_append, cost_eq, flat_app]
    have hcost := Paper.extra_prefix_le m _ (flatten (p.map Prod.snd)) (flat_valid hvr)
    rw [Paper.extra_of_nodup m _ hn (flat_valid hv), zero_add, hlr] at hcost
    exact hcost.trans (Nat.mul_le_mul_left _ hk)

/-- The two optimal budgets in the manuscript. Feasibility of a
qualifying triple for each recipient ensures both minima exist. -/
theorem optimal_budgets (m : ℕ) (all : List A) (good : A → Bundle → Prop)
    (triples : ∀ a ∈ all, ∃ b : Bundle, b.length = 3 ∧ validBundle m b = true ∧ good a b) :
    ∃ k c, ShortfallBudget m all good k ∧ CopyBudget m all good c ∧
      (∀ j, ShortfallBudget m all good j → k ≤ j) ∧
      (∀ j, CopyBudget m all good j → c ≤ j) ∧ k ≤ c ∧ c ≤ 3*k := by
  classical
  have hshort₀ : ShortfallBudget m all good all.length :=
    ⟨[],all,by simpa,rfl,by simp [flatten],by simp,le_rfl⟩
  have hshort : ∃ k, ShortfallBudget m all good k := ⟨all.length,hshort₀⟩
  have hcopy : ∃ c, CopyBudget m all good c :=
    ⟨3*all.length,copies_of_shortfall hshort₀ triples⟩
  refine ⟨Nat.find hshort,Nat.find hcopy,Nat.find_spec hshort,Nat.find_spec hcopy,
    (fun j hj => Nat.find_min' hshort hj),(fun j hj => Nat.find_min' hcopy hj), ?_, ?_⟩
  · exact Nat.find_min' hshort (shortfall_of_copies (Nat.find_spec hcopy))
  · exact Nat.find_min' hcopy (copies_of_shortfall (Nat.find_spec hshort) triples)

namespace Ordered

open scoped BigOperators

variable {C : Type*} [Fintype A] [Fintype C] [DecidableEq C]

/-- Combining two individually disjoint supplies costs at most the
occurrences in the second, with never more than two recipients. -/
theorem combine_disjoint_supplies (p q : Allocation A C)
    (hp : ∀ c, (recipients p c).card ≤ 1) (hq : ∀ c, (recipients q c).card ≤ 1) :
    let b : Allocation A C := fun a => p a ∪ q a
    copies b ≤ ∑ c : C, (recipients q c).card ∧ ∀ c, (recipients b c).card ≤ 2 := by
  classical
  let b : Allocation A C := fun a => p a ∪ q a
  have hc (c : C) : recipients b c = recipients p c ∪ recipients q c := by
    ext a
    simp [b,recipients]
  have h (c : C) : (recipients b c).card ≤ (recipients p c).card + (recipients q c).card := by
    rw [hc]
    exact Finset.card_union_le (recipients p c) (recipients q c)
  change copies b ≤ (∑ c : C, (recipients q c).card) ∧ ∀ c, (recipients b c).card ≤ 2
  constructor
  · unfold copies
    apply Finset.sum_le_sum
    intro c _
    have h₁ := hp c
    have h₂ := h c
    omega
  · intro c
    exact (h c).trans (Nat.add_le_add (hp c) (hq c))

end Ordered

end MMS
