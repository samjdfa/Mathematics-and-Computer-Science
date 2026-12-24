import P2_GroupLabelProximity.Proofs.SearchCount

namespace BasisExchange.P2

open Finset

variable {E ι : Type} [Fintype E] [DecidableEq E]

/-- The union enumerates only equal-size removal/insertion pairs,
with the rank and corank caps enforced before the oracle is called. -/
def searchCandidates (A : Finset E) (D : ℕ) : Finset (Finset E) :=
  (range (min D (min A.card (Fintype.card E-A.card))+1)).biUnion (exchanges A)

theorem searchCandidates_mem_of_base {M : Matroid E} {A B : Finset E} {D : ℕ}
    (baseA : M.IsBase (A : Set E)) (baseB : M.IsBase (B : Set E))
    (close : (A\B).card≤D) : B∈searchCandidates A D := by
  have r : (A\B).card≤A.card := card_le_card sdiff_subset
  have swap := sdiff_card_eq_of_bases baseA baseB
  have corank : (B\A).card≤Fintype.card E-A.card := by
    have incl : B\A ⊆ (univ : Finset E)\A :=
      fun x hx => mem_sdiff.mpr ⟨mem_univ x,(mem_sdiff.mp hx).2⟩
    simpa only [card_sdiff_of_subset (subset_univ A),card_univ] using card_le_card incl
  have index : (A\B).card∈range (min D (min A.card (Fintype.card E-A.card))+1) := by
    rw [mem_range,Nat.lt_succ_iff]
    exact le_min close (le_min r (swap.symm ▸ corank))
  exact mem_biUnion.mpr ⟨_,index,mem_exchanges_iff.mpr ⟨rfl,swap.symm⟩⟩

theorem searchCandidates_radius {A B : Finset E} {D : ℕ} (whereFound : B∈searchCandidates A D) :
    (A\B).card≤D := by
  obtain ⟨j,hj,eq⟩ := mem_biUnion.mp whereFound
  rw [(mem_exchanges_iff.mp eq).1]
  exact (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans (min_le_left _ _)

/-- The algorithm tests each candidate at most once and returns
immediately on a success. The counter is the number of calls to
the feasibility test. -/
def firstPassing (test : Finset E → Bool) : List (Finset E) → Option (Finset E) × ℕ
  | [] => (none,0)
  | B::Bs => if test B then (some B,1) else
      let tail := firstPassing test Bs
      (tail.1,tail.2+1)

theorem firstPassing_valid (test : Finset E → Bool) (L : List (Finset E)) :
    (∀ B, (firstPassing test L).1=some B → B∈L ∧ test B=true) ∧
      ((firstPassing test L).1=none ↔ ∀ B∈L, test B=false) ∧
      (firstPassing test L).2≤L.length := by
  induction L with
  | nil => simp [firstPassing]
  | cons B L ih =>
    by_cases yes : test B=true
    · simp only [firstPassing,if_pos yes,List.length_cons]
      refine ⟨?_ ,?_ ,by omega⟩
      · intro T eq
        have e := Option.some.inj eq
        subst T
        exact ⟨List.mem_cons_self,yes⟩
      · simp [yes]
    · simp only [firstPassing,if_neg yes,List.length_cons]
      refine ⟨?_ ,?_ ,Nat.succ_le_succ ih.2.2⟩
      · intro T eq
        obtain ⟨mem,good⟩ := ih.1 T eq
        exact ⟨List.mem_cons_of_mem _ mem,good⟩
      · rw [ih.2.1]
        constructor
        · intro all T ht
          rcases List.mem_cons.mp ht with rfl|tail
          · exact Bool.eq_false_of_not_eq_true yes
          · exact all T tail
        · exact fun all T ht => all T (List.mem_cons_of_mem _ ht)

def nearbySearch (A : Finset E) (D : ℕ) (test : Finset E → Bool) : Option (Finset E) × ℕ :=
  firstPassing test (searchCandidates A D).toList

variable {G : ι → Type} [∀ i, AddCommGroup (G i)]

/-- The proximity search finds a feasible basis exactly when one
exists, with the manuscript's binomial bound on test calls. The
oracle may implement feasibility by an independence test and the
specified group sums. -/
theorem proximity_oracle_search [DecidableEq ι] (M : Matroid E) (A : Finset E)
    (s : Finset ι) (ψ : E → (i : ι) → G i) (f : (i : ι) → G i)
    (start : M.IsBase (A : Set E)) (test : Finset E → Bool)
    (correct : ∀ B, test B=true ↔ Feasible M s ψ f B) :
    let D := proximityBound s.card
    let run := nearbySearch A D test
    (run.1=none ↔ ¬∃ B, Feasible M s ψ f B) ∧
      (∀ B, run.1=some B → Feasible M s ψ f B ∧ (A\B).card≤D) ∧
      run.2≤∑ j ∈ range (min D (min A.card (Fintype.card E-A.card))+1),
        A.card.choose j*(Fintype.card E-A.card).choose j := by
  intro D run
  have h := firstPassing_valid test (searchCandidates A D).toList
  refine ⟨?_ ,?_ ,?_⟩
  · change (firstPassing test (searchCandidates A D).toList).1=none ↔ _
    rw [h.2.1]
    constructor
    · intro no existsGood
      have near : ∃ B, Feasible M s ψ f B ∧ (A\B).card≤D := by
        by_cases pos : 0<s.card
        · exact group_label_proximity pos start existsGood
        · exact zero_constraint_proximity (by omega) start
      obtain ⟨B,ok,close⟩ := near
      have candidate := searchCandidates_mem_of_base start ok.1 close
      exact Bool.noConfusion ((no B (by simpa using candidate)).symm.trans ((correct B).mpr ok))
    · intro no B _
      exact Bool.eq_false_of_not_eq_true (fun yes => no ⟨B,(correct B).mp yes⟩)
  · intro B eq
    obtain ⟨mem,yes⟩ := h.1 B eq
    exact ⟨(correct B).mp yes,searchCandidates_radius (by simpa using mem)⟩
  · exact (by simpa [run,nearbySearch] using h.2.2 : run.2≤(searchCandidates A D).card).trans
      (card_exchange_search_le A D)

end BasisExchange.P2
