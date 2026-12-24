import MMS.FeigeGrinbergStructure

open scoped BigOperators

namespace MMS.FG

/-- An intermediate filler and its one-parent two-child triple can
reach the share only for the corresponding parity of the group. -/
theorem intermediate_eligibility (ell k : ℕ) (τ : Bool) :
    (share ell ≤ bundleValue ell τ (ap k) ↔ parity τ k=1) ∧
      (share ell ≤ bundleValue ell τ (sq k) ↔ parity τ k=0) ∧
      (share ell ≤ bundleValue ell τ (lq k) ↔ parity τ k=0) := by
  unfold bundleValue
  simp only [ap,sq,lq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    value,weight,deduction,parity_next,share]
  have h : parity τ k=0 ∨ parity τ k=1 := by unfold parity; split <;> simp
  rcases h with h|h <;> simp [h] <;> omega

/-- The unique top filler qualifies precisely when the main triple
has no deduction at level zero. -/
theorem top_eligibility (ell : ℕ) (τ : Bool) :
    (share ell ≤ bundleValue ell τ [.top,.A 0,.A 0,.A 0] ↔ τ=false) ∧
    (share ell ≤ bundleValue ell τ [.top,.S 0,.S 0,.L 0] ↔ τ=true) := by
  cases τ <;> simp [bundleValue,value,weight,deduction,share,parity] <;> omega

/-- The parent kind is encoded by false for a P triple and true
for a Q triple. When the next level keeps the opposite kind, the
recipient group remains the same. -/
def eligibleGroup (k : ℕ) (qKind : Bool) : Bool :=
  if k%2=0 then !qKind else qKind

theorem group_of_intermediate {ell k : ℕ} {τ qKind : Bool} {B : List Kind}
    (h : if qKind then B = sq k ∨ B = lq k else B = ap k)
    (hval : share ell ≤ bundleValue ell τ B) :
    τ = eligibleGroup k qKind := by
  have hParity := intermediate_eligibility ell k τ
  cases qKind
  · have he : B=ap k := h
    rw [he,hParity.1] at hval
    cases τ <;> simp [parity,eligibleGroup] at * <;> split_ifs <;> omega
  · have he : B=sq k ∨ B=lq k := h
    rcases he with rfl|rfl
    · rw [hParity.2.1] at hval
      cases τ <;> simp [parity,eligibleGroup] at * <;> split_ifs <;> omega
    · rw [hParity.2.2] at hval
      cases τ <;> simp [parity,eligibleGroup] at * <;> split_ifs <;> omega

theorem eligibleGroup_flip (k : ℕ) (qKind : Bool) :
    eligibleGroup (k+1) (!qKind) = eligibleGroup k qKind := by
  unfold eligibleGroup
  have h : k%2=0 ∨ k%2=1 := by omega
  rcases h with h|h <;>
    have h' : (k+1)%2=1-k%2 := by omega <;>
    cases qKind <;> simp [h',h]

/-- Exact depletion at a level with only one available parent kind
forces all intermediate bundles to use it. Their two child goods
per parent consume the complete child inventory of that kind. -/
theorem pure_carry_depletes (c p q : ℕ) (qKind : Bool)
    (hTotal : p+q = c)
    (hAvail : if qKind then p=0 else q=0) :
    (if qKind then p=0 ∧ q=c else p=c ∧ q=0) ∧
      (if qKind then 2*q=2*c ∧ 2*p=0 else 2*p=2*c ∧ 2*q=0) := by
  cases qKind <;> simp_all <;> omega

/-- The top bundle and all intermediate bundles follow the same
group under the exact alternating depletion rule. This is the
final recipient count after the structural classification. -/
theorem forced_intermediate_group {A : Type*} [Fintype A] [DecidableEq A]
    (ell b : ℕ) (he : 1 ≤ ell) (hb : 2^(ell-1) < b)
    (group : A → Bool) (top : A) (I : ℕ → Finset A) (kind : ℕ → Bool)
    (hCard : ∀ k < ell, (I k).card = 3*carryCount ell b k)
    (hFlip : ∀ k, kind (k+1) = !(kind k))
    (hTop : group top = eligibleGroup 0 (kind 0))
    (hGroup : ∀ k < ell, ∀ a ∈ I k, group a = eligibleGroup k (kind k))
    (hDis : (↑(Finset.range ell) : Set ℕ).PairwiseDisjoint I)
    (hNotTop : ∀ k < ell, top ∉ I k) :
    3*b-2 ≤ ((Finset.univ : Finset A).filter (fun a => group a = group top)).card := by
  classical
  have hStable (k : ℕ) : eligibleGroup k (kind k) = group top := by
    induction k with
    | zero => exact hTop.symm
    | succ k ih => rw [hFlip,eligibleGroup_flip,ih]
  let U := (Finset.range ell).biUnion I
  have hTopU : top ∉ U := by
    intro h
    obtain ⟨k,hk,ht⟩ := Finset.mem_biUnion.mp h
    exact hNotTop k (Finset.mem_range.mp hk) ht
  have hSub : insert top U ⊆ Finset.univ.filter (fun a => group a = group top) := by
    intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rfl
    · obtain ⟨k,hk,ha⟩ := Finset.mem_biUnion.mp ha
      exact (hGroup k (Finset.mem_range.mp hk) a ha).trans (hStable k)
  have hU : U.card = 3*(b-1) := by
    rw [U,Finset.card_biUnion hDis]
    calc
      _ = ∑ k ∈ Finset.range ell, 3*carryCount ell b k :=
        Finset.sum_congr rfl (fun k hk => hCard k (Finset.mem_range.mp hk))
      _ = _ := by rw [← Finset.mul_sum,carry_sum ell b he hb.le]
  have hUsed := Finset.card_le_card hSub
  rw [Finset.card_insert_of_notMem hTopU,hU] at hUsed
  omega

end MMS.FG
