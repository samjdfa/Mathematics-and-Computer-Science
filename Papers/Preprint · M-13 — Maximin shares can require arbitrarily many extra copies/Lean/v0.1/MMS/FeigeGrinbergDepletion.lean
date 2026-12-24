import MMS.FeigeGrinbergRigidity

namespace MMS.FG

def carryKind (topQ : Bool) (k : ℕ) : Bool :=
  if k%2=0 then !topQ else topQ

theorem carryKind_flip (topQ : Bool) (k : ℕ) :
    carryKind topQ (k+1) = !(carryKind topQ k) := by
  unfold carryKind
  have h : k%2=0 ∨ k%2=1 := by omega
  rcases h with h | h
  · have hk : (k+1)%2≠0 := by omega
    simp [h,hk]
  · have hk : (k+1)%2=0 := by omega
    simp [h,hk]

/-- Counts for the two kinds of intermediate bundles. At each
level, one parent good and two child goods are taken. Saturation
of one child kind forces all next parents to have the other kind.
No divisibility assumption on the final carry is needed. -/
theorem alternating_intermediate_depletion (ell b : ℕ) (topQ : Bool)
    (p q : ℕ → ℕ)
    (hTotal : ∀ k < ell, p k+q k=3*carryCount ell b k)
    (hTop : if topQ then q 0=0 else p 0=0)
    (hPStock : ∀ k, k+1 < ell → 2*p k+p (k+1) ≤ 6*carryCount ell b k)
    (hQStock : ∀ k, k+1 < ell → 2*q k+q (k+1) ≤ 6*carryCount ell b k) :
    ∀ k < ell, if carryKind topQ k
      then p k=0 ∧ q k=3*carryCount ell b k
      else p k=3*carryCount ell b k ∧ q k=0 := by
  intro k
  induction k with
  | zero =>
    intro h
    have hh := hTotal 0 h
    cases topQ <;> simp [carryKind] at hTop ⊢ <;> omega
  | succ k ih =>
    intro hk
    have hBefore := ih (by omega)
    have hCount := hTotal (k+1) hk
    have hp := hPStock k hk
    have hq := hQStock k hk
    rw [carryKind_flip]
    cases he : carryKind topQ k <;> simp [he] at hBefore ⊢ <;> omega

/-- The top recipient and every intermediate recipient share the
same valuation group once the exact field of intermediate
bundles has been classified by their parent kinds. -/
theorem refined_depletion_recipient_bound {A : Type*} [Fintype A] [DecidableEq A]
    (ell b : ℕ) (he : 1 ≤ ell) (hb : 2^(ell-1) < b) (topQ : Bool)
    (group : A → Bool) (top : A) (I : ℕ → Finset A) (parentQ : A → Bool)
    (hStockP : ∀ k, k+1 < ell →
      2*((I k).filter (fun a => parentQ a=false)).card +
        ((I (k+1)).filter (fun a => parentQ a=false)).card ≤ 6*carryCount ell b k)
    (hStockQ : ∀ k, k+1 < ell →
      2*((I k).filter (fun a => parentQ a=true)).card +
        ((I (k+1)).filter (fun a => parentQ a=true)).card ≤ 6*carryCount ell b k)
    (hTopStock : ∀ a ∈ I 0, parentQ a ≠ topQ)
    (hCard : ∀ k < ell, (I k).card = 3*carryCount ell b k)
    (hTop : group top = topQ)
    (hEligibility : ∀ k < ell, ∀ a ∈ I k, group a=eligibleGroup k (parentQ a))
    (hDis : (↑(Finset.range ell) : Set ℕ).PairwiseDisjoint I)
    (hNotTop : ∀ k < ell, top ∉ I k) :
    3*b-2 ≤ ((Finset.univ : Finset A).filter (fun a => group a = group top)).card := by
  classical
  let P (k : ℕ) := (I k).filter (fun a => parentQ a=false)
  let Q (k : ℕ) := (I k).filter (fun a => parentQ a=true)
  have hCounts (k : ℕ) (hk : k < ell) : (P k).card+(Q k).card = 3*carryCount ell b k := by
    have hU : P k ∪ Q k = I k := by
      ext a
      cases h : parentQ a <;> simp [P,Q,h]
    have hd : Disjoint (P k) (Q k) := Finset.disjoint_left.mpr (by intro a h h'; simp_all [P,Q])
    rw [← Finset.card_union_of_disjoint hd,hU,hCard k hk]
  have hTopStock' : if topQ then (Q 0).card=0 else (P 0).card=0 := by
    cases topQ
    · simp only [Bool.false_eq_true,if_false]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact hTopStock a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
    · simp only [if_true]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact hTopStock a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
  have hDep := alternating_intermediate_depletion ell b topQ (fun k => (P k).card)
    (fun k => (Q k).card) hCounts hTopStock' hStockP hStockQ
  apply forced_intermediate_group ell b he hb group top I (carryKind topQ) hCard
    (carryKind_flip topQ) (by cases topQ <;> simpa [carryKind,eligibleGroup] using hTop) _ hDis hNotTop
  intro k hk a ha
  have h := hDep k hk
  have he : parentQ a = carryKind topQ k := by
    cases hKind : carryKind topQ k <;> cases hA : parentQ a <;> try rfl
    · simp [hKind] at h
      have hPos := Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hA⟩⟩
      change 0 < (Q k).card at hPos
      omega
    · simp [hKind] at h
      have hPos := Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hA⟩⟩
      change 0 < (P k).card at hPos
      omega
  exact (hEligibility k hk a ha).trans (congrArg (eligibleGroup k) he)

end MMS.FG
