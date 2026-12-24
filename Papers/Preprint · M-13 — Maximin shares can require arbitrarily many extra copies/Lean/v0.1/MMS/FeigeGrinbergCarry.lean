import MMS.LabelledSupply

open scoped BigOperators

namespace MMS.FG

def carryCount (ell b k : ℕ) : ℕ :=
  if k+1 < ell then 2^k else if k+1 = ell then b-2^(ell-1) else 0

theorem carry_first (ell b : ℕ) (he : 1 ≤ ell)
    (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell) : carryCount ell b 0 = 1 := by
  by_cases h : ell = 1
  · subst ell
    norm_num at hb₁ hb₂ ⊢
    have : b = 2 := by omega
    simp [carryCount,this]
  · simp [carryCount,show 1 < ell by omega]

theorem carry_final (ell b : ℕ) : carryCount ell b ell = 0 := by
  simp [carryCount,show ¬ ell+1<ell by omega,show ell+1≠ell by omega]

theorem carry_double (ell b k : ℕ) (hk : k+2 < ell) :
    carryCount ell b (k+1) = 2*carryCount ell b k := by
  simp [carryCount,hk,show k+1<ell by omega,pow_succ,mul_comm]

theorem carry_capacity (ell b k : ℕ) (h : b ≤ 2^ell) :
    carryCount ell b (k+1) ≤ 2*carryCount ell b k := by
  by_cases hk : k+2 < ell
  · rw [carry_double ell b k hk]
  · by_cases he : k+2 = ell
    · have hpred : ell-1 = k+1 := by omega
      have hpred' : ell = k+1+1 := by omega
      simp only [carryCount,if_neg hk,if_pos he,if_pos (show k+1 < ell by omega),hpred]
      rw [hpred',pow_succ,pow_succ] at h
      rw [pow_succ]
      omega
    · simp [carryCount,hk,he]

private theorem geometric_sum (n : ℕ) : (∑ k ∈ Finset.range n, 2^k) + 1 = 2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,pow_succ]; omega

theorem carry_sum (ell b : ℕ) (he : 1 ≤ ell) (hb : 2^(ell-1) ≤ b) :
    (∑ k ∈ Finset.range ell, carryCount ell b k) = b-1 := by
  obtain ⟨m,rfl⟩ : ∃ m, ell = m+1 := ⟨ell-1,by omega⟩
  rw [Finset.sum_range_succ]
  have h : (∑ k ∈ Finset.range m, carryCount (m+1) b k) = ∑ k ∈ Finset.range m, 2^k := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    simp [carryCount,show k+1<m+1 from Finset.mem_range.mp hk]
  rw [h]
  have hg := geometric_sum m
  simp only [Nat.add_sub_cancel,carryCount,lt_irrefl,if_false,if_pos rfl]
  simp only [Nat.add_sub_cancel] at hb
  have hp : 1 ≤ 2^m := by positivity
  omega

private theorem bottom_telescope (c : ℕ → ℕ) (n : ℕ)
    (h : ∀ k < n, c (k+1) ≤ 2*c k) :
    (∑ k ∈ Finset.range n, (2*c k-c (k+1))) + c n =
      (∑ k ∈ Finset.range n, c k)+c 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlast := h n n.lt_succ_self
    have hp := ih (fun k hk => h k (hk.trans n.lt_succ_self))
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    omega

/-- The inventory equations count precisely b bottom bundles and
3b-2 bundles carrying top or intermediate fillers. -/
theorem filler_totals (ell b : ℕ) (he : 1 ≤ ell)
    (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell) :
    (∑ k ∈ Finset.range ell, (2*carryCount ell b k-carryCount ell b (k+1))) = b ∧
    1+(∑ k ∈ Finset.range ell, 3*carryCount ell b k) = 3*b-2 := by
  have hsum := carry_sum ell b he hb₁.le
  have hfirst := carry_first ell b he hb₁ hb₂
  have hlast := carry_final ell b
  have hb := bottom_telescope (carryCount ell b) ell (fun k _ => carry_capacity ell b k hb₂)
  rw [hfirst,hlast,hsum] at hb
  have hbpos : 0 < b := by omega
  constructor
  · omega
  · rw [← Finset.mul_sum,hsum]
    omega

def takeP (ell b k : ℕ) : ℕ :=
  if k = 0 then 0 else if k+1 < ell then carryCount ell b (k-1)
  else if k+1 = ell then carryCount ell b k / 2 else 0

def takeQ (ell b k : ℕ) : ℕ :=
  if k = 0 then 0 else if k+1 < ell then carryCount ell b (k-1)
  else if k+1 = ell then (carryCount ell b k+1)/2 else 0

theorem parent_counts (ell b k : ℕ) (hk : 1 ≤ k) (he : k ≤ ell)
    (hb : b ≤ 2^ell) :
    takeP ell b k + takeQ ell b k = carryCount ell b k ∧
    takeP ell b k ≤ carryCount ell b (k-1) ∧
    takeQ ell b k ≤ carryCount ell b (k-1) ∧
    takeP ell b k ≤ takeQ ell b k ∧ takeQ ell b k ≤ takeP ell b k+1 := by
  have hn : k ≠ 0 := by omega
  have hcap := carry_capacity ell b (k-1) hb
  have hs : k-1+1 = k := by omega
  rw [hs] at hcap
  by_cases hi : k+1 < ell
  · have hd := carry_double ell b (k-1) (by omega)
    rw [hs] at hd
    simp [takeP,takeQ,hn,hi,hd]
  · by_cases h : k+1 = ell
    · simp only [takeP,takeQ,if_neg hn,if_neg hi,if_pos h]
      omega
    · have hz : k = ell := by omega
      subst k
      simp [takeP,takeQ,hn,hi,h,carry_final]

/-- Every remaining parent triple and every bottom filler are used.
This is the closed form for the simultaneous P/Q carry at a level. -/
theorem bottom_slots (ell b k : ℕ) (hk : 1 ≤ k) (he : k ≤ ell)
    (hb : b ≤ 2^ell) :
    let c := carryCount ell b (k-1)
    (c-takeP ell b k)+(c-takeQ ell b k) = 2*c-carryCount ell b k := by
  dsimp
  obtain ⟨h,hp,hq,_,_⟩ := parent_counts ell b k hk he hb
  omega

theorem full_bundle_total (ell b Δ : ℕ) (he : 1 ≤ ell)
    (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell) :
    4+3*(∑ k ∈ Finset.range ell, carryCount ell b k - 1)+
      (∑ k ∈ Finset.range ell, (2*carryCount ell b k-carryCount ell b (k+1)))+Δ =
        4*b-2+Δ := by
  rw [(filler_totals ell b he hb₁ hb₂).1, carry_sum ell b he hb₁.le]
  have hpow : 1 ≤ 2^(ell-1) := by positivity
  omega

end MMS.FG
