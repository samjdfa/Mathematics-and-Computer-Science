import MMS.FeigeGrinbergAllocation

open scoped BigOperators

namespace MMS.FG

/-- The exact division for one valuation takes the zero-deduction
triple with the top filler, leaving the other kind for level zero. -/
def soloTop (τ : Bool) : List Kind :=
  if τ then [.top,.S 0,.S 0,.L 0] else [.top,.A 0,.A 0,.A 0]

def soloInter (ell b : ℕ) (τ : Bool) (k : ℕ) : List (List Kind) :=
  if parity τ k = 1 then interBundles k (carryCount ell b k) 0
  else interBundles k 0 (carryCount ell b k)

def soloBottom (ell b : ℕ) (τ : Bool) (k : ℕ) : List (List Kind) :=
  let n := 2*carryCount ell b k-carryCount ell b (k+1)
  if parity τ (k+1) = 1 then bottomBundles (k+1) n 0
  else bottomBundles (k+1) 0 n

def soloDivision (ell b Δ : ℕ) (τ : Bool) : List (List Kind) :=
  soloTop τ :: ((List.range ell).flatMap (fun k => soloInter ell b τ k ++ soloBottom ell b τ k)) ++
    List.replicate Δ [.single]

private theorem parity_cases (τ : Bool) (k : ℕ) :
    parity τ k = 0 ∨ parity τ k = 1 := by
  unfold parity
  split <;> simp

/-- All nonempty bundles in the single-valuation division have the
exact manuscript value, including both kinds of bottom bundles. -/
theorem solo_exact_values (ell b Δ : ℕ) (τ : Bool) :
    ∀ B ∈ soloDivision ell b Δ τ, bundleValue ell τ B = share ell := by
  intro B hB
  unfold soloDivision at hB
  rcases List.mem_cons.mp hB with rfl | hB
  · cases τ <;> simp [soloTop,bundleValue,value,weight,deduction,parity,share] <;> ring
  · rcases List.mem_append.mp hB with hB | hB
    · obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hB
      rcases List.mem_append.mp hk with hi | hb
      · rcases parity_cases τ k with h | h
        · have hcases : B = sq k ∨ B = lq k := by
            simpa [soloInter,h,interBundles,List.mem_append,List.mem_replicate] using hi
          rcases hcases with rfl | rfl
          · exact sq_value ell k τ h
          · exact lq_value ell k τ h
        · have he : B = ap k := by
            simpa [soloInter,h,interBundles,List.mem_append,List.mem_replicate] using hi
          rw [he]
          exact ap_value ell k τ h
      · rcases parity_cases τ (k+1) with h | h
        · have he : B = bq (k+1) := by
            simpa [soloBottom,h,bottomBundles,List.mem_append,List.mem_replicate] using hb
          rw [he]
          simp [bq,bundleValue,value,weight,deduction,h,share]
          ring
        · have he : B = bp (k+1) := by
            simpa [soloBottom,h,bottomBundles,List.mem_append,List.mem_replicate] using hb
          rw [he]
          simp [bp,bundleValue,value,weight,deduction,h,share]
          ring
    · obtain rfl := List.eq_of_mem_replicate hB
      simp [bundleValue,value,weight,deduction,share]

/-- At a positive level the preceding intermediate bundles have
used every triple of one kind. The untouched kind covers exactly
the current intermediate and bottom requests. -/
theorem solo_level_partition (ell b : ℕ) (τ : Bool) (k : ℕ) (hb : b ≤ 2^ell) :
    let parent := soloInter ell b τ k
    let current := soloInter ell b τ (k+1) ++ soloBottom ell b τ k
    tally (parent ++ current) (.A (k+1)) = 3*(2*carryCount ell b k) ∧
    tally (parent ++ current) (.S (k+1)) = 2*(2*carryCount ell b k) ∧
    tally (parent ++ current) (.L (k+1)) = 2*carryCount ell b k := by
  have hCap := carry_capacity ell b k hb
  have hSucc := parity_next τ k
  have hk : k ≠ k+1 := by omega
  have hk' : k+1 ≠ k+2 := by omega
  rcases parity_cases τ k with h | h
  · have hh : parity τ (k+1) = 1 := by omega
    simp [soloInter,soloBottom,h,hh,interBundles,bottomBundles,ap,sq,lq,bp,bq,
      tally,List.count_flatten,hk,hk.symm,hk',hk'.symm] <;> omega
  · have hh : parity τ (k+1) = 0 := by omega
    simp [soloInter,soloBottom,h,hh,interBundles,bottomBundles,ap,sq,lq,bp,bq,
      tally,List.count_flatten,hk,hk.symm,hk',hk'.symm] <;> omega

theorem solo_initial_partition (ell b : ℕ) (τ : Bool) (he : 1 ≤ ell)
    (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell) :
    tally ([soloTop τ] ++ soloInter ell b τ 0) (.A 0) = 3 ∧
    tally ([soloTop τ] ++ soloInter ell b τ 0) (.S 0) = 2 ∧
    tally ([soloTop τ] ++ soloInter ell b τ 0) (.L 0) = 1 := by
  cases τ <;> simp [soloTop,soloInter,parity,interBundles,ap,sq,lq,tally,List.count_flatten,
      carry_first ell b he hb₁ hb₂]

/-- All four-filler and singleton counts add up to the prescribed
population on the exact individual division. -/
theorem soloDivision_length (ell b Δ : ℕ) (τ : Bool) (he : 1 ≤ ell)
    (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell) :
    (soloDivision ell b Δ τ).length = 4*b-2+Δ := by
  have hI (k : ℕ) : (soloInter ell b τ k).length = 3*carryCount ell b k := by
    unfold soloInter
    split <;> simp [interBundles] <;> omega
  have hB (k : ℕ) :
      (soloBottom ell b τ k).length = 2*carryCount ell b k-carryCount ell b (k+1) := by
    unfold soloBottom
    split <;> simp [bottomBundles]
  have hsum (n : ℕ) :
      ((List.range n).flatMap (fun k => soloInter ell b τ k ++ soloBottom ell b τ k)).length =
        (∑ k ∈ Finset.range n, 3*carryCount ell b k) +
          (∑ k ∈ Finset.range n, 2*carryCount ell b k-carryCount ell b (k+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.flatMap_append,List.length_append,ih,
        Finset.sum_range_succ,Finset.sum_range_succ]
      simp [hI,hB]
      omega
  obtain ⟨hBot,hInt⟩ := filler_totals ell b he hb₁ hb₂
  unfold soloDivision
  simp only [List.length_cons,List.length_append,List.length_replicate]
  rw [hsum,hBot]
  omega

/-- The discrete ceiling logarithm gives the exact range needed
for both Feige–Grinberg parameter families. -/
theorem family_power_parameters (b : ℕ) (hb : 4 ≤ b) :
    ∃ ell, 1 ≤ ell ∧ 2^(ell-1) < b ∧ b ≤ 2^ell := by
  have h : ∃ l : ℕ, b ≤ 2^l := ⟨b,by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ]
      have : 0 < (2:ℕ)^b := by positivity
      omega⟩
  let ell := Nat.find h
  have hu : b ≤ 2^ell := Nat.find_spec h
  have hp : 1 ≤ ell := by
    by_contra hn
    have he : ell = 0 := by omega
    rw [he,pow_zero] at hu
    omega
  refine ⟨ell,hp,?_,hu⟩
  by_contra hn
  exact (Nat.not_lt_of_ge (Nat.find_min' h (show b ≤ 2^(ell-1) by omega))) (by omega)

theorem general_family_parameters (n : ℕ) (hn : 14 ≤ n) :
    let b := (n+2)/4
    let Δ := n-(4*b-2)
    ∃ ell, 4 ≤ b ∧ 1 ≤ ell ∧ 2^(ell-1) < b ∧ b ≤ 2^ell ∧
      Δ ≤ 3 ∧ n = 4*b-2+Δ := by
  dsimp only
  have hb : 4 ≤ (n+2)/4 := by omega
  obtain ⟨ell,h₁,h₂,h₃⟩ := family_power_parameters ((n+2)/4) hb
  exact ⟨ell,hb,h₁,h₂,h₃,by omega,by omega⟩

end MMS.FG
