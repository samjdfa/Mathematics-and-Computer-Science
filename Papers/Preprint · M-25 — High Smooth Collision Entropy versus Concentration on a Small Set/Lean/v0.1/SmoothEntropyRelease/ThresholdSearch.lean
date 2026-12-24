import SmoothEntropyRelease.CountingQueries

namespace SmoothEntropyRelease

/-- Maintain a false lower endpoint and a true upper endpoint. After
each query, retain the half interval justified by that answer. -/
def firstTrueSearch (P : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, hi => (lo, hi)
  | k + 1, lo, hi =>
      if hi ≤ lo + 1 then (lo, hi)
      else
        let mid := (lo + hi) / 2
        if P mid then firstTrueSearch P k lo mid else firstTrueSearch P k mid hi

/-- There are at most k midpoint queries. A bracket of width at most
2^k shrinks to adjacent endpoints even without global monotonicity. -/
theorem firstTrueSearch_spec (P : ℕ → Bool) (k lo hi : ℕ)
    (hlo : P lo = false) (hhi : P hi = true)
    (hord : lo < hi) (hwidth : hi - lo ≤ 2 ^ k) :
    let p := firstTrueSearch P k lo hi
    lo ≤ p.1 ∧ p.2 ≤ hi ∧ p.2 = p.1 + 1 ∧ P p.1 = false ∧ P p.2 = true := by
  induction k generalizing lo hi with
  | zero =>
      simp only [pow_zero] at hwidth
      exact ⟨le_rfl, le_rfl, by omega, hlo, hhi⟩
  | succ k ih =>
      by_cases hnear : hi ≤ lo + 1
      · simp [firstTrueSearch, hnear, show hi = lo + 1 by omega, hlo, hhi]
      · let mid := (lo + hi) / 2
        have hlm : lo < mid := by dsimp [mid]; omega
        have hmh : mid < hi := by dsimp [mid]; omega
        have hp := pow_succ 2 k
        have hlow : mid - lo ≤ 2 ^ k := by dsimp [mid]; omega
        have hhigh : hi - mid ≤ 2 ^ k := by dsimp [mid]; omega
        cases hm : P mid with
        | false =>
            obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ih mid hi hm hhi hmh hhigh
            simpa [firstTrueSearch, hnear, mid, hm] using
              (show lo ≤ (firstTrueSearch P k mid hi).1 ∧
                (firstTrueSearch P k mid hi).2 ≤ hi ∧
                (firstTrueSearch P k mid hi).2 = (firstTrueSearch P k mid hi).1 + 1 ∧
                P (firstTrueSearch P k mid hi).1 = false ∧
                P (firstTrueSearch P k mid hi).2 = true from
                  ⟨hlm.le.trans h₁, h₂, h₃, h₄, h₅⟩)
        | true =>
            obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ih lo mid hlo hm hlm hlow
            simpa [firstTrueSearch, hnear, mid, hm] using
              (show lo ≤ (firstTrueSearch P k lo mid).1 ∧
                (firstTrueSearch P k lo mid).2 ≤ hi ∧
                (firstTrueSearch P k lo mid).2 = (firstTrueSearch P k lo mid).1 + 1 ∧
                P (firstTrueSearch P k lo mid).1 = false ∧
                P (firstTrueSearch P k lo mid).2 = true from
                  ⟨h₁, h₂.trans hmh.le, h₃, h₄, h₅⟩)

/-- With a monotone cutoff predicate, the two endpoints found by the
query procedure are exactly the last false and first true integers. -/
theorem firstTrueSearch_cutoff (P : ℕ → Bool) (k lo hi : ℕ)
    (mono : ∀ a b, a ≤ b → P a = true → P b = true)
    (hlo : P lo = false) (hhi : P hi = true)
    (hord : lo < hi) (hwidth : hi - lo ≤ 2 ^ k) :
    let p := firstTrueSearch P k lo hi
    ∀ i, P i = true ↔ p.2 ≤ i := by
  intro p i
  obtain ⟨_, _, hnext, hfalse, htrue⟩ := firstTrueSearch_spec P k lo hi hlo hhi hord hwidth
  change p.2 = p.1 + 1 at hnext
  change P p.1 = false at hfalse
  change P p.2 = true at htrue
  constructor
  · intro h
    by_contra! hn
    have he := mono i p.1 (by omega) h
    rw [he] at hfalse
    contradiction
  · intro hi
    exact mono p.2 i hi htrue

/-- The padded strict-majority test for an upper threshold on a count. -/
theorem padded_cutoff_count {S h K : ℕ} (hh : h ≤ S) :
    S < (S - h) + (K + 1) ↔ h ≤ K := by omega

/-- Convert strict majority to tie-accepting majority using the
selector branch that accepts precisely half minus one seeds. -/
theorem strict_to_tie_majority {half A : ℕ} (h : 0 < half) :
    2 * half ≤ A + (half - 1) ↔ half < A := by omega

end SmoothEntropyRelease
