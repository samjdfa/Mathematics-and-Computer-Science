import MMS.Main
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
/-!
# Theorem 1 in the units of the paper

The main construction uses integers. Here we divide by the common
denominator, quantify over all positive real tolerances and show that
the maximin share is exactly the rational number one. The binary
iterated logarithm is defined by its integer tower thresholds.
-/
namespace MMS.Paper
noncomputable section

theorem tower_ge (n : ℕ) : n ≤ tower n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [tower]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih Nat.lt_two_pow_self)

theorem exists_height (n : ℕ) : ∃ k, n ≤ tower k := ⟨n,tower_ge n⟩

def logStar (n : ℕ) := Nat.find (exists_height n)

theorem spec (n : ℕ) : LogStarSpec n (logStar n) :=
  ⟨Nat.find_spec (exists_height n),
    fun _ hk => lt_of_not_ge (Nat.find_min (exists_height n) hk)⟩

abbrev Utility := Good → ℚ

def total (v : Utility) (l : Bundle) : ℚ := (l.map v).sum

def Profile (n : ℕ) (ε : ℝ) (v : Utility) : Prop :=
  (∀ g < 3*n, 0 < v g ∧ |(v g : ℝ) - 1/3| < ε) ∧
  (∃ p, IsPartition n (3*n) p ∧ ∀ l ∈ p, l.length = 3 ∧ total v l = 1) ∧
  (∀ p, IsPartition n (3*n) p → ∃ l ∈ p, total v l ≤ 1)

def normalize (s : ℤ) (v : Valuation) : Utility := fun g => (v g : ℚ) / (s : ℚ)

theorem total_div (v : Valuation) (s : ℤ) (l : Bundle) :
    total (normalize s v) l = (worth v l : ℚ) / (s : ℚ) := by
  unfold total
  induction l with
  | nil => simp [worth]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,worth,Int.cast_add,add_div]
    rfl

theorem close_real {s z : ℤ} {b : ℕ} (hs : 0 < s) (hb : 0 < b)
    (lo : -(3*s*(1:ℤ)) < (b:ℤ)*(3*z-s))
    (hi : (b:ℤ)*(3*z-s) < 3*s*(1:ℤ)) :
    |(z:ℝ) / (s:ℝ) - 1/3| < 1 / (b:ℝ) := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast hs
  have hq : 0 < (b:ℝ) := by exact_mod_cast hb
  have low : -(3*(s:ℝ)*1) < (b:ℝ)*(3*(z:ℝ)-s) := by exact_mod_cast lo
  have high : (b:ℝ)*(3*(z:ℝ)-s) < 3*(s:ℝ)*1 := by exact_mod_cast hi
  rw [div_sub_div _ _ (ne_of_gt hp) (by norm_num : (3:ℝ) ≠ 0), abs_div,
    abs_of_pos (by positivity : 0 < (s:ℝ)*3),div_lt_div_iff₀ (by positivity) hq,
    ← abs_of_pos hq, ← abs_mul, abs_lt]
  constructor <;> linarith

theorem profile_of_scaled {n b : ℕ} {s : ℤ} {ε : ℝ} {v : Valuation}
    (hs : 0 < s) (hb : 0 < b) (he : 1 / (b:ℝ) < ε)
    (hc : CloseToThird v (3*n) 1 b s) (ht : ExactTriples n (3*n) v s)
    (hm : IsMMS n (3*n) v s) : Profile n ε (normalize s v) := by
  have hp : 0 < (s:ℚ) := by exact_mod_cast hs
  refine ⟨?_,?_,?_⟩
  · intro g hg
    obtain ⟨hz,lo,hi⟩ := hc g hg
    refine ⟨div_pos (by exact_mod_cast hz) hp,?_⟩
    simp only [normalize,Rat.cast_div,Rat.cast_intCast]
    exact (close_real hs hb lo hi).trans he
  · obtain ⟨p,ha,hp'⟩ := ht
    refine ⟨p,ha,?_⟩
    intro l hl
    obtain ⟨hl',hval⟩ := of_decide_eq_true (List.all_eq_true.mp hp' l hl)
    exact ⟨hl',by rw [total_div,hval,div_self hp.ne']⟩
  · intro p ha
    by_contra! h
    apply hm.2 (s+1) (by omega)
    refine ⟨p,ha,(all_iff _ _ _).mpr ?_⟩
    intro l hl
    have hl' := h l hl
    rw [total_div,lt_div_iff₀ hp,one_mul] at hl'
    have hlt : s < worth v l := by exact_mod_cast hl'
    omega

theorem accept_scaled {s : ℤ} (hs : 0 < s) (v : Valuation) (p : Allocation)
    (h : ∀ l ∈ p, 1 ≤ total (normalize s v) l) : allAtLeast v s p = true := by
  apply (all_iff _ _ _).mpr
  intro l hl
  have hw := h l hl
  rw [total_div,le_div_iff₀ (by exact_mod_cast hs : 0 < (s:ℚ)),one_mul] at hw
  exact_mod_cast hw

/-- Theorem 1. An exact partition and the upper bound on every partition
are the two clauses in Profile that say that the MMS equals one. -/
theorem theorem_one (ε : ℝ) (he : 0 < ε) (n : ℕ) (hn : 6 ≤ logStar n) :
    ∃ v₁ v₂ : Utility, Profile n ε v₁ ∧ Profile n ε v₂ ∧
      ∀ p q : Allocation, p.length = n/2 → q.length = n - n/2 →
        validAllocation (3*n) (p ++ q) = true →
        (∀ l ∈ p, 1 ≤ total v₁ l) → (∀ l ∈ q, 1 ≤ total v₂ l) →
        logStar n - 3 ≤ 444 * copyCost (3*n) (p ++ q) := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
  have hb : 0 < k+1 := Nat.succ_pos k
  have he' : 1 / ((k+1:ℕ):ℝ) < ε := by simpa using hk
  obtain ⟨s,v,w,hs,hv,hw,ht,hu,hm,hm',hcost⟩ :=
    MMS.main n (logStar n) 1 (k+1) hn (spec n) (by decide) hb
  refine ⟨normalize s v,normalize s w,profile_of_scaled hs hb he' hv ht hm,
    profile_of_scaled hs hb he' hw hu hm',?_⟩
  intro p q hl hl' ha hp hq
  exact hcost p q ⟨hl,hl',ha,accept_scaled hs v p hp,accept_scaled hs w q hq⟩

end
end MMS.Paper
