/-
The program-length tail (M-03, Appendix A, proof of Theorem `th:overlap`, last
paragraph).

"At a fixed view `v`, at most `2^j` targets have shortest program length `j`.
Those with `j < − log Pr(b | v) − t` each have mass less than `2^{−j−t}`.
Summing over the possible lengths bounds this tail by `(M + c₄ + 1) 2^{−t}`."

A law on the targets is given by real weights `w`.  The event is first written
multiplicatively, `w B · 2^{C(B|v)+t} < 1`, which is exactly the condition
`j < − log₂ w B − t` for positive weights (`pow_mul_mass_of_tail_le` recognises
it).  The bound needs the coding half of Lemma `lem:tier`,
`C(B | v) ≤ |B| + c`, to know that only the levels `0, …, M + c` occur.

STATUS: UNCHECKED — this file has not been compiled (the session has no shell).
-/
import Mathlib
import ConditionalKolmogorov.Counting

namespace ConditionalKolmogorov

open scoped Classical

/-- **At most `2^j` targets have shortest program length `j`**: they are printed
by programs of length `j`, and there are `2^j` such programs. -/
lemma card_filter_level_le (U : OptimalComputer) (v : Str) (j : ℕ) (E : Finset Str) :
    (E.filter fun B => C U.run B v = j).card ≤ 2 ^ j := by
  -- every such target is the output of a program of length `j`
  have hsub : (E.filter fun B => C U.run B v = j) ⊆
      (exact j).image (fun p => (U.run p v).getD "") := by
    intro B hB
    obtain ⟨p, hr, hlen⟩ := exists_program (printable U B v)
    rw [(Finset.mem_filter.mp hB).2] at hlen
    exact Finset.mem_image.mpr ⟨p, mem_exact.mpr hlen.symm, by simp [hr]⟩
  calc (E.filter fun B => C U.run B v = j).card ≤
      ((exact j).image (fun p => (U.run p v).getD "")).card := Finset.card_le_card hsub
    _ ≤ (exact j).card := Finset.card_image_le
    _ = 2 ^ j := card_exact j

/-- **One level.**  If every target of `E` is light (`2^t` times its weight is
below `2^{−C(B|v)}`), the targets of `E` of program length `j` carry total
weight at most `2^j · 2^{−j−t}`. -/
lemma level_mass_le (U : OptimalComputer) (v : Str) (w : Str → ℝ) {t : ℕ} (E : Finset Str)
    (hlight : ∀ B ∈ E, (2 : ℝ) ^ t * w B < ((2 : ℝ) ^ (C U.run B v))⁻¹) (j : ℕ) :
    ∑ B ∈ E, (if C U.run B v = j then (2 : ℝ) ^ t * w B else 0) ≤ 1 := by
  calc ∑ B ∈ E, (if C U.run B v = j then (2 : ℝ) ^ t * w B else 0) =
      ∑ B ∈ E.filter (fun B => C U.run B v = j), (2 : ℝ) ^ t * w B :=
      (Finset.sum_filter E (fun B => C U.run B v = j) (fun B => (2 : ℝ) ^ t * w B)).symm
    _ ≤ ∑ B ∈ E.filter (fun B => C U.run B v = j), ((2 : ℝ) ^ j)⁻¹ :=
      Finset.sum_le_sum fun B hB => by rw [(Finset.mem_filter.mp hB).2]
    _ = ((2 : ℝ) ^ j)⁻¹ * ((E.filter (fun B => C U.run B v = j)).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ 1 := by
      calc ((2 : ℝ) ^ j)⁻¹ * ((E.filter (fun B => C U.run B v = j)).card : ℝ) ≤
          ((2 : ℝ) ^ j)⁻¹ * ((2 ^ j : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_level_le U v j E))
            (by positivity)
        _ = 1 := by
          push_cast
          exact inv_mul_cancel₀ (ne_of_gt (pow_pos (by norm_num) j))

/-- **The light tail** (proof of Theorem `th:overlap`): the total weight of the
targets with `w B · 2^{C(B|v)+t} < 1`, multiplied by `2^t`, is at most
`M + c + 1` — at level `j` at most `2^j` targets of weight below `2^{−j−t}`,
and `C(B | v)` ranges over `0, …, M + c`. -/
theorem pow_mul_mass_of_light_le (U : OptimalComputer) (v : Str) {M t c : ℕ}
    (hc : ∀ B : Str, C U.run B v ≤ B.length + c) (w : Str → ℝ) :
    (2 : ℝ) ^ t *
      ∑ B ∈ (exact M).filter (fun B => w B * (2 : ℝ) ^ (C U.run B v + t) < 1), w B ≤
      M + c + 1 := by
  classical
  -- a light target: `2^t` times its weight is below `2^{-C}`
  have hlight : ∀ B ∈ (exact M).filter (fun B => w B * (2 : ℝ) ^ (C U.run B v + t) < 1),
      (2 : ℝ) ^ t * w B < ((2 : ℝ) ^ (C U.run B v))⁻¹ := by
    intro B hB
    have hB' := (Finset.mem_filter.mp hB).2
    have hpos : 0 < (2 : ℝ) ^ (C U.run B v) := pow_pos (by norm_num) _
    -- multiply both sides of `w B * 2^{C + t} < 1` by `2^{-C}`
    refine (mul_lt_mul_right hpos).mp ?_
    rw [inv_mul_cancel₀ (ne_of_gt hpos)]
    calc (2 : ℝ) ^ t * w B * (2 : ℝ) ^ (C U.run B v) =
        w B * (2 : ℝ) ^ (C U.run B v + t) := by rw [pow_add]; ring
      _ < 1 := hB'
  -- split the mass by program length; only the levels `0, …, M + c` occur
  have hsplit : (2 : ℝ) ^ t *
        ∑ B ∈ (exact M).filter (fun B => w B * (2 : ℝ) ^ (C U.run B v + t) < 1), w B =
      ∑ j ∈ range (M + c + 1), ∑ B ∈ (exact M).filter (fun B => w B * (2 : ℝ) ^ (C U.run B v + t) < 1),
        (if C U.run B v = j then (2 : ℝ) ^ t * w B else 0) := by
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun B hB => ?_) Finset.sum_comm
    intro B hB
    have hlen : B.length = M := mem_exact.mp (Finset.mem_filter.mp hB).1
    have hmem : C U.run B v ∈ range (M + c + 1) := by
      rw [Finset.mem_range]
      have hle := hc B
      rw [hlen] at hle
      omega
    rw [Finset.sum_ite_eq (range (M + c + 1)) (C U.run B v) (fun j => (2 : ℝ) ^ t * w B),
      if_pos hmem]
  calc (2 : ℝ) ^ t *
        ∑ B ∈ (exact M).filter (fun B => w B * (2 : ℝ) ^ (C U.run B v + t) < 1), w B =
      ∑ j ∈ range (M + c + 1), ∑ B ∈ (exact M).filter (fun B => w B * (2 : ℝ) ^ (C U.run B v + t) < 1),
        (if C U.run B v = j then (2 : ℝ) ^ t * w B else 0) := hsplit
    _ ≤ ∑ j ∈ range (M + c + 1), 1 :=
      Finset.sum_le_sum fun j _ => level_mass_le U v w _ hlight j
    _ = M + c + 1 := by simp

/-- **The tail bound in logarithmic form**: for nonnegative weights, the total
weight of the targets with `C(B | v) + t < − log₂ w B`, multiplied by `2^t`, is
at most `M + c + 1`. -/
theorem pow_mul_mass_of_tail_le (U : OptimalComputer) (v : Str) {M t c : ℕ}
    (hc : ∀ B : Str, C U.run B v ≤ B.length + c) (w : Str → ℝ) (hw0 : ∀ B, 0 ≤ w B) :
    (2 : ℝ) ^ t *
      ∑ B ∈ (exact M).filter (fun B => Real.logb 2 (w B) < -((C U.run B v : ℝ) + t)), w B ≤
      M + c + 1 := by
  classical
  -- the logarithmic event is contained in the multiplicative one
  have hsub : ∀ B ∈ (exact M).filter (fun B => Real.logb 2 (w B) < -((C U.run B v : ℝ) + t)),
      w B * (2 : ℝ) ^ (C U.run B v + t) < 1 := by
    intro B hB
    have hlog := (Finset.mem_filter.mp hB).2
    -- a target of weight at most zero is not in the tail
    have hpos : 0 < w B := by
      rcases lt_or_le 0 (w B) with h | h
      · exact h
      · rw [Real.logb_eq_zero_of_nonpos h] at hlog
        have hnn : (0 : ℝ) ≤ (C U.run B v : ℝ) + t := by positivity
        linarith
    -- `w B < 2^{-(C + t)}`
    have hlt : w B < (2 : ℝ) ^ (-(((C U.run B v + t : ℕ) : ℝ))) := by
      refine (Real.logb_lt_iff hpos (by norm_num)).mp ?_
      push_cast
      exact hlog
    have heq : (2 : ℝ) ^ (-(((C U.run B v + t : ℕ) : ℝ))) *
        (2 : ℝ) ^ (((C U.run B v + t : ℕ) : ℝ)) = 1 := by
      rw [← Real.rpow_add, neg_add_cancel, Real.rpow_zero]
    have hlt2 : w B * (2 : ℝ) ^ (((C U.run B v + t : ℕ) : ℝ)) <
        (2 : ℝ) ^ (-(((C U.run B v + t : ℕ) : ℝ))) * (2 : ℝ) ^ (((C U.run B v + t : ℕ) : ℝ)) :=
      (mul_lt_mul_right (by positivity)).mpr hlt
    rwa [heq, Real.rpow_of_nat] at hlt2
  have hinc : ((exact M).filter (fun B => Real.logb 2 (w B) < -((C U.run B v : ℝ) + t))).filter
      (fun B => w B * (2 : ℝ) ^ (C U.run B v + t) < 1) ⊆
      (exact M).filter (fun B => w B * (2 : ℝ) ^ (C U.run B v + t) < 1) := by
    intro B hB
    obtain ⟨h1, -⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, hsub B h1⟩
  have hle : ∑ B ∈ (exact M).filter (fun B => Real.logb 2 (w B) < -((C U.run B v : ℝ) + t)), w B ≤
      ∑ B ∈ (exact M).filter (fun B => w B * (2 : ℝ) ^ (C U.run B v + t) < 1), w B :=
    le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      (Finset.sum_le_sum_of_subset hinc)
  have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ t := pow_nonneg (by norm_num) t
  exact le_trans (mul_le_mul_of_nonneg_left hle hpos2)
    (pow_mul_mass_of_light_le U v hc w)

end ConditionalKolmogorov
