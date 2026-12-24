import ConditionalKolmogorov.Names
import ConditionalKolmogorov.Window

namespace ConditionalKolmogorov

open scoped Classical

/-- UNCHECKED. Strict half-block error makes the true gain nearer than every
different integer gain, independently of the tie rule. -/
theorem strictly_nearest_after_scaling {s L a b : ℤ}
    (hL : 0 < L) (h : 2 * |s - L * a| < L) (hne : a ≠ b) :
    |s - L * a| < |s - L * b| := by
  by_contra hc
  have hb : 2 * |s - L * b| < L := by
    have hle := le_of_not_gt hc
    omega
  exact hne (unique_count_in_window s L a b hL h hb)

/-- UNCHECKED. On an all-close catalogue, a positive spurious saving greater
than half a block makes the integer one closer than the true integer zero. -/
theorem zero_not_nearest {s L : ℤ} (hL : 0 < L) (hs : L < 2 * s) :
    |s - L| < |s| := by
  have hspos : 0 ≤ s := by omega
  rw [abs_of_nonneg hspos, abs_lt]
  omega

/-- UNCHECKED. The exceptional targets in prop:names have cardinality below
the short-program bound. The view that spells the prefix can depend on the
target, while its interpreter overhead is fixed. -/
theorem lower_threshold_exception_count
    (U : OptimalComputer) (empty : Str) (views : Finset Str)
    (decoder : Str → Str) (hdecoder : Computable decoder)
    (b M : ℕ) (hbM : b ≤ M)
    (hspell : ∀ B : Str, B.length = M → ∃ v ∈ views, decoder v = B.take b) :
    ∃ c : ℕ, ∀ (u L : ℕ), L < 2 * ((b : ℤ) - (u : ℤ) - (c : ℤ)) →
      ({B : Str | B.length = M ∧
        ∀ v ∈ views, 2 * ((C U.run B empty : ℤ) - C U.run B v) ≤ L} : Set Str).ncard
        < 2 ^ (M - u) := by
  obtain ⟨c,hc⟩ := C_le_of_decodable_prefix_uniform U decoder hdecoder
  refine ⟨c,fun u L hL => ?_⟩
  have hsub :
      {B : Str | B.length = M ∧
        ∀ v ∈ views, 2 * ((C U.run B empty : ℤ) - C U.run B v) ≤ L} ⊆
      {B : Str | B.length = M ∧ C U.run B empty < M - u} := by
    rintro B ⟨hB,hgood⟩
    refine ⟨hB,?_⟩
    obtain ⟨v,hv,hspell'⟩ := hspell B hB
    have hlen := hc B v b hspell'
    rw [hB] at hlen
    have hsave := hgood v hv
    omega
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt (few_fail U empty M u)

/-- UNCHECKED. Above twice the catalogue logarithm, the block sampling
allowance in thm:cardinality is at most a simpler exponentially small term. -/
theorem sampling_allowance_le {q L : ℕ} (hq : q ≤ 2 ^ (L / 2)) :
    (q : ℝ) * L / (2 * 2 ^ (2 * L)) ≤ 1 / (2 * 2 ^ (L / 2)) := by
  have hL : L ≤ 2 ^ L := by
    induction L with
    | zero => simp
    | succ L ih =>
        have hp : 0 < (2 : ℕ)^L := by positivity
        rw [pow_succ]
        omega
  have he : L / 2 + L + L / 2 ≤ 2 * L := by omega
  have hh : q * L * 2 ^ (L/2) ≤ 2 ^ (2*L) := by
    calc
      _ ≤ (2 ^ (L/2) * 2 ^ L) * 2 ^ (L/2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hq hL)
      _ = 2 ^ (L/2 + L + L/2) := by rw [pow_add,pow_add]
      _ ≤ _ := Nat.pow_le_pow_left (by decide) he
  apply (div_le_div_iff₀ (by positivity : 0 < (2 : ℝ) * 2^(2*L))
    (by positivity : 0 < (2 : ℝ) * 2^(L/2))).mpr
  have hr : (q : ℝ) * L * 2 ^ (L / 2) ≤ 2 ^ (2*L) := by exact_mod_cast hh
  nlinarith

/-- UNCHECKED. Both catalogue sizes dominate the number of sources.
The fixed-size inequality is uniform up to both boundary levels. -/
theorem choose_ge_sources (q k : ℕ) (hk : 0 < k) (hq : k < q) : q ≤ q.choose k := by
  induction q generalizing k with
  | zero => omega
  | succ q ih =>
      cases k with
      | zero => omega
      | succ k =>
          by_cases h : k = 0
          · subst k
            simp
          by_cases hb : k+1 = q
          · rw [Nat.choose_succ_succ, hb, Nat.choose_self, add_comm]
            have hc : q ≤ q.choose k := ih k (by omega) (by omega)
            omega
          · rw [Nat.choose_succ_succ]
            have hc : q ≤ q.choose k := ih k (by omega) (by omega)
            have hp : 0 < q.choose (k+1) := Nat.choose_pos (by omega)
            omega

/-- UNCHECKED. A catalogue of K ordinary names plus a possible empty
view fits within the next power of two above K. -/
theorem catalogue_log_budget (K N : ℕ) (hK : 0 < K) (hN : N ≤ K+1) :
    N ≤ 2^(blog K+1) := by
  have h := (pow_blog_le K hK).2
  omega

/-- UNCHECKED. The slack added to the catalogue logarithm gives the
claimed simultaneous tail after the union bound. -/
theorem catalogue_tail_budget (K N s : ℕ) (hK : 0 < K) (hN : N ≤ K+1) :
    (N : ℝ)*2/(2:ℝ)^(blog K+s+2) ≤ 1/(2:ℝ)^s := by
  have h := catalogue_log_budget K N hK hN
  have h' : (N : ℝ) ≤ (2:ℝ)^(blog K+1) := by exact_mod_cast h
  have hpow : (2:ℝ)^(blog K+s+2) = (2:ℝ)^(blog K+1)*2*2^s := by
    rw [show blog K+s+2 = (blog K+1)+1+s by omega,pow_add,pow_add,pow_one]
  rw [hpow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h' (by norm_num : 0 ≤ (2 : ℝ))) (pow_nonneg (by norm_num) s)

/-- UNCHECKED. A single choice of confidence overhead works for both
catalogues. This is the explicit numerical step from the window budget to
strict rounding and the fixed confidence estimate. -/
theorem fixed_confidence_overhead (δ : ℝ) (hδ : 0 < δ) (c : ℕ) :
    ∃ s H : ℕ, ∀ q K N L : ℕ, 0 < K → q ≤ K → N ≤ K+1 → 2*blog K+H ≤ L →
      2*(blog K+s+2+c) < L ∧
      (N : ℝ)*2/(2:ℝ)^(blog K+s+2)+(q : ℝ)*L/(2*(2:ℝ)^(2*L)) < δ := by
  obtain ⟨s,hs⟩ := exists_nat_gt (4/δ)
  have hpow (n : ℕ) : n ≤ 2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ]
        have h : 0 < (2 : ℕ)^n := by positivity
        omega
  have hs' : (4:ℝ)/δ < (2:ℝ)^s := hs.trans_le (by exact_mod_cast hpow s)
  have hδ' : (1:ℝ)/(2:ℝ)^s < δ/4 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h := (div_lt_iff₀ hδ).mp hs'
    nlinarith
  refine ⟨s,2*(s+2+c)+1,?_⟩
  intro q K N L hK hq hN hL
  have hB := pow_blog_le K hK
  have hLS : s ≤ L/2 := by omega
  have hLk : blog K+1 ≤ L/2 := by omega
  have hq' : q ≤ 2^(L/2) := hq.trans (hB.2.le.trans (Nat.pow_le_pow_left (by decide) hLk))
  have hv := sampling_allowance_le hq'
  have ha : (1 : ℝ)/(2*(2:ℝ)^(L/2)) ≤ 1/(2:ℝ)^s := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have hm : (2:ℝ)^s ≤ (2:ℝ)^(L/2) := by
      exact_mod_cast (Nat.pow_le_pow_left (by decide : (1 : ℕ) ≤ 2) hLS)
    linarith
  exact ⟨by omega,by linarith [catalogue_tail_budget K N s hK hN,hv.trans ha]⟩

/-- UNCHECKED. On uniform M-bit targets the exception estimate for
name-spelling translates to the failure probability below threshold. -/
theorem name_spelling_failure_probability (U : OptimalComputer) (empty : Str)
    (views : Finset Str) (decoder : Str → Str) (hdecoder : Computable decoder)
    (b M : ℕ) (hbM : b ≤ M)
    (hspell : ∀ B : Str, B.length = M → ∃ v ∈ views, decoder v = B.take b) :
    ∃ c : ℕ, ∀ u L : ℕ, u ≤ M →
      L < 2*((b : ℤ)-u-c) →
      (({B : Str | B.length = M ∧
        ∀ v ∈ views, 2*((C U.run B empty : ℤ)-C U.run B v) ≤ L} : Set Str).ncard : ℝ) /
        (2:ℝ)^M < 1/(2:ℝ)^u := by
  obtain ⟨c,hc⟩ := lower_threshold_exception_count U empty views decoder hdecoder b M hbM hspell
  refine ⟨c,fun u L hu hL => ?_⟩
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have hcast := hc u L hL
  have hm : (2:ℝ)^(M-u)*(2:ℝ)^u = (2:ℝ)^M := by
    rw [← pow_add,Nat.sub_add_cancel hu]
  rw [← hm,one_mul]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hcast) (by positivity)

end ConditionalKolmogorov
