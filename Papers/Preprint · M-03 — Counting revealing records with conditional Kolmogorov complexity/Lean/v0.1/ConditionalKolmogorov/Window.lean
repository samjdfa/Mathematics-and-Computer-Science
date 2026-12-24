import ConditionalKolmogorov.Tier
import ConditionalKolmogorov.Channels

namespace ConditionalKolmogorov

/-- UNCHECKED. On the simultaneous good event the difference of the two rank
errors lies in the interval with radius equal to the width of their common band
(thm:window). -/
theorem comparison_window {ι : Type*} (complexity logRank : ι → ℤ)
    (t c : ℤ) (hlo : ∀ i, -t ≤ complexity i - logRank i)
    (hhi : ∀ i, complexity i - logRank i ≤ c) (a d : ι) (gain : ℤ)
    (hrank : logRank a - logRank d = gain) :
    |complexity a - complexity d - gain| ≤ t + c := by
  rw [← hrank, abs_le]
  have ha₁ := hlo a
  have ha₂ := hhi a
  have hd₁ := hlo d
  have hd₂ := hhi d
  omega

/-- UNCHECKED. Strictly less than half a block of error identifies a unique
integer count, also when the counts or the observed saving are negative. -/
theorem unique_count_in_window (saving L a b : ℤ) (hL : 0 < L)
    (ha : 2 * |saving - L * a| < L)
    (hb : 2 * |saving - L * b| < L) : a = b := by
  have h₁ := le_abs_self (saving - L * a)
  have h₂ := neg_le_abs (saving - L * a)
  have h₃ := le_abs_self (saving - L * b)
  have h₄ := neg_le_abs (saving - L * b)
  rcases lt_trichotomy a b with hab | hab | hab
  · have hmul := mul_le_mul_of_nonneg_left (show a + 1 ≤ b by omega) hL.le
    rw [mul_add, mul_one] at hmul
    omega
  · exact hab
  · have hmul := mul_le_mul_of_nonneg_left (show b + 1 ≤ a by omega) hL.le
    rw [mul_add, mul_one] at hmul
    omega

/-- UNCHECKED. A tie-inclusive rank within a finite table of masses. -/
noncomputable def endRank {α : Type*} [Fintype α] (p : α → ℝ) (a : α) : ℕ :=
  ((Finset.univ : Finset α).filter fun b => p a ≤ p b).card

/-- UNCHECKED. Independent uniform extensions replicate every member of
each tied probability class, and therefore multiply its end rank. -/
theorem endRank_uniform_extension {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (a : α) (b : β) {r : ℝ} (hr : 0 < r) :
    endRank (fun z : α × β => p z.1 * r) (a, b) =
      endRank p a * Fintype.card β := by
  classical
  have hset : ((Finset.univ : Finset (α × β)).filter
      fun z => p a * r ≤ p z.1 * r) =
      (Finset.univ.filter fun z => p a ≤ p z) ×ˢ (Finset.univ : Finset β) := by
    ext z
    simp [mul_le_mul_right hr]
  unfold endRank
  rw [hset, Finset.card_product, Finset.card_univ]

/-- UNCHECKED. Product posteriors in thm:window have the same common rank
factor. It cancels from the log ranks exactly. -/
theorem log_endRank_difference {R : ℝ} (hR : 0 < R) (a d : ℕ) :
    Real.log ((2 : ℝ) ^ a * R) / Real.log 2 -
      Real.log ((2 : ℝ) ^ d * R) / Real.log 2 = (a : ℝ) - d := by
  rw [Real.log_mul (by positivity) hR.ne', Real.log_mul (by positivity) hR.ne',
    Real.log_pow, Real.log_pow]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  <;> ring

/-- UNCHECKED. Transfer the simultaneous comparison estimate from a
modified finite law. The posterior rank identity and per-view tail estimates
are inputs to this probability step of thm:window. -/
theorem comparison_probability {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (original modified : Ω → ℝ) (hmod : ∀ x, 0 ≤ modified x)
    (ho : ∑ x, original x = 1) (hm : ∑ x, modified x = 1)
    (complexity logRank : Ω → ι → ℤ) (admissible : ι → ι → Prop)
    (gain : ι → ι → ℤ) (t c : ℤ) (ε : ℝ)
    (hrank : ∀ x a d, admissible a d → logRank x a - logRank x d = gain a d)
    (hbad : ∀ i, (∑ x, if ¬ (-t ≤ complexity x i - logRank x i ∧
        complexity x i - logRank x i ≤ c) then modified x else 0) ≤ ε) :
    (∑ x, if ∃ a d, admissible a d ∧
        t + c < |complexity x a - complexity x d - gain a d|
      then original x else 0) ≤
        (Fintype.card ι : ℝ) * ε + variation original modified := by
  classical
  let bad (i : ι) (x : Ω) := ¬ (-t ≤ complexity x i - logRank x i ∧
      complexity x i - logRank x i ≤ c)
  let E (x : Ω) := ∃ a d, admissible a d ∧
    t + c < |complexity x a - complexity x d - gain a d|
  have hsub (x : Ω) : E x → ∃ i, bad i x := by
    rintro ⟨a, d, ha, hf⟩
    by_contra hn
    have hh : ∀ i, -t ≤ complexity x i - logRank x i ∧
        complexity x i - logRank x i ≤ c :=
      fun i => not_not.mp fun h => hn ⟨i, h⟩
    exact (not_lt.mpr (comparison_window _ _ t c (fun i => (hh i).1)
      (fun i => (hh i).2) a d _ (hrank x a d ha))) hf
  have hmodE : (∑ x, if E x then modified x else 0) ≤ (Fintype.card ι : ℝ) * ε := by
    refine le_trans (Finset.sum_le_sum ?_) (catalogue_union_bound modified hmod bad ε hbad)
    intro x _
    by_cases he : E x
    · simp [he, hsub x he]
    · by_cases hb : ∃ i, bad i x <;> simp [he, hb, hmod x]
  have htv := event_difference_le_variation original modified ho hm E
  change (∑ x, if E x then original x else 0) ≤ _
  linarith

/-- UNCHECKED. Fixing a block inserts one supported extension per outcome.
Positive supported atoms exclude all mismatching extensions from the
tie-inclusive rank. -/
theorem endRank_fixed_extension {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (a : α) (b : β) (hp : 0 < p a) :
    endRank (fun z : α × β => if z.2 = b then p z.1 else 0) (a,b) =
      endRank p a := by
  classical
  have he : ((Finset.univ : Finset (α × β)).filter
      fun z => (if (a,b).2 = b then p (a,b).1 else 0) ≤
        if z.2 = b then p z.1 else 0) =
      (Finset.univ.filter fun z => p a ≤ p z) ×ˢ ({b} : Finset β) := by
    ext z
    by_cases hb : z.2 = b <;> simp [hb,not_le.mpr hp]
  unfold endRank
  rw [he,Finset.card_product,Finset.card_singleton,mul_one]

/-- UNCHECKED. Combined fixed and fair extensions of the common posterior.
The rank factor is exact even when some intermediate likelihoods are zero. -/
theorem endRank_middle_fair_fixed {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : α → ℝ) (a : α) (b : β) (c : γ) {u : ℝ} (hu : 0 < u) (hp : 0 < p a) :
    endRank (fun z : (α × β) × γ => if z.2 = c then p z.1.1 * u else 0)
      ((a,b),c) = endRank p a * Fintype.card β := by
  rw [endRank_fixed_extension _ _ _ (mul_pos hp hu)]
  exact endRank_uniform_extension p a b hu

/-- UNCHECKED. End ranks are invariant under any bijection of the supported
positions (permuting blocks or coordinates within a view). -/
theorem endRank_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : β → ℝ) (a : α) :
    endRank (p ∘ e) a = endRank p (e a) := by
  classical
  unfold endRank
  apply Finset.card_bij (fun x _ => e x)
  · simp [Function.comp_def]
  · exact fun x _ y _ h => e.injective h
  · intro y hy
    refine ⟨e.symm y,?_ ,e.apply_symm_apply y⟩
    simpa [Function.comp_def] using hy

end ConditionalKolmogorov
