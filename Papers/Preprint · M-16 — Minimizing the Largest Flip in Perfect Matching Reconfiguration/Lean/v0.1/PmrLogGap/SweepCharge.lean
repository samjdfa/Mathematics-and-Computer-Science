import PmrLogGap.BoundaryGluing

open scoped BigOperators

namespace PmrLogGap.Boundary

def harmonic (T : ℕ) : ℚ :=
  ∑ j ∈ Finset.range T, 1/((j:ℚ)+1)

def cumulative (a : ℕ → ℚ) (t : ℕ) : ℚ :=
  ∑ j ∈ Finset.range t, a j

/-- Discrete summation by parts bounds the harmonic-weighted bins
by the largest prefix density. -/
theorem harmonic_density (a : ℕ → ℚ) (T : ℕ) (M : ℚ)
    (hPre : ∀ t ≤ T, cumulative a t ≤ M*t) :
    (∑ j ∈ Finset.range T, a j/((j:ℚ)+1)) ≤ M*harmonic T := by
  have aux (t : ℕ) (ht : t ≤ T) :
      (∑ j ∈ Finset.range t, a j/((j:ℚ)+1)) ≤
        cumulative a t/(t:ℚ)+M*(harmonic t-1) ∨ t = 0 := by
    induction t with
    | zero => exact Or.inr rfl
    | succ t ih =>
      apply Or.inl
      cases t with
      | zero => simp [cumulative,harmonic]
      | succ t =>
        have tp : 0 < ((t+1:ℕ):ℚ) := by positivity
        have tq : 0 < ((t+1:ℕ):ℚ)+1 := by positivity
        let S := cumulative a (t+1)
        have hS := hPre (t+1) (by omega)
        have hstep : S/((t+1:ℕ):ℚ) - S/(((t+1:ℕ):ℚ)+1) ≤
            M/(((t+1:ℕ):ℚ)+1) := by
          apply (le_div_iff₀ tq).mpr
          have hdiv : S/((t+1:ℕ):ℚ) ≤ M := (div_le_iff₀ tp).mpr hS
          calc
            _ = S/((t+1:ℕ):ℚ) := by field_simp; ring
            _ ≤ M := hdiv
        have hi := (ih (by omega)).resolve_right (Nat.succ_ne_zero _)
        rw [Finset.sum_range_succ]
        unfold cumulative harmonic at *
        rw [Finset.sum_range_succ,Finset.sum_range_succ]
        push_cast at *
        dsimp [S] at hstep
        ring_nf at hstep hi ⊢
        linarith
  by_cases hT : T = 0
  · simp [hT,harmonic]
  · have hp : (0:ℚ) < T := by exact_mod_cast Nat.pos_of_ne_zero hT
    have hC := (div_le_iff₀ hp).mpr (hPre T le_rfl)
    have h := (aux T le_rfl).resolve_right hT
    linarith

variable {I : Type*} [DecidableEq I]

/-- When s is positive, this is the index j−1 of the manuscript's
bin j=ceil(s/u). Its predecessor and successor bounds are exact. -/
theorem charge_bin_bounds (s u : ℕ) (hs : 0 < s) (hu : 0 < u) :
    u*((s-1)/u) < s ∧ s ≤ u*(((s-1)/u)+1) := by
  have hr := Nat.mod_add_div (s-1) u
  have hm := Nat.mod_lt (s-1) hu
  rw [Nat.mul_succ]
  omega

/-- The grouped charges choose a cut parameter with the manuscript's
strict bound S(t)/t > m/(4 z H_T). The hypotheses on the bins are
the two inequalities for ceil(s/u). -/
theorem sweep_charge_bound (levels : Finset I) (s Δ bin : I → ℕ) (u T : ℕ)
    (z : ℚ) (hu : 0 < u) (hT : 0 < T) (hz : 0 < z) (hZT : 2*z ≤ T)
    (hΔ : ∀ i ∈ levels, Δ i ≤ u ∧ Δ i ≤ s i)
    (hbin : ∀ i ∈ levels, 0 < s i → u*bin i < s i ∧ s i ≤ u*(bin i+1))
    (hMore : (∑ i ∈ levels, (s i:ℚ))/z < ∑ i ∈ levels, (Δ i:ℚ)) :
    ∃ t, 1 ≤ t ∧ t ≤ T ∧
      (∑ i ∈ levels.filter (fun i => 0 < s i ∧ s i ≤ u*t), (s i:ℚ))/(t:ℚ) >
        (∑ i ∈ levels, (s i:ℚ))/(4*z*harmonic T) := by
  classical
  let m := ∑ i ∈ levels, (s i:ℚ)
  let a (j : ℕ) := ∑ i ∈ levels.filter (fun i => 0 < s i ∧ bin i = j), (s i:ℚ)
  have hPrefix (t : ℕ) : cumulative a t =
      ∑ i ∈ levels.filter (fun i => 0 < s i ∧ s i ≤ u*t), (s i:ℚ) := by
    unfold cumulative a
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    by_cases hsi : 0 < s i
    · have hh := hbin i hi hsi
      have he : bin i < t ↔ s i ≤ u*t := by
        constructor
        · intro h
          exact hh.2.trans (Nat.mul_le_mul_left u (by omega))
        · intro h
          by_contra hn
          have hp := Nat.mul_le_mul_left u (show t ≤ bin i by omega)
          omega
      by_cases hIt : bin i < t
      · rw [if_pos ⟨hsi,he.mp hIt⟩,Finset.sum_eq_single (bin i)]
        · simp [hsi]
        · intro j _ hj
          simp [hj.symm]
        · exact fun h => (h (Finset.mem_range.mpr hIt)).elim
      · rw [if_neg (fun h => hIt (he.mpr h.2))]
        exact Finset.sum_eq_zero (fun j hj => if_neg (fun h => hIt (h.2.symm ▸ Finset.mem_range.mp hj)))
    · simp [hsi]
  have hpoint (i : I) (hi : i ∈ levels) (hs : 0 < s i) :
      (Δ i:ℚ) ≤ 2*(s i:ℚ)/((bin i:ℚ)+1) := by
    have hpos : 0 < (bin i:ℚ)+1 := by positivity
    apply (le_div_iff₀ hpos).mpr
    have h := hΔ i hi
    by_cases hzero : bin i = 0
    · have h' : (Δ i:ℚ) ≤ s i := by exact_mod_cast h.2
      simp [hzero]
      linarith
    · have h' : Δ i*(bin i+1) ≤ 2*s i := by
        calc
          Δ i*(bin i+1) ≤ u*(bin i+1) := Nat.mul_le_mul_right _ h.1
          _ ≤ u*(2*bin i) := Nat.mul_le_mul_left _ (by omega)
          _ = 2*(u*bin i) := by ring
          _ ≤ 2*s i := Nat.mul_le_mul_left 2 (hbin i hi hs).1.le
      exact_mod_cast h'
  let small := levels.filter (fun i => 0 < s i ∧ bin i < T)
  let large := levels \ small
  have hSmall :
      (∑ i ∈ small, (Δ i:ℚ)) ≤ 2*(∑ j ∈ Finset.range T, a j/((j:ℚ)+1)) := by
    calc
      _ ≤ ∑ i ∈ small, 2*(s i:ℚ)/((bin i:ℚ)+1) :=
        Finset.sum_le_sum (fun i hi => hpoint i (Finset.mem_filter.mp hi).1
          (Finset.mem_filter.mp hi).2.1)
      _ = _ := by
        rw [Finset.mul_sum]
        unfold a
        simp only [Finset.sum_div,Finset.mul_sum,Finset.sum_filter]
        rw [Finset.sum_comm]
        simp only [ite_div,zero_div,mul_ite,mul_zero,mul_div_assoc]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        by_cases hs : 0 < s i ∧ bin i < T
        · simp only [small,Finset.sum_filter] at *
          rw [if_pos hs,Finset.sum_eq_single (bin i)]
          · simp [hs.1]
          · intro j _ hj
            simp [hj.symm]
          · exact fun he => (he (Finset.mem_range.mpr hs.2)).elim
        · rw [show (if 0 < s i ∧ bin i < T then 2*(s i:ℚ)/((bin i:ℚ)+1) else 0) = 0 from if_neg hs]
          symm
          apply Finset.sum_eq_zero
          intro j hj
          exact if_neg (fun he => hs ⟨he.1,he.2.symm ▸ Finset.mem_range.mp hj⟩)
  have hLarge : (∑ i ∈ large, (Δ i:ℚ)) ≤ m/(2*z) := by
    have ht : (0:ℚ) < T := by exact_mod_cast hT
    have hLocal (i : I) (hi : i ∈ large) : (Δ i:ℚ) ≤ (s i:ℚ)/T := by
      have hi' := Finset.mem_sdiff.mp hi
      by_cases hs : 0 < s i
      · have hn : T ≤ bin i := by
          by_contra he
          exact hi'.2 (Finset.mem_filter.mpr ⟨hi'.1,hs,by omega⟩)
        have h' : Δ i*T ≤ s i :=
          ((Nat.mul_le_mul_right T (hΔ i hi'.1).1).trans
            (Nat.mul_le_mul_left u hn)).trans (hbin i hi'.1 hs).1.le
        exact (le_div_iff₀ ht).mpr (by exact_mod_cast h')
      · have hzero : Δ i = 0 := by have := (hΔ i hi'.1).2; omega
        simp [hzero]
        positivity
    calc
      _ ≤ ∑ i ∈ large, (s i:ℚ)/T := Finset.sum_le_sum hLocal
      _ ≤ ∑ i ∈ levels, (s i:ℚ)/T := Finset.sum_le_sum_of_subset_of_nonneg
        Finset.sdiff_subset (fun _ _ _ => by positivity)
      _ ≤ m/(2*z) := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_left (by dsimp [m]; positivity) (by positivity) hZT
  let choices := (Finset.range T).image Nat.succ
  obtain ⟨t,ht,hMax⟩ := Finset.exists_max_image choices
    (fun t => cumulative a t/(t:ℚ))
    (show choices.Nonempty from ⟨1,Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr hT,rfl⟩⟩)
  have ht' : 1 ≤ t ∧ t ≤ T := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨by omega,by have := Finset.mem_range.mp hi; omega⟩
  let M := cumulative a t/(t:ℚ)
  have hH := harmonic_density a T M (by
    intro j hj
    by_cases h0 : j = 0
    · simp [h0,cumulative]
    · have hm : j ∈ choices := Finset.mem_image.mpr
        ⟨j-1,Finset.mem_range.mpr (by omega),by omega⟩
      apply (div_le_iff₀ (show (0:ℚ)<j by exact_mod_cast Nat.pos_of_ne_zero h0)).mp
      exact hMax j hm)
  have hSplit : (∑ i ∈ small, (Δ i:ℚ))+(∑ i ∈ large, (Δ i:ℚ)) =
      ∑ i ∈ levels, (Δ i:ℚ) := by
    rw [← Finset.sum_union]
    · rw [Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    · exact Finset.disjoint_left.mpr (fun i hi hj => (Finset.mem_sdiff.mp hj).2 hi)
  have hHalf : m/(2*z) + m/(2*z) = m/z := by field_simp; ring
  have hHpos : 0 < harmonic T := by
    unfold harmonic
    apply Finset.sum_pos'
    · intro i _
      positivity
    · exact ⟨0,Finset.mem_range.mpr hT,by norm_num⟩
  refine ⟨t,ht'.1,ht'.2,?_⟩
  rw [← hPrefix]
  change m/(4*z*harmonic T) < M
  apply (div_lt_iff₀ (by positivity)).mpr
  have hMain : m/(2*z) < 2*(M*harmonic T) := by
    change m/z < _ at hMore
    rw [← hSplit,← hHalf] at hMore
    linarith
  have hm := (div_lt_iff₀ (show (0:ℚ) < 2*z by positivity)).mp hMain
  linear_combination hm

end PmrLogGap.Boundary
