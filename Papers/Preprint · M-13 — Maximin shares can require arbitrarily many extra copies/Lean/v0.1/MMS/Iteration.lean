import MMS.RequestRounds

open scoped BigOperators

namespace MMS.Rounding

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

theorem iterate_rounds (agent : I → A) (rank : Request I → ℕ) (r : ℕ) (x : I → ℚ)
    (hx : InBox x) (hunit : ∀ a, ∑ i ∈ Finset.univ.filter (fun i => agent i = a), x i = 1) :
    ∃ y, InBox y ∧
      (∀ a, ∑ i ∈ Finset.univ.filter (fun i => agent i = a), y i = 1) ∧
      4^r*(fractional y).card ≤ 3^r*(fractional x).card ∧
      ∀ k, |prefixMass rank y k - prefixMass rank x k| ≤ 6*(r : ℚ) := by
  induction r generalizing x with
  | zero =>
    exact ⟨x,hx,hunit,by simp,fun _ => by simp⟩
  | succ r ih =>
    obtain ⟨z,hz,hzu,_,hstep,hdrift⟩ := round_requests agent rank x hx hunit
    obtain ⟨y,hy,hyu,hdec,hd⟩ := ih z hz hzu
    refine ⟨y,hy,hyu,?_,?_⟩
    · calc
        4^(r+1) * (fractional y).card =
            4 * (4^r * (fractional y).card) := by ring
        _ ≤ 4 * (3^r * (fractional z).card) := Nat.mul_le_mul_left _ hdec
        _ = 3^r * (4 * (fractional z).card) := by ring
        _ ≤ 3^r * (3 * (fractional x).card) := Nat.mul_le_mul_left _ hstep
        _ = 3^(r+1) * (fractional x).card := by ring
    · intro k
      have hsum : prefixMass rank y k - prefixMass rank x k =
          (prefixMass rank y k - prefixMass rank z k) +
            (prefixMass rank z k - prefixMass rank x k) := by ring
      rw [hsum, Nat.cast_succ]
      exact (abs_add_le _ _).trans (by linarith [hd k,hdrift k])

theorem integral_after_rounds (agent : I → A) (rank : Request I → ℕ) (r : ℕ) (x : I → ℚ)
    (hx : InBox x) (hunit : ∀ a, ∑ i ∈ Finset.univ.filter (fun i => agent i = a), x i = 1)
    (hr : 3^r*(fractional x).card ≤ 4^r) :
    ∃ y, (∀ i, y i = 0 ∨ y i = 1) ∧
      (∀ a, ∑ i ∈ Finset.univ.filter (fun i => agent i = a), y i = 1) ∧
      ∀ k, |prefixMass rank y k - prefixMass rank x k| ≤ 6*(r : ℚ) := by
  obtain ⟨y,hy,hyu,hshrink,hdrift⟩ := iterate_rounds agent rank r x hx hunit
  have hc : (fractional y).card ≤ 1 := by
    have h := hshrink.trans hr
    have h' : 4^r*(fractional y).card ≤ 4^r * 1 := by simpa using h
    exact Nat.le_of_mul_le_mul_left h' (by positivity)
  have hempty : fractional y = ∅ := by
    by_contra H
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr H
    have hactive : 0 < ((fractional y).image agent).card :=
      Finset.card_pos.mpr ⟨agent i,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩
    have hbound := fractional_agent_bound agent y hy hyu
    omega
  refine ⟨y,?_,hyu,hdrift⟩
  intro i
  have hi := hy i
  have hn : ¬ (0 < y i ∧ y i < 1) := by
    intro hh
    have he : i ∈ fractional y := by simpa [fractional] using hh
    simpa [hempty] using he
  by_cases h : y i = 0
  · exact Or.inl h
  · right
    have hp : 0 < y i := lt_of_le_of_ne hi.1 h.symm
    by_contra h'
    exact hn ⟨hp,lt_of_le_of_ne hi.2 h'⟩

/-- Initial sparse rank equations. The chosen rows preserve each
agent's total and each rank total, and thus every rank prefix. -/
theorem initial_sparse (agent : I → A) (rank : Request I → ℕ) (m : ℕ)
    (hrank : ∀ r, rank r < m) (x : I → ℚ) (hx : InBox x) :
    ∃ y, InBox y ∧ (fractional y).card ≤ Fintype.card A + m ∧
      (∀ a, (∑ i ∈ Finset.univ.filter (fun i => agent i = a), y i) =
        ∑ i ∈ Finset.univ.filter (fun i => agent i = a), x i) ∧
      ∀ k, prefixMass rank y k = prefixMass rank x k := by
  classical
  let table : (A ⊕ Fin m) → I → ℚ := Sum.elim (fun a i => if agent i = a then 1 else 0)
    (fun r i => ∑ j : Fin 3, if rank (i,j) = r.val then 1 else 0)
  obtain ⟨y,hy,ht,_,hcard⟩ := sparse_weights table x hx
  have hcard' : (fractional y).card ≤ Fintype.card A + m := by simpa using hcard
  refine ⟨y,hy,hcard',?_,?_⟩
  · intro a
    have h := congrFun ht (Sum.inl a)
    simpa only [totals,table,Sum.elim_inl,ite_mul,one_mul,zero_mul,Finset.sum_filter] using h
  · intro k
    have hsplit (w : I → ℚ) :
        prefixMass rank w k = ∑ r : Fin m, if r.val ≤ k then totals table w (Sum.inr r) else 0 := by
      let f (r : Fin m) (p : Request I) : ℚ :=
        if r.val ≤ k ∧ rank p = r.val then w p.1 else 0
      have h₁ : (∑ r : Fin m, if r.val ≤ k then totals table w (Sum.inr r) else 0) =
          ∑ r : Fin m, ∑ p : Request I, f r p := by
        apply Finset.sum_congr rfl
        intro r _
        by_cases h : r.val ≤ k
        · rw [if_pos h, Fintype.sum_prod_type]
          simp only [totals, table, Sum.elim_inr, Finset.sum_mul, ite_mul, one_mul, zero_mul,
            f, h, true_and]
        · simp [f,h]
      rw [h₁, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      let r₀ : Fin m := ⟨rank p, hrank p⟩
      have h := Finset.sum_eq_single r₀ (f := fun r => f r p) (s := Finset.univ)
        (fun r _ hr => by
          have hn : rank p ≠ r.val := fun he => hr (Fin.ext he.symm)
          simp [f,hn])
        (fun h => (h (Finset.mem_univ r₀)).elim)
      simpa only [prefixMass, f, r₀, and_true] using h.symm
    rw [hsplit y, hsplit x, ht]

end MMS.Rounding
