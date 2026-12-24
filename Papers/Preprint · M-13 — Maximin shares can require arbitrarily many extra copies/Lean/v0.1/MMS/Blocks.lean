import MMS.Fractional

open scoped BigOperators

namespace MMS.Rounding

variable {I A : Type*}

def mass (w : I → ℚ) (l : List I) : ℚ := (l.map w).sum

private theorem mass_append (w : I → ℚ) (s t : List I) :
    mass w (s ++ t) = mass w s + mass w t := by simp [mass]

private theorem mass_abs_le (d : I → ℚ) (hd : ∀ i, |d i| ≤ 1) (l : List I) :
    |mass d l| ≤ (l.length : ℚ) := by
  induction l with
  | nil => simp [mass]
  | cons x xs ih =>
    change |d x + mass d xs| ≤ ((xs.length+1 : ℕ) : ℚ)
    rw [Nat.cast_add, Nat.cast_one]
    exact (abs_add_le _ _).trans (by linarith [hd x])

private theorem block_prefix_bound (d : I → ℚ) (hd : ∀ i, |d i| ≤ 1)
    (l : List I) (hl : l.length ≤ 12) (hz : mass d l = 0) (k : ℕ) :
    |mass d (l.take k)| ≤ 6 := by
  have hs := mass_append d (l.take k) (l.drop k)
  rw [List.take_append_drop, hz] at hs
  have ht : mass d (l.take k) = -mass d (l.drop k) := by linarith
  by_cases hk : k ≤ 6
  · exact (mass_abs_le d hd _).trans (by
      exact_mod_cast (show (l.take k).length ≤ 6 by simp [List.length_take]; omega))
  · rw [ht, abs_neg]
    exact (mass_abs_le d hd _).trans (by
      exact_mod_cast (show (l.drop k).length ≤ 6 by simp [List.length_drop]; omega))

/-- A request prefix cuts at most one block. Preserved block sums
and the shorter side of that block give exactly the bound six. -/
theorem prefix_change_le_six (d : I → ℚ) (hd : ∀ i, |d i| ≤ 1)
    (blocks : List (List I)) (hlen : ∀ b ∈ blocks, b.length ≤ 12)
    (hzero : ∀ b ∈ blocks, mass d b = 0) (k : ℕ) :
    |mass d (blocks.flatten.take k)| ≤ 6 := by
  induction blocks generalizing k with
  | nil => norm_num [mass]
  | cons b bs ih =>
    have hb := hlen b (by simp)
    have hz := hzero b (by simp)
    change |mass d ((b ++ bs.flatten).take k)| ≤ 6
    by_cases hk : k ≤ b.length
    · rw [List.take_append_of_le_length hk]
      exact block_prefix_bound d hd b hb hz k
    · have hk' := le_of_not_ge hk
      rw [List.take_append_of_length_le hk', mass_append, hz, zero_add]
      exact ih (fun b h => hlen b (List.mem_cons_of_mem _ h))
        (fun b h => hzero b (List.mem_cons_of_mem _ h)) (k-b.length)

/-- If the block sums for all completed blocks are preserved and each
fractional variable made three requests, conservation of the total
fractional weight forces the final short block to be preserved as well. -/
theorem last_block_preserved [DecidableEq I] (d : I → ℚ) (vars : List I)
    (blocks : List (List I)) (last : List I)
    (hzero : mass d vars = 0)
    (hfull : ∀ b ∈ blocks, mass d b = 0)
    (hocc : List.Perm (blocks.flatten ++ last) (vars ++ vars ++ vars)) :
    mass d last = 0 := by
  have hmain : mass d blocks.flatten = 0 := by
    induction blocks with
    | nil => rfl
    | cons b bs ih =>
      change mass d (b ++ bs.flatten) = 0
      rw [mass_append, hfull b (by simp), ih (fun b hb => hfull b (List.mem_cons_of_mem _ hb)),
        add_zero]
  have he : mass d (blocks.flatten ++ last) = mass d (vars ++ vars ++ vars) :=
    (hocc.map d).sum_eq
  simpa [mass_append, hmain, hzero] using he

section Fractions

variable [Fintype I] [DecidableEq A]

private theorem at_least_two_on_fractional_agent (agent : I → A) (x : I → ℚ)
    (hx : InBox x) (hunit : ∀ a, ∑ i ∈ (Finset.univ.filter fun i => agent i = a), x i = 1)
    (a : A) (ha : a ∈ (fractional x).image agent) :
    2 ≤ ((fractional x).filter fun i => agent i = a).card := by
  classical
  obtain ⟨i,hi,hea⟩ := Finset.mem_image.mp ha
  have hfi : 0 < x i ∧ x i < 1 := by simpa [fractional] using hi
  let S := (fractional x).filter (fun i => agent i = a)
  let T : Finset I := Finset.univ.filter (fun i => agent i = a)
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hi,hea⟩
  have hiT : i ∈ T := by simp [T, hea]
  by_contra H
  have hother (j : I) (hj : j ∈ T) (hji : j ≠ i) : x j = 0 := by
    have he : agent j = a := (Finset.mem_filter.mp hj).2
    have hjf : j ∉ fractional x := by
      intro hf
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨hf,he⟩
      have hpair : ({j,i} : Finset I) ⊆ S :=
        Finset.insert_subset_iff.mpr ⟨hjS, Finset.singleton_subset_iff.mpr hiS⟩
      have hle := Finset.card_le_card hpair
      have htwo : ({j,i} : Finset I).card = 2 := by simp [hji]
      omega
    have hjnot : ¬ (0 < x j ∧ x j < 1) := by simpa [fractional] using hjf
    have hjb := hx j
    by_contra hn
    have hjpos : 0 < x j := lt_of_le_of_ne hjb.1 hn.symm
    have hjone : x j = 1 := by
      have : ¬ x j < 1 := fun hlt => hjnot ⟨hjpos,hlt⟩
      linarith [hjb.2]
    have hpair : ({j,i} : Finset I) ⊆ T :=
      Finset.insert_subset_iff.mpr ⟨hj, Finset.singleton_subset_iff.mpr hiT⟩
    have hb := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun k _ _ => (hx k).1)
    change (∑ k ∈ ({j,i} : Finset I), x k) ≤ ∑ k ∈ T, x k at hb
    rw [hunit a] at hb
    simp [hji, hjone] at hb
    linarith
  have he := Finset.sum_eq_single i hother (fun h => (h hiT).elim)
  change (∑ j ∈ T, x j) = x i at he
  rw [hunit a] at he
  linarith

theorem fractional_agent_bound (agent : I → A) (x : I → ℚ)
    (hx : InBox x) (hunit : ∀ a, ∑ i ∈ (Finset.univ.filter fun i => agent i = a), x i = 1) :
    2 * ((fractional x).image agent).card ≤ (fractional x).card := by
  classical
  let S := fractional x
  let F (a : A) := S.filter (fun i => agent i = a)
  have hunion : (S.image agent).biUnion F = S := by
    ext i
    simp only [Finset.mem_biUnion, F, Finset.mem_filter]
    constructor
    · rintro ⟨a,ha,hi,_⟩
      exact hi
    · intro hi
      exact ⟨agent i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,hi,rfl⟩
  have hdis : (↑(S.image agent) : Set A).PairwiseDisjoint F := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact hab ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  have hsum : (∑ a ∈ S.image agent, (F a).card) = S.card := by
    rw [← Finset.card_biUnion hdis, hunion]
  calc
    _ = ∑ _ ∈ S.image agent, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ a ∈ S.image agent, (F a).card := Finset.sum_le_sum (fun a ha =>
      at_least_two_on_fractional_agent agent x hx hunit a ha)
    _ = _ := hsum

/-- Compress the equations for one round. The rows are the active
agents and the full blocks. The resulting three-quarter reduction
uses only the cardinal bound on those two families of equations. -/
theorem block_round [Fintype A] (agent : I → A) (x : I → ℚ)
    (hx : InBox x) (hunit : ∀ a, ∑ i ∈ (Finset.univ.filter fun i => agent i = a), x i = 1)
    (nblocks : ℕ) (hn : 4*nblocks ≤ (fractional x).card)
    (blocks : Fin nblocks → I → ℚ) :
    ∃ y, InBox y ∧
      (∀ a, ∑ i ∈ (Finset.univ.filter fun i => agent i = a), y i = 1) ∧
      totals blocks y = totals blocks x ∧ (∀ i ∉ fractional x, y i = x i) ∧
      4*(fractional y).card ≤ 3*(fractional x).card := by
  classical
  let active := (fractional x).image agent
  let M : (active ⊕ Fin nblocks) → I → ℚ := Sum.elim
    (fun a i => if agent i = a.val then 1 else 0) blocks
  obtain ⟨y,hy,hteq,hfreeze,hcount⟩ := sparse_weights M x hx
  have hagents := fractional_agent_bound agent x hx hunit
  have hcard : Fintype.card (active ⊕ Fin nblocks) = active.card + nblocks := by simp
  rw [hcard] at hcount
  refine ⟨y,hy,?_,funext (fun b => congrFun hteq (Sum.inr b)),hfreeze,by omega⟩
  intro a
  by_cases ha : a ∈ active
  · have he := congrFun hteq (Sum.inl ⟨a,ha⟩)
    simp only [totals, M, Sum.elim_inl, ite_mul, one_mul, zero_mul, ← Finset.sum_filter] at he
    exact he.trans (hunit a)
  · rw [← hunit a]
    apply Finset.sum_congr rfl
    intro i hi
    apply hfreeze
    intro hfi
    exact ha (Finset.mem_image.mpr ⟨i,hfi,(Finset.mem_filter.mp hi).2⟩)

end Fractions

end MMS.Rounding
