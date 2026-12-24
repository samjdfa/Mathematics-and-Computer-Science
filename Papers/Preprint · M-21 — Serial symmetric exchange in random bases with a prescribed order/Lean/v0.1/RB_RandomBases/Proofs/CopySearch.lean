import RB_RandomBases.Proofs.ReserveCode

/-! Uniform tail completions and disjoint-group search for a prescribed copy. -/
namespace BasisExchange.RB

open scoped BigOperators Classical

section Tail

variable {K L R W I : Type} [Field K] [AddCommGroup L] [Module K L]
  [AddCommGroup R] [Module K R] [AddCommGroup W] [Module K W]

abbrev Completion (A : L →ₗ[K] W) (B : R →ₗ[K] W) (b : I → W) :=
  {z : I → L × R // ∀ i, A (z i).1 + B (z i).2 = b i}

/-- For fixed leading entries, the allowed tails are a product of
translates of the kernel of the last-column block. -/
noncomputable def tailCompletionEquiv (A : L →ₗ[K] W) (B : R →ₗ[K] W)
    (onto : Function.Surjective B) (b : I → W) :
    Completion A B b ≃ (I → L) × (I → LinearMap.ker B) := by
  let tail (i : I) (a : L) := (onto (b i - A a)).choose
  have ht (i : I) (a : L) : B (tail i a) = b i - A a := (onto (b i - A a)).choose_spec
  refine
    { toFun := fun z =>
        (fun i => (z.val i).1, fun i => ⟨(z.val i).2 - tail i (z.val i).1, by
          change B ((z.val i).2 - tail i (z.val i).1) = 0
          rw [map_sub, ht]
          have he := z.property i
          abel_nf at he ⊢
          rw [← he]
          abel⟩)
      invFun := fun z => ⟨fun i => (z.1 i, z.2 i |>.val + tail i (z.1 i)), by
        intro i
        have hz : B (z.2 i).val = 0 := (z.2 i).property
        change A (z.1 i) + B ((z.2 i).val + tail i (z.1 i)) = b i
        rw [map_add, hz, zero_add, ht]
        abel⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro z
    apply Subtype.ext
    funext i
    apply Prod.ext rfl
    change (z.val i).2 - tail i (z.val i).1 + tail i (z.val i).1 = (z.val i).2
    abel
  · intro z
    apply Prod.ext rfl
    funext i
    apply Subtype.ext
    change ((z.2 i).val + tail i (z.1 i)) - tail i (z.1 i) = (z.2 i).val
    abel

theorem tailCompletion_count [Fintype I] [Fintype R] (A : L →ₗ[K] W)
    (B : R →ₗ[K] W) (onto : Function.Surjective B) (b : I → W) (x : I → L) :
    Nat.card {z : Completion A B b // (fun i => (z.val i).1) = x} =
      (Nat.card (LinearMap.ker B)) ^ Fintype.card I := by
  classical
  let e := tailCompletionEquiv A B onto b
  let f : {z : Completion A B b // (fun i => (z.val i).1) = x} ≃ (I → LinearMap.ker B) :=
    { toFun := fun z => (e z.val).2
      invFun := fun y => ⟨e.symm (x,y), congrArg Prod.fst (e.apply_symm_apply (x,y))⟩
      left_inv := by
        intro z
        apply Subtype.ext
        apply e.injective
        rw [e.apply_symm_apply]
        exact Prod.ext z.property.symm rfl
      right_inv := fun y => congrArg Prod.snd (e.apply_symm_apply (x,y)) }
  rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_fun, Nat.card_eq_fintype_card]

end Tail

section Groups

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

abbrev Samples (w m : ℕ) (Ω : Type) := Fin w → Fin m → Ω

def GroupMiss {w m : ℕ} (target : Fin w → Ω) (sample : Samples w m Ω) (i : Fin w) : Prop :=
  ∀ j, sample i j ≠ target i

private noncomputable def GroupMiss.equiv {w m : ℕ} (target : Fin w → Ω) (i : Fin w) :
    {s : Samples w m Ω // GroupMiss target s i} ≃
      (Fin m → {a : Ω // a ≠ target i}) × ({k : Fin w // k ≠ i} → Fin m → Ω) where
  toFun s := (fun j => ⟨s.val i j,s.property j⟩,fun k j => s.val k.val j)
  invFun p := ⟨fun k j => if h : k = i then (p.1 j).val else p.2 ⟨k,h⟩ j,by
    intro j
    simpa using (p.1 j).property⟩
  left_inv s := by
    apply Subtype.ext
    funext k j
    by_cases h : k = i <;> simp [h]
  right_inv p := by
    apply Prod.ext
    · funext j
      apply Subtype.ext
      simp
    · funext k j
      simp [k.property]

private noncomputable def splitGroup {w m : ℕ} (i : Fin w) :
    Samples w m Ω ≃ (Fin m → Ω) × ({k : Fin w // k ≠ i} → Fin m → Ω) where
  toFun s := (s i,fun k => s k.val)
  invFun p k j := if h : k = i then p.1 j else p.2 ⟨k,h⟩ j
  left_inv s := by
    funext k j
    by_cases h : k = i <;> simp [h]
  right_inv p := by
    apply Prod.ext
    · funext j
      simp
    · funext k j
      simp [k.property]

/-- Under a uniform sample the miss probability of one group is the
m-th power of the probability of missing at one position. -/
theorem groupMiss_fraction {w m : ℕ} (target : Fin w → Ω) (i : Fin w) :
    (Fintype.card {s : Samples w m Ω // GroupMiss target s i} : ℝ) /
      Fintype.card (Samples w m Ω) =
        (1 - (Fintype.card Ω : ℝ)⁻¹)^m := by
  classical
  have hc := Fintype.card_congr (GroupMiss.equiv target i)
  have ht := Fintype.card_congr (splitGroup (Ω := Ω) (m := m) i)
  have hminus : Fintype.card {a : Ω // a ≠ target i} = Fintype.card Ω - 1 := by
    rw [Fintype.card_subtype_compl (fun a : Ω => a = target i)]
    simp
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hn' : 1 ≤ Fintype.card Ω := Fintype.card_pos
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hminus] at hc
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at ht
  -- The other groups cancel from the ratio.
  have hother : (Fintype.card ({k : Fin w // k ≠ i} → Fin m → Ω) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := {k : Fin w // k ≠ i} → Fin m → Ω))
  rw [hc, ht]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hn', Nat.cast_one]
  rw [mul_div_mul_right _ _ hother, ← div_pow, sub_div, div_self hn.ne', one_div]

/-- If every disjoint group hits its target, those hits use distinct
positions even when some target columns coincide. -/
theorem copy_of_all_hits {w m : ℕ} (target : Fin w → Ω) (s : Samples w m Ω)
    (h : ∀ i, ¬ GroupMiss target s i) :
    ∃ k : Fin w ↪ (Fin w × Fin m), ∀ i, s (k i).1 (k i).2 = target i := by
  classical
  have hit (i : Fin w) : ∃ j, s i j = target i := by
    by_contra! hn
    exact h i hn
  choose j hj using hit
  exact ⟨⟨fun i => (i,j i),fun _ _ he => congrArg Prod.fst he⟩,hj⟩

end Groups
end BasisExchange.RB

namespace BasisExchange.RB

open scoped BigOperators Classical

theorem indicator_sum_eq_card {Ω : Type} [Fintype Ω] (P : Ω → Prop) :
    (∑ x : Ω, if P x then (1 : ℝ) else 0) = Fintype.card {x : Ω // P x} := by
  classical
  let U := Finset.univ.filter P
  let e : ↥U ≃ {x : Ω // P x} :=
    ⟨fun x => ⟨x.val,(Finset.mem_filter.mp x.property).2⟩,
      fun x => ⟨x.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property⟩⟩,
      fun _ => Subtype.ext rfl,fun _ => Subtype.ext rfl⟩
  have h := Fintype.card_congr e
  rw [Fintype.card_coe] at h
  rw [← h]
  simp only [U,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem finite_union_probability {Ω I : Type} [Fintype Ω] [Nonempty Ω] [Fintype I]
    (E : I → Ω → Prop) :
    (Fintype.card {x : Ω // ∃ i, E i x} : ℝ) / Fintype.card Ω ≤
      ∑ i, (Fintype.card {x : Ω // E i x} : ℝ) / Fintype.card Ω := by
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hn.le
  simp only [← indicator_sum_eq_card]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  by_cases hh : ∃ i, E i x
  · obtain ⟨i,hi⟩ := hh
    rw [if_pos ⟨i,hi⟩]
    have hp := Finset.single_le_sum (f := fun i => if E i x then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
    simpa [hi] using hp
  · rw [if_neg hh]
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem group_search_bound {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {w m : ℕ} (target : Fin w → Ω) :
    (Fintype.card {s : Samples w m Ω // ∃ i, GroupMiss target s i} : ℝ) /
      Fintype.card (Samples w m Ω) ≤ (w : ℝ) * Real.exp (-(m : ℝ) / Fintype.card Ω) := by
  have hn : (1 : ℝ) ≤ Fintype.card Ω := by exact_mod_cast (Fintype.card_pos (α := Ω))
  have hp : 0 < (Fintype.card Ω : ℝ) := by linarith
  have hq : 0 ≤ 1 - (Fintype.card Ω : ℝ)⁻¹ := by
    rw [sub_nonneg, ← one_div, div_le_iff₀ hp]
    simpa using hn
  have hpow : (1 - (Fintype.card Ω : ℝ)⁻¹)^m ≤ Real.exp (-(m : ℝ) / Fintype.card Ω) := by
    have h := Real.one_add_le_exp (-(Fintype.card Ω : ℝ)⁻¹)
    have h' : 1 - (Fintype.card Ω : ℝ)⁻¹ ≤ Real.exp (-(Fintype.card Ω : ℝ)⁻¹) := by
      simpa only [sub_eq_add_neg] using h
    calc
      _ ≤ Real.exp (-(Fintype.card Ω : ℝ)⁻¹)^m := pow_le_pow_left₀ hq h' _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  apply (finite_union_probability (GroupMiss target · ·)).trans
  calc
    _ ≤ ∑ _ : Fin w, Real.exp (-(m : ℝ) / Fintype.card Ω) := by
      apply Finset.sum_le_sum
      intro i _
      rw [groupMiss_fraction target i]
      exact hpow
    _ = _ := by simp

/-- This is the search term in the reserve-copy bound, when the
sampled column pairs are independent uniform pairs. -/
theorem uniform_column_search [Fintype K] [Field K] {k w m : ℕ}
    (target : Fin w → (Rows (Fin k) K × Rows (Fin k) K)) :
    (Fintype.card {s : Samples w m (Rows (Fin k) K × Rows (Fin k) K) //
        ∃ i, GroupMiss target s i} : ℝ) /
      Fintype.card (Samples w m (Rows (Fin k) K × Rows (Fin k) K)) ≤
        (w : ℝ) * Real.exp (-(m : ℝ) * ((Fintype.card K : ℝ)^(2*k))⁻¹) := by
  have hcard : Fintype.card (Rows (Fin k) K × Rows (Fin k) K) = Fintype.card K ^ (2*k) := by
    rw [Fintype.card_prod, Fintype.card_fun,Fintype.card_fin, ← pow_add,two_mul]
  simpa only [hcard,Nat.cast_pow,div_eq_mul_inv] using group_search_bound target

end BasisExchange.RB
