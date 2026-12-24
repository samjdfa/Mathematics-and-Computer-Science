import Saf.OrderedGapSharpness

open scoped BigOperators

namespace Saf

variable {r : ℕ}

noncomputable def levelPrefix (p : Fin r → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val<j), p i

noncomputable def chainMode (p : Fin r → ℝ) (j i : Fin r) : ℝ :=
  if i<j then 1 else if i=j then -levelPrefix p j.val/p j else 0

theorem chain_mode_product (p : Fin r → ℝ) {j k : Fin r} (h : j<k) (i : Fin r) :
    chainMode p j i*chainMode p k i=chainMode p j i := by
  by_cases h₁ : i<j
  · simp [chainMode,h₁,h₁.trans h]
  · by_cases h₂ : i=j
    · subst i
      simp [chainMode,h]
    · simp [chainMode,h₁,h₂]

theorem chainMode_power_prefix (p : Fin r → ℝ) (j : Fin r) (b h : ℕ) (hh : 0<h) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val<b), p i*chainMode p j i^h) =
      levelPrefix p (min b j.val) + if j.val<b then p j*(-levelPrefix p j.val/p j)^h else 0 := by
  classical
  let S := Finset.univ.filter (fun i : Fin r => i.val<b)
  have hTerm (i : Fin r) :
      p i*chainMode p j i^h=(if i.val<j.val then p i else 0)+
        (if i=j then p j*(-levelPrefix p j.val/p j)^h else 0) := by
    by_cases hi : i<j
    · have he : i≠j := ne_of_lt hi
      simp [chainMode,hi,he,show i.val<j.val from hi]
    · by_cases he : i=j
      · subst i
        simp [chainMode]
      · simp [chainMode,hi,he,zero_pow hh.ne',show ¬i.val<j.val from hi]
  simp_rw [hTerm]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_filter]
    unfold levelPrefix
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,lt_min_iff]
  · by_cases hJ : j.val<b
    · rw [if_pos hJ,Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [hi]
      · exact fun hn => (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hJ⟩)).elim
    · rw [if_neg hJ]
      apply Finset.sum_eq_zero
      intro i hi
      have hne : i≠j := by intro he; exact hJ (he ▸ (Finset.mem_filter.mp hi).2)
      simp [hne]

theorem chainMode_mean_zero (p : Fin r → ℝ) (j : Fin r) (hp : p j≠0) :
    (∑ i : Fin r, p i*chainMode p j i)=0 := by
  have h := chainMode_power_prefix p j r 1 (by decide)
  have hall : Finset.univ.filter (fun i : Fin r => i.val<r)=Finset.univ := by simp
  rw [hall,if_pos j.isLt,min_eq_right j.isLt.le] at h
  simpa [pow_one,hp,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h

theorem chainMode_orthogonal (p : Fin r → ℝ) {j k : Fin r} (h : j<k) (hp : p j≠0) :
    (∑ i : Fin r, p i*(chainMode p j i*chainMode p k i))=0 := by
  simp_rw [chain_mode_product p h]
  exact chainMode_mean_zero p j hp

theorem levelPrefix_nonneg (p : Fin r → ℝ) (hp : ∀ i, 0≤p i) (b : ℕ) :
    0≤levelPrefix p b := Finset.sum_nonneg (fun i _ => hp i)

theorem chainMode_norm (p : Fin r → ℝ) (hp : ∀ i, 0<p i) (j : Fin r) (hj : 0<j.val) :
    0<(∑ i : Fin r, p i*chainMode p j i^2) := by
  let zeroIndex : Fin r := ⟨0,by have := j.isLt; omega⟩
  have he : chainMode p j zeroIndex=1 := by simp [chainMode,show zeroIndex<j from hj]
  have hTerm := Finset.single_le_sum (fun i (_ : i∈Finset.univ) =>
    mul_nonneg (hp i).le (sq_nonneg _)) (Finset.mem_univ zeroIndex)
  rw [he,one_pow,mul_one] at hTerm
  exact (hp zeroIndex).trans_le hTerm

/-- Each unnormalized chain mode has nonnegative moments on
every initial segment under the manuscript's cumulative mass
inequality, including all odd orders. -/
theorem chainMode_power_nonnegative (p : Fin r → ℝ) (hp : ∀ i, 0<p i)
    (j : Fin r) (hj : levelPrefix p j.val≤p j) (b h : ℕ) :
    0≤∑ i∈Finset.univ.filter (fun i : Fin r => i.val<b), p i*chainMode p j i^h := by
  classical
  by_cases hh : h=0
  · subst h
    simp only [pow_zero,mul_one]
    apply Finset.sum_nonneg
    exact fun i _ => (hp i).le
  · rw [chainMode_power_prefix p j b h (Nat.pos_of_ne_zero hh)]
    have hQ := levelPrefix_nonneg p (fun i => (hp i).le) j.val
    by_cases hb : j.val<b
    · rw [if_pos hb,min_eq_right hb.le]
      let t := levelPrefix p j.val/p j
      have ht : 0≤t := div_nonneg hQ (hp j).le
      have ht₁ : t≤1 := (div_le_one (hp j)).mpr hj
      have hPow : t^h≤t := by
        obtain ⟨k,rfl⟩ : ∃ k, h=k+1 := ⟨h-1,by omega⟩
        rw [pow_succ]
        exact mul_le_of_le_one_left ht (pow_le_one₀ ht ht₁)
      have hF : p j*t=levelPrefix p j.val := by
        dsimp [t]
        field_simp
      change 0≤levelPrefix p j.val+p j*(-t)^h
      have hLower : -(t^h)≤(-t)^h := by
        rw [← abs_of_nonneg ht,← abs_neg,← abs_pow]
        exact neg_abs_le _
      have hMul := mul_le_mul_of_nonneg_left hLower (hp j).le
      have hMagn := mul_le_mul_of_nonneg_left hPow (hp j).le
      rw [hF] at hMagn
      linarith
    · rw [if_neg hb,add_zero]
      exact levelPrefix_nonneg p (fun i => (hp i).le) _

private theorem chainMode_product_min (p : Fin r → ℝ) (j : Fin r)
    (js : List (Fin r)) (h : ∀ k∈js, j≤k) (i : Fin r) :
    chainMode p j i*(js.map (fun k => chainMode p k i)).prod =
      chainMode p j i^(1+js.count j) := by
  induction js with
  | nil => simp
  | cons k ks ih =>
    have h₁ := h k List.mem_cons_self
    have h₂ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    simp only [List.map_cons,List.prod_cons,List.count_cons]
    by_cases he : j=k
    · subst k
      rw [show chainMode p j i*(chainMode p j i*(ks.map (fun k => chainMode p k i)).prod)=
        chainMode p j i*(chainMode p j i*(ks.map (fun k => chainMode p k i)).prod) by rfl,h₂]
      simp [pow_succ']
    · rw [← mul_assoc,chain_mode_product p (lt_of_le_of_ne h₁ he),h₂]
      simp [he,Ne.symm he]

/-- The mixed-moment inequality holds with arbitrary repetitions
of modes and arbitrary initial-segment cutoffs. -/
theorem chainMode_mixed_prefix (p : Fin r → ℝ) (hp : ∀ i, 0<p i)
    (hMass : ∀ j : Fin r, 0<j.val → levelPrefix p j.val≤p j)
    (b : ℕ) (js : List (Fin r)) (hLevels : ∀ j∈js, 0<j.val) :
    0≤∑ i∈ Finset.univ.filter (fun i : Fin r => i.val<b), p i*(js.map (fun j => chainMode p j i)).prod := by
  classical
  by_cases h : js=[]
  · subst js
    simpa using levelPrefix_nonneg p (fun i => (hp i).le) b
  · obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image js.toFinset id (by
      obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil h
      exact ⟨j,by simpa using hj⟩)
    have hj' : j∈js := by simpa using hj
    let ks := js.erase j
    have hPerm : js.Perm (j::ks) := (List.perm_cons_erase hj').symm
    have hLeast (k : Fin r) (hk : k∈ks) : j≤k :=
      hmin k (by simpa using List.mem_of_mem_erase hk)
    have hPoint (i : Fin r) :
        (js.map (fun j => chainMode p j i)).prod=chainMode p j i^(1+ks.count j) := by
      rw [(hPerm.map (fun j => chainMode p j i)).prod_eq]
      exact chainMode_product_min p j ks hLeast i
    simp_rw [hPoint]
    exact chainMode_power_nonnegative p hp j (hMass j (hLevels j hj')) b _

end Saf
