import MMS.Service

open scoped BigOperators

namespace MMS.Ordered

variable {A C : Type*} [Fintype A] [Fintype C] [DecidableEq C]

/-- A witnessing partition with one bundle for each of n slots.
Each original good appears in exactly one slot. -/
def Share (n : ℕ) (v : C → ℚ) (w : ℚ) : Prop :=
  ∃ b : Fin n → Finset C, (∀ c, ∃! i, c ∈ b i) ∧ ∀ i, w ≤ ∑ c ∈ b i, v c

theorem share_reindex (n : ℕ) (v : C → ℚ) (e : C ≃ C) (w : ℚ) :
    Share n (v ∘ e) w ↔ Share n v w := by
  have transport (v : C → ℚ) (e : C ≃ C) (h : Share n (v ∘ e) w) : Share n v w := by
    obtain ⟨b,hunique,hvalue⟩ := h
    let p := fun i => (b i).map e.toEmbedding
    have hmem (i : Fin n) (c : C) : c ∈ p i ↔ e.symm c ∈ b i := by
      constructor
      · intro hc
        obtain ⟨r,hr,hc⟩ := Finset.mem_map.mp hc
        have he : r = e.symm c := e.injective (hc.trans (e.apply_symm_apply _).symm)
        simpa only [he] using hr
      · intro hc
        exact Finset.mem_map.mpr ⟨e.symm c,hc,e.apply_symm_apply _⟩
    refine ⟨p,fun c => ?_,fun i => ?_⟩
    · simpa only [hmem] using hunique (e.symm c)
    · simpa only [p,Finset.sum_map,Equiv.toEmbedding_apply,Function.comp_apply] using hvalue i
  constructor
  · exact transport v e
  · intro h
    have he : ((v ∘ e) ∘ e.symm) = v := by funext x; simp
    exact transport (v ∘ e) e.symm (by rw [he]; exact h)

/-- Each row of any comparison schedule is a permutation of its
original row, including when two compared values tie. -/
theorem run_row_permutation (v : A → C → ℚ) (s : List (C × C))
    (hs : ∀ p ∈ s, p.1 ≠ p.2) (a : A) :
    ∃ e : C ≃ C, run v s a = v a ∘ e := by
  induction s generalizing v with
  | nil => exact ⟨Equiv.refl C,rfl⟩
  | cons p ps ih =>
    obtain ⟨e,he⟩ := ih (compare v p.1 p.2) (fun q h => hs q (List.mem_cons_of_mem _ h))
    have hp := hs p (by simp)
    let f : C ≃ C := if v a p.1 < v a p.2 then Equiv.swap p.1 p.2 else Equiv.refl C
    have hf : compare v p.1 p.2 a = v a ∘ f := by
      funext c
      by_cases h : v a p.1 < v a p.2
      · rcases eq_or_ne c p.1 with rfl | hc
        · simp [compare,f,h,max_eq_right h.le]
        · rcases eq_or_ne c p.2 with rfl | hc'
          · simp [compare,f,h,hp.symm,min_eq_left h.le]
          · simp [compare,f,h,hc,hc',Equiv.swap_apply_of_ne_of_ne]
      · have h' := le_of_not_gt h
        rcases eq_or_ne c p.1 with rfl | hc
        · simp [compare,f,h,max_eq_left h']
        · rcases eq_or_ne c p.2 with rfl | hc'
          · simp [compare,f,h,hp.symm,min_eq_right h']
          · simp [compare,f,h,hc,hc']
    refine ⟨e.trans f,?_⟩
    change run (compare v p.1 p.2) ps a = _
    rw [he,hf]
    rfl

theorem shares_preserved (v : A → C → ℚ) (s : List (C × C))
    (hs : ∀ p ∈ s, p.1 ≠ p.2) (a : A) (n : ℕ) (w : ℚ) :
    Share n (run v s a) w ↔ Share n (v a) w := by
  obtain ⟨e,he⟩ := run_row_permutation v s hs a
  rw [he]
  exact share_reindex n (v a) e w

theorem Lift.sum_le {v w : A → C → ℚ} {p b : Allocation A C}
    (h : Lift v w p b) (a : A) :
    (∑ g ∈ p a, w a g) ≤ ∑ g ∈ b a, v a g := by
  rw [h.bundles, Finset.sum_map]
  exact Finset.sum_le_sum (fun g hg => h.values a g hg)

/-- When the second supply goes only to the set-aside agents, its
three goods per agent bound the copy count in the union. -/
theorem combine_triple_supplies (p q : Allocation A C) (cut : Finset A)
    (hp : ∀ c, (recipients p c).card ≤ 1)
    (hq : ∀ c, (recipients q c).card ≤ 1)
    (houtside : ∀ a ∉ cut, q a = ∅)
    (hsize : ∀ a ∈ cut, (q a).card = 3) :
    let b : Allocation A C := fun a => p a ∪ q a
    copies b ≤ 3*cut.card ∧ ∀ c, (recipients b c).card ≤ 2 := by
  classical
  have hcount : (∑ c : C, (recipients q c).card) = 3*cut.card := by
    calc
      _ = ∑ c : C, ∑ a : A, if c ∈ q a then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        simp [recipients, ← Finset.sum_filter]
      _ = ∑ a : A, (q a).card := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_filter]
        simp
      _ = ∑ a ∈ cut, (q a).card := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro a _ ha
        simp [houtside a ha]
      _ = _ := by simp [hsize,Nat.mul_comm]
  have h := combine_disjoint_supplies p q hp hq
  rw [hcount] at h
  exact h

end MMS.Ordered
