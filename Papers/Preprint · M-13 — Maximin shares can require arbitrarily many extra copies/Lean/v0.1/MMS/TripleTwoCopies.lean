import MMS.TripleRepairSchedule

open scoped BigOperators

namespace MMS.Rounding

variable {n : ℕ}

private theorem rank_prefix_card_lt (k : ℕ) (hk : k≤3*n) :
    ((Finset.univ : Finset (Fin (3*n))).filter (fun i => i.val<k)).card=k := by
  classical
  let A := (Finset.univ : Finset (Fin (3*n))).filter (fun i => i.val<k)
  let e : A ≃ Fin k :=
    ⟨fun i => ⟨i.val.val,(Finset.mem_filter.mp i.property).2⟩,
      fun i => ⟨Fin.castLE hk i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩⟩,
      fun i => Subtype.ext rfl,fun i => Fin.ext rfl⟩
  simpa [A] using Fintype.card_congr e

/-- In every spanning triple partition there is a triple with
all ranks at least t₁ and two ranks at least t₃ if t₁+t₃<2n.
A rejected triple uses either an early rank or two distinct
ranks in the next interval. -/
theorem choose_two_high_ranks (B : Fin n → Finset (Fin (3*n)))
    (hDis : Pairwise (fun i j => Disjoint (B i) (B j)))
    (t₁ t₃ : ℕ) (h13 : t₁≤t₃) (h3 : t₃≤3*n) (hRoom : t₁+t₃<2*n) :
    ∃ j, (∀ g ∈ B j, t₁≤g.val) ∧ ((B j).filter (fun g => g.val<t₃)).card≤1 := by
  classical
  by_contra H
  push_neg at H
  let A := (Finset.univ : Finset (Fin n)).filter (fun j => ¬ ∀ g ∈ B j, t₁≤g.val)
  let C := (Finset.univ : Finset (Fin n)) \ A
  let pre := (Finset.univ : Finset (Fin (3*n))).filter (fun g => g.val<t₁)
  let mid := (Finset.univ : Finset (Fin (3*n))).filter (fun g => g.val<t₃)
  have hSplit : A.card+C.card=n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,Fintype.card_fin]
    have h := Finset.card_le_univ A
    simp at h
    omega
  have subset_charge (S : Finset (Fin n)) (U : Finset (Fin (3*n))) (c : ℕ)
      (hU : ∀ j ∈ S, c≤((B j).filter (fun i => i ∈ U)).card) : c*S.card≤U.card := by
    have hd : (↑S : Set (Fin n)).PairwiseDisjoint (fun i => (B i).filter (fun a => a ∈ U)) :=
      fun i _ j _ hne => (hDis hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hs : S.biUnion (fun i => (B i).filter (fun a => a ∈ U))⊆U := by
      intro x hx
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hj).2
    have he := Finset.card_le_card hs
    rw [Finset.card_biUnion hd] at he
    exact (by simpa [mul_comm] using Finset.sum_le_sum hU).trans he
  have hA : A.card≤t₁ := by
    have h := subset_charge A pre 1 (fun j hj => by
      have hn := (Finset.mem_filter.mp hj).2
      push_neg at hn
      obtain ⟨g,hg,hEarly⟩ := hn
      exact Finset.card_pos.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,by simp [pre,hEarly]⟩⟩)
    simpa [pre,rank_prefix_card_lt t₁ (h13.trans h3)] using h
  have hC : 2*C.card≤t₃-t₁ := by
    have h := subset_charge C (mid \ pre) 2 (fun j hj => by
      have hNot := (Finset.mem_sdiff.mp hj).2
      have hAvoid : ∀ g ∈ B j, t₁≤g.val := by simpa [A] using hNot
      have hLarge := H j hAvoid
      have he : (B j).filter (fun i => i ∈ mid \ pre)=(B j).filter (fun i => i.val<t₃) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and,pre,mid]
        exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,not_lt_of_ge (hAvoid i h.1)⟩⟩
      rw [he]
      omega)
    have hSub : pre⊆mid := by
      intro i hi
      have he := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.trans_le h13⟩
    rw [Finset.card_sdiff_of_subset hSub] at h
    simpa [pre,mid,rank_prefix_card_lt t₁ (h13.trans h3),rank_prefix_card_lt t₃ h3] using h
  omega

private def twiceRank (hn : 1<n) (a : Fin n) (j : Fin 3) : Fin (3*n) :=
  ⟨(j.val*n+a.val)/2,by
    have hJ := j.isLt
    have hA := a.isLt
    have hN := Nat.mul_le_mul_right n (show j.val≤2 by omega)
    omega⟩

private theorem twiceRank_injective_on_slots (hn : 1<n) (a : Fin n) :
    Function.Injective (twiceRank hn a) := by
  intro i j he
  have hh := congrArg Fin.val he
  have ha := a.isLt
  fin_cases i <;> fin_cases j <;> simp [twiceRank] at hh ⊢ <;> omega

private theorem twiceRank_positions_injective {n : ℕ} :
    Function.Injective (fun p : Fin n × Fin 3 => p.2.val*n+p.1.val) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ he
  have ha := a.isLt
  have hb := b.isLt
  fin_cases i <;> fin_cases j <;> simp at he ⊢ <;> omega

private theorem twiceRank_recipient_cap (hn : 1<n) (g : Fin (3*n)) :
    (MMS.Ordered.recipients (fun a => Finset.univ.image (twiceRank hn a)) g).card≤2 := by
  classical
  let R := MMS.Ordered.recipients (fun a => Finset.univ.image (twiceRank hn a)) g
  have hj (a : R) : ∃ j : Fin 3, twiceRank hn a.val j=g := by
    have hm := (Finset.mem_filter.mp a.property).2
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hm
    exact ⟨j,he⟩
  let i (a : R) := Classical.choose (hj a)
  let f (a : R) : Fin 2 := ⟨((i a).val*n+a.val.val)%2,by omega⟩
  have hf : Function.Injective f := by
    intro a b he
    have hRem := congrArg Fin.val he
    have hA := congrArg Fin.val (Classical.choose_spec (hj a))
    have hB := congrArg Fin.val (Classical.choose_spec (hj b))
    change ((i a).val*n+a.val.val)/2=g.val at hA
    change ((i b).val*n+b.val.val)/2=g.val at hB
    change ((i a).val*n+a.val.val)%2=((i b).val*n+b.val.val)%2 at hRem
    have hEq : (i a).val*n+a.val.val=(i b).val*n+b.val.val := by omega
    exact Subtype.ext (congrArg Prod.fst (twiceRank_positions_injective hEq))
  simpa [R] using Fintype.card_le_of_injective f hf

/-- Each agent gets ranks in three increasing bands of the
two-copy inventory. This works for every population and proves
a total cost of at most floor(3n/2) in the ordered instance. -/
theorem two_copy_rank_allocation (hn : 1<n)
    (v : Fin n → Fin (3*n) → ℚ) (target : Fin n → ℚ)
    (hSort : ∀ a, Antitone (v a)) (h : TriplePartitions v target) :
    ∃ b : MMS.Ordered.Allocation (Fin n) (Fin (3*n)),
      (∀ a, target a≤∑ g ∈ b a, v a g) ∧ MMS.Ordered.copies b≤3*n/2 ∧
      ∀ g, (MMS.Ordered.recipients b g).card≤2 := by
  classical
  let t₁ := (n-1)/2
  let t₃ := (3*n-1)/2
  let b (a : Fin n) := Finset.univ.image (twiceRank hn a)
  have hCap (g : Fin (3*n)) : (MMS.Ordered.recipients b g).card≤2 := twiceRank_recipient_cap hn g
  have hSize (a : Fin n) : (b a).card=3 := by
    rw [Finset.card_image_of_injective _ (twiceRank_injective_on_slots hn a)]
    simp
  refine ⟨b,?_,?_,hCap⟩
  · intro a
    obtain ⟨B,hB,hUnique,hV⟩ := h a
    have hDis : Pairwise (fun i j => Disjoint (B i) (B j)) := by
      intro i j hNe
      apply Finset.disjoint_left.mpr
      intro g hi hj
      obtain ⟨z,_,hZ⟩ := hUnique g
      exact hNe ((hZ i hi).trans (hZ j hj).symm)
    obtain ⟨j,hLow,hHigh⟩ := choose_two_high_ranks B hDis t₁ t₃
      (by dsimp [t₁,t₃]; omega) (by dsimp [t₃]; omega) (by dsimp [t₁,t₃]; omega)
    let e : Fin 3 ≃o B j := (B j).orderIsoOfFin (hB j)
    have hBand (i : Fin 3) : twiceRank hn a i≤(e i).val := by
      have ha := a.isLt
      have hLo := hLow (e i).val (e i).property
      fin_cases i
      · change a.val/2≤(e 0).val.val
        dsimp [t₁] at hLo
        omega
      · have h : t₃≤(e 1).val.val := by
          by_contra hn'
          have hLt : (e 0).val.val<(e 1).val.val := e.strictMono (by decide)
          have hC (i : Fin 3) (hi : i=0 ∨ i=1) :
              (e i).val ∈ (B j).filter (fun x => x.val<t₃) := by
            refine Finset.mem_filter.mpr ⟨(e i).property,?_⟩
            rcases hi with rfl | rfl <;> omega
          have hNe : (e 0).val≠(e 1).val := fun he =>
            (show (0:Fin 3)≠1 by decide) (e.injective (Subtype.ext he))
          exact hNe (Finset.card_le_one.mp hHigh _ (hC 0 (Or.inl rfl)) _ (hC 1 (Or.inr rfl)))
        change (n+a.val)/2≤(e 1).val.val
        dsimp [t₃] at h
        omega
      · have h1 : (e 1).val.val<(e 2).val.val := e.strictMono (by decide)
        have h : t₃≤(e 2).val.val := by
          by_contra hn'
          have hLt : (e 0).val.val<(e 1).val.val := e.strictMono (by decide)
          have hC (i : Fin 3) (hi : i=0 ∨ i=1) :
              (e i).val ∈ (B j).filter (fun x => x.val<t₃) := by
            refine Finset.mem_filter.mpr ⟨(e i).property,?_⟩
            rcases hi with rfl | rfl <;> omega
          have hNe : (e 0).val≠(e 1).val := fun he =>
            (show (0:Fin 3)≠1 by decide) (e.injective (Subtype.ext he))
          exact hNe (Finset.card_le_one.mp hHigh _ (hC 0 (Or.inl rfl)) _ (hC 1 (Or.inr rfl)))
        change (2*n+a.val)/2≤(e 2).val.val
        dsimp [t₃] at h
        omega
    have hSum : (∑ i : Fin 3, v a (e i).val)=∑ g ∈ B j, v a g := by
      rw [← Finset.sum_attach]
      exact Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)
    have hvj := hV j
    rw [← hSum] at hvj
    exact hvj.trans (by
      unfold b
      rw [Finset.sum_image (twiceRank_injective_on_slots hn a).injOn]
      exact Finset.sum_le_sum (fun i _ => hSort a (hBand i)))
  · have hTotal : (∑ g, (MMS.Ordered.recipients b g).card)=3*n :=
      total_triple_load b hSize
    have hCost : 2*MMS.Ordered.copies b≤3*n := by
      unfold MMS.Ordered.copies
      rw [Finset.mul_sum,← hTotal]
      exact Finset.sum_le_sum (fun g _ => by have := hCap g; omega)
    omega

end MMS.Rounding

namespace MMS.Rounding

open scoped BigOperators

variable {n : ℕ}

/-- Undo the original sorting comparisons while retaining the
two-copy supply bound and the total number of extra originals. -/
theorem two_copy_original_allocation (hn : 1<n)
    (v : Fin n → Fin (3*n) → ℚ) (target : Fin n → ℚ) (h : TriplePartitions v target) :
    ∃ b : MMS.Ordered.Allocation (Fin n) (Fin (3*n)),
      (∀ a, target a≤∑ g ∈ b a, v a g) ∧ MMS.Ordered.copies b≤3*n/2 ∧
      ∀ g, (MMS.Ordered.recipients b g).card≤2 := by
  classical
  let cols := List.finRange (3*n)
  let s := Ordered.sortingSchedule cols
  have hnd : cols.Nodup := List.nodup_finRange _
  have hDis : ∀ p ∈ s, p.1≠p.2 := Ordered.schedule_distinct cols hnd
  have hSort (a : Fin n) : Antitone (Ordered.run v s a) := by
    intro i j hij
    rcases lt_or_eq_of_le hij with he | rfl
    · have hPair := Ordered.schedule_sorted v cols hnd a
      have hi : i.val<cols.length := by simpa [cols] using i.isLt
      have hj : j.val<cols.length := by simpa [cols] using j.isLt
      have hp := List.pairwise_iff_getElem.mp hPair (i := i.val) (j := j.val) hi hj he
      simpa [cols,s] using hp
    · rfl
  obtain ⟨p,hP,hCost,hCap⟩ := two_copy_rank_allocation hn (Ordered.run v s) target hSort
    (sorted_triple_partitions v target s hDis h)
  obtain ⟨b,⟨w⟩⟩ := Ordered.undo_schedule v s hDis p
  exact ⟨b,fun a => (hP a).trans (w.sum_le a),w.cost.trans hCost,w.cap 2 hCap⟩

/-- Proposition 2 for every population. The original rounding
gives the 18-round bound in the large branch. The direct doubled
rank construction gives a 27-round bound in the short branch. -/
theorem triple_partitions_logarithmic_copies (hn : 0<n)
    (v : Fin n → Fin (3*n) → ℚ) (target : Fin n → ℚ) (h : TriplePartitions v target) :
    ∃ b : MMS.Ordered.Allocation (Fin n) (Fin (3*n)),
      (∀ a, target a≤∑ g ∈ b a, v a g) ∧ MMS.Ordered.copies b≤27*roundBudget n ∧
      ∀ g, (MMS.Ordered.recipients b g).card≤2 := by
  by_cases hLarge : 18*roundBudget n≤n
  · obtain ⟨b,hVal,hCost,hCap⟩ := rounding_from_triples hn hLarge v target h
    exact ⟨b,hVal,hCost.trans (by omega),hCap⟩
  · by_cases hOne : 1<n
    · obtain ⟨b,hVal,hCost,hCap⟩ := two_copy_original_allocation hOne v target h
      exact ⟨b,hVal,hCost.trans (by omega),hCap⟩
    · obtain ⟨b,hVal,hCost,hCap⟩ := rounding_short_population hn (by omega) v target h
      exact ⟨b,hVal,hCost.trans (by omega),hCap⟩

theorem triple_partitions_O_log :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 2≤n →
      ∀ (v : Fin n → Fin (3*n) → ℚ) (target : Fin n → ℚ), TriplePartitions v target →
        ∃ b : MMS.Ordered.Allocation (Fin n) (Fin (3*n)),
          (∀ a, target a≤∑ g ∈ b a, v a g) ∧
          (MMS.Ordered.copies b : ℝ)≤C*Real.log n ∧
          ∀ g, (MMS.Ordered.recipients b g).card≤2 := by
  let c : ℝ := Real.log (4/3)
  let h : ℝ := Real.log 2
  have hc : 0<c := Real.log_pos (by norm_num)
  have hh : 0<h := Real.log_pos (by norm_num)
  let C := 27*(3/c+1/h)
  refine ⟨C,by dsimp [C]; positivity,fun n hn v target hTrip => ?_⟩
  obtain ⟨b,hVal,hCost,hCap⟩ := triple_partitions_logarithmic_copies (by omega) v target hTrip
  refine ⟨b,hVal,?_,hCap⟩
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  have hLogN : h≤Real.log (n:ℝ) := Real.log_le_log (by norm_num) hnR
  have hArg : 0<(4*(n:ℝ)) := by positivity
  have hLog4 : Real.log 4=2*h := by
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.log_pow]
    rfl
  have hLog : Real.log (4*(n:ℝ))≤3*Real.log (n:ℝ) := by
    rw [Real.log_mul (by norm_num) (by linarith : (n:ℝ)≠0),hLog4]
    linarith
  have hLogPos : 0≤Real.logb (4/3) (4*(n:ℝ)) := by
    rw [Real.logb]
    exact div_nonneg (Real.log_nonneg (by nlinarith)) hc.le
  calc
    _ ≤ 27*(roundBudget n:ℝ) := by exact_mod_cast hCost
    _ ≤ 27*(Real.logb (4/3) (4*(n:ℝ))+1) := mul_le_mul_of_nonneg_left
      (Nat.ceil_lt_add_one hLogPos).le (by norm_num)
    _ ≤ 27*(3/c*Real.log (n:ℝ)+1/h*Real.log (n:ℝ)) := by
      rw [Real.logb]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have h₁ := div_le_div_of_nonneg_right hLog hc.le
      have h₂ : 1≤1/h*Real.log (n:ℝ) := by
        rw [one_div,mul_comm,← div_eq_mul_inv]
        exact (le_div_iff₀ hh).mpr (by simpa using hLogN)
      have hEq : (3*Real.log (n:ℝ))/c=3/c*Real.log (n:ℝ) := by ring
      rw [hEq] at h₁
      exact add_le_add h₁ h₂
    _ = C*Real.log n := by dsimp [C]; ring

end MMS.Rounding
