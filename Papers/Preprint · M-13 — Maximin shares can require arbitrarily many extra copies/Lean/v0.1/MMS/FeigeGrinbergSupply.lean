import MMS.FeigeGrinbergInventory

open scoped BigOperators

namespace MMS.FG

def supply (ell b Δ : ℕ) : Kind → ℕ
  | .A 0 => 3
  | .A (k+1) => if k+1 ≤ ell then 3*(2*carryCount ell b k) else 0
  | .S 0 => 2
  | .S (k+1) => if k+1 ≤ ell then 2*(2*carryCount ell b k) else 0
  | .L 0 => 1
  | .L (k+1) => if k+1 ≤ ell then 2*carryCount ell b k else 0
  | .top => 1
  | .inter k => 3*carryCount ell b k
  | .bottom 0 => 0
  | .bottom (k+1) => if k+1 ≤ ell then 2*carryCount ell b k-carryCount ell b (k+1) else 0
  | .single => Δ
  | .zero => 3*Δ

private theorem originalHeader_main_end (g : Kind) (j : ℕ) (hj : 1 < j) :
    useCount (originalHeader g) (.A j) = 0 ∧
      useCount (originalHeader g) (.S j) = 0 ∧
      useCount (originalHeader g) (.L j) = 0 := by
  by_cases h : g = Kind.S 0 <;>
    simp [originalHeader,useCount,tally,h,show j ≠ 0 by omega,show j ≠ 1 by omega,eq_comm]

/-- Every request besides the designated copy fits the inventory of
original goods, including the optional unused S₀ and zero goods. -/
theorem originals_plan_capacity (ell b Δ : ℕ) (g z : Kind)
    (he : 1 ≤ ell) (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell) :
    useCount (originalsPlan ell b Δ g) z ≤ supply ell b Δ z := by
  classical
  have decom (a : Kind) : useCount (originalsPlan ell b Δ g) a =
      useCount (originalHeader g) a +
      (∑ k ∈ Finset.range ell, useCount (levelPlan ell b (k+1)) a) +
      Δ*[Kind.single].count a := by
    rw [originalsPlan,useCount_append,useCount_append,plan_range_inventory,useCount_replicate]
  have hlevel (a : Kind) (k : ℕ) (hk : k ∈ Finset.range ell) :=
    level_inventory ell b (k+1) (by omega) (Finset.mem_range.mp hk) hb₁ hb₂ a
  have take_last : takeP ell b ell = 0 ∧ takeQ ell b ell = 0 := by
    have h := (parent_counts ell b ell he le_rfl hb₂).1
    rw [carry_final] at h
    omega
  have hmainOutside (j : ℕ) (hj : ell < j) :
      ∀ k ∈ Finset.range ell,
        useCount (levelPlan ell b (k+1)) (.A j) = 0 ∧
        useCount (levelPlan ell b (k+1)) (.S j) = 0 ∧
        useCount (levelPlan ell b (k+1)) (.L j) = 0 := by
    intro k hk
    have H := Finset.mem_range.mp hk
    have hn : j ≠ k+1 := by omega
    by_cases h : j=k+1+1
    · have ht : k+1=ell := by omega
      simp [hlevel (.A j) k hk,hlevel (.S j) k hk,hlevel (.L j) k hk,hn,h,ht,take_last]
    · simp [hlevel (.A j) k hk,hlevel (.S j) k hk,hlevel (.L j) k hk,hn,h]
  cases z with
  | A j =>
    cases j with
    | zero =>
      rw [decom]
      have hzero : (∑ k ∈ Finset.range ell, useCount (levelPlan ell b (k+1)) (.A 0)) = 0 :=
        Finset.sum_eq_zero (fun k hk => by simp [hlevel (.A 0) k hk])
      by_cases h : g = Kind.S 0 <;> simp [hzero,originalHeader,useCount,tally,h,supply]
    | succ j =>
      by_cases hj : j+1 ≤ ell
      · rw [(planned_main_inventory ell b Δ g (j+1) (by omega) hj hb₁ hb₂).1]
        simp [supply,hj]
      · have H := hmainOutside (j+1) (by omega)
        have hz := Finset.sum_eq_zero (fun k hk => (H k hk).1)
        have hh := (originalHeader_main_end g (j+1) (by omega)).1
        simp [decom,hz,hh,supply,hj]
  | S j =>
    cases j with
    | zero =>
      rw [decom]
      have hzero : (∑ k ∈ Finset.range ell, useCount (levelPlan ell b (k+1)) (.S 0)) = 0 :=
        Finset.sum_eq_zero (fun k hk => by simp [hlevel (.S 0) k hk])
      by_cases h : g = Kind.S 0 <;> simp [hzero,originalHeader,useCount,tally,h,supply]
    | succ j =>
      by_cases hj : j+1 ≤ ell
      · rw [(planned_main_inventory ell b Δ g (j+1) (by omega) hj hb₁ hb₂).2.1]
        simp [supply,hj]
      · have H := hmainOutside (j+1) (by omega)
        have hz := Finset.sum_eq_zero (fun k hk => (H k hk).2.1)
        have hh := (originalHeader_main_end g (j+1) (by omega)).2.1
        simp [decom,hz,hh,supply,hj]
  | L j =>
    cases j with
    | zero =>
      rw [decom]
      have hzero : (∑ k ∈ Finset.range ell, useCount (levelPlan ell b (k+1)) (.L 0)) = 0 :=
        Finset.sum_eq_zero (fun k hk => by simp [hlevel (.L 0) k hk])
      by_cases h : g = Kind.S 0 <;> simp [hzero,originalHeader,useCount,tally,h,supply]
    | succ j =>
      by_cases hj : j+1 ≤ ell
      · rw [(planned_main_inventory ell b Δ g (j+1) (by omega) hj hb₁ hb₂).2.2]
        simp [supply,hj]
      · have H := hmainOutside (j+1) (by omega)
        have hz := Finset.sum_eq_zero (fun k hk => (H k hk).2.2)
        have hh := (originalHeader_main_end g (j+1) (by omega)).2.2
        simp [decom,hz,hh,supply,hj]
  | inter j =>
    have hz : (∑ k ∈ Finset.range ell, useCount (levelPlan ell b (k+1)) (.inter j)) =
        ∑ k ∈ Finset.range ell, if j=k+1 then 3*carryCount ell b (k+1) else 0 :=
      Finset.sum_congr rfl (fun k hk => hlevel (.inter j) k hk)
    rw [decom,hz,sum_succ_indicator]
    by_cases h : j=0
    · subst j
      by_cases hg : g=Kind.S 0 <;>
        simp [originalHeader,useCount,tally,hg,supply,carry_first ell b he hb₁ hb₂]
    · by_cases h' : j ≤ ell <;> by_cases hg : g=Kind.S 0 <;>
        simp [originalHeader,useCount,tally,hg,supply,h,h',show 1 ≤ j by omega,eq_comm]
  | bottom j =>
    have hz : (∑ k ∈ Finset.range ell, useCount (levelPlan ell b (k+1)) (.bottom j)) =
        ∑ k ∈ Finset.range ell, if j=k+1 then 2*carryCount ell b ((k+1)-1)-carryCount ell b (k+1) else 0 :=
      Finset.sum_congr rfl (fun k hk => hlevel (.bottom j) k hk)
    rw [decom,hz,sum_succ_indicator]
    cases j with
    | zero =>
      by_cases hg : g=Kind.S 0 <;> simp [originalHeader,useCount,tally,hg,supply]
    | succ j =>
      by_cases hg : g=Kind.S 0 <;> by_cases h : j+1 ≤ ell <;>
        simp [originalHeader,useCount,tally,hg,supply,h]
  | top =>
    rw [decom,Finset.sum_eq_zero (fun k hk => hlevel .top k hk)]
    by_cases hg : g=Kind.S 0 <;> simp [originalHeader,useCount,tally,hg,supply]
  | single =>
    rw [decom,Finset.sum_eq_zero (fun k hk => hlevel .single k hk)]
    by_cases hg : g=Kind.S 0 <;> simp [originalHeader,useCount,tally,hg,supply]
  | zero =>
    rw [decom,Finset.sum_eq_zero (fun k hk => hlevel .zero k hk)]
    by_cases hg : g=Kind.S 0 <;> simp [originalHeader,useCount,tally,hg,supply]

/-- A labelled supply of precisely the manuscript multiplicities. -/
abbrev Original (ell b Δ : ℕ) := Σ z : Kind, Fin (supply ell b Δ z)

theorem per_kind_encoding (ell b Δ : ℕ) (g : Kind)
    (he : 1 ≤ ell) (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell) :
    ∃ f : Fin (((originalsPlan ell b Δ g).map Prod.snd).flatten.length) ↪ Original ell b Δ,
      ∀ i, (f i).1 = (((originalsPlan ell b Δ g).map Prod.snd).flatten).get i := by
  classical
  let requests := ((originalsPlan ell b Δ g).map Prod.snd).flatten
  let rank (i : Fin requests.length) := (requests.take i.val).count (requests.get i)
  have hbound (i : Fin requests.length) : rank i < supply ell b Δ (requests.get i) := by
    have hC := originals_plan_capacity ell b Δ g (requests.get i) he hb₁ hb₂
    have hle : rank i+1 ≤ requests.count (requests.get i) := by
      have hprefix : (requests.take (i.val+1)).count (requests.get i) = rank i+1 := by
        rw [List.take_succ_eq_append_getElem (by exact i.isLt),List.count_append]
        simp [rank,List.get_eq_getElem]
      rw [← hprefix]
      exact (List.take_sublist _ _).count_le _
    exact lt_of_lt_of_le (Nat.lt_of_succ_le hle) hC
  let f (i : Fin requests.length) : Original ell b Δ := ⟨requests.get i,⟨rank i,hbound i⟩⟩
  refine ⟨⟨f,?_⟩,fun _ => rfl⟩
  intro i j heq
  have hk := congrArg Sigma.fst heq
  have hr : rank i = rank j :=
    congrArg (fun x : Original ell b Δ => x.2.val) heq
  have hlt (i j : Fin requests.length) (h : i < j) (hk : requests.get i = requests.get j) :
      rank i < rank j := by
    have ht : (requests.take (i.val+1)).count (requests.get i) = rank i+1 := by
      rw [List.take_succ_eq_append_getElem (by exact i.isLt),List.count_append]
      simp [rank,List.get_eq_getElem]
    have hle := (List.take_sublist_take (show i.val+1 ≤ j.val from h) requests).count_le (requests.get i)
    rw [ht,hk] at hle
    exact Nat.lt_of_succ_le hle
  exact le_antisymm (le_of_not_gt (fun h => (hlt j i h hk.symm).ne hr.symm))
    (le_of_not_gt (fun h => (hlt i j h hk).ne hr))

end MMS.FG
