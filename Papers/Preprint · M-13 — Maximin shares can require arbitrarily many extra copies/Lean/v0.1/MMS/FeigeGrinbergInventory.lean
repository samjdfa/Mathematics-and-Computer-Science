import MMS.FeigeGrinbergPlan

open scoped BigOperators

namespace MMS.FG

def useCount (B : List Planned) (g : Kind) := tally (B.map Prod.snd) g

theorem useCount_append (B C : List Planned) (g : Kind) :
    useCount (B++C) g = useCount B g+useCount C g := by
  simp [useCount,tally,List.count_append]

theorem useCount_replicate (n : ℕ) (B : Planned) (g : Kind) :
    useCount (List.replicate n B) g = n*B.2.count g := by
  induction n with
  | zero => simp [useCount,tally]
  | succ n ih =>
    have he : List.replicate (n+1) B = [B] ++ List.replicate n B := by simp
    rw [he,useCount_append,ih]
    simp [useCount,tally,Nat.succ_mul,Nat.add_comm]

theorem parent_inventory (ell b k : ℕ) (hk : 1 ≤ k) (he : k ≤ ell)
    (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell) :
    takeP ell b k ≤ openP ell b k ∧ takeQ ell b k ≤ openQ ell b k := by
  rcases lt_or_eq_of_le he with h | rfl
  · obtain ⟨hp,hq⟩ := before_final_open ell b k hk h hb₁ hb₂
    obtain ⟨_,hp',hq',_,_⟩ := parent_counts ell b k hk he hb₂
    exact ⟨hp.symm ▸ hp',hq.symm ▸ hq'⟩
  · have hn := (parent_counts ell b ell hk le_rfl hb₂).1
    rw [carry_final] at hn
    omega

/-- The inventory of each level plan as a function of the good's kind.
Only a parent level and its child level can contribute main goods. -/
theorem level_inventory (ell b k : ℕ) (hk : 1 ≤ k) (he : k ≤ ell)
    (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell) (g : Kind) :
    useCount (levelPlan ell b k) g =
      match g with
      | .A j => (if j=k then 3*openP ell b k else 0) + (if j=k+1 then 6*takeP ell b k else 0)
      | .S j => (if j=k then 2*openQ ell b k else 0) + (if j=k+1 then 4*takeQ ell b k else 0)
      | .L j => (if j=k then openQ ell b k else 0) + (if j=k+1 then 2*takeQ ell b k else 0)
      | .inter j => if j=k then 3*carryCount ell b k else 0
      | .bottom j => if j=k then 2*carryCount ell b (k-1)-carryCount ell b k else 0
      | _ => 0 := by
  obtain ⟨hp,hq⟩ := parent_inventory ell b k hk he hb₁ hb₂
  have htake := (parent_counts ell b k hk he hb₂).1
  have hb := actual_bottom_counts ell b k hk he hb₁ hb₂
  cases g with
  | A j =>
    by_cases h : j=k <;> by_cases h' : j=k+1
    · omega
    · subst j
      simp [levelPlan,useCount_append,useCount_replicate,ap,sq,lq,bp,bq,bottomP]
      omega
    · subst j
      simp [levelPlan,useCount_append,useCount_replicate,ap,sq,lq,bp,bq,h]
      omega
    · simp [levelPlan,useCount_append,useCount_replicate,ap,sq,lq,bp,bq,h,h',eq_comm]
  | S j =>
    by_cases h : j=k <;> by_cases h' : j=k+1
    · omega
    · subst j
      simp [levelPlan,useCount_append,useCount_replicate,ap,sq,lq,bp,bq,bottomQ]
      omega
    · subst j
      simp [levelPlan,useCount_append,useCount_replicate,ap,sq,lq,bp,bq,h]
      omega
    · simp [levelPlan,useCount_append,useCount_replicate,ap,sq,lq,bp,bq,h,h',eq_comm]
  | L j =>
    by_cases h : j=k <;> by_cases h' : j=k+1
    · omega
    · subst j
      simp [levelPlan,useCount_append,useCount_replicate,ap,sq,lq,bp,bq,bottomQ]
      omega
    · subst j
      simp [levelPlan,useCount_append,useCount_replicate,ap,sq,lq,bp,bq,h]
      omega
    · simp [levelPlan,useCount_append,useCount_replicate,ap,sq,lq,bp,bq,h,h',eq_comm]
  | inter j =>
    by_cases h : j = k
    · subst j
      simp [levelPlan,useCount_append,useCount_replicate,ap,sq,lq,bp,bq]
      omega
    · simp [levelPlan,useCount_append,useCount_replicate,ap,sq,lq,bp,bq,h,eq_comm]
  | bottom j =>
    by_cases h : j = k
    · subst j
      simpa [levelPlan,useCount_append,useCount_replicate,ap,sq,lq,bp,bq] using hb
    · simp [levelPlan,useCount_append,useCount_replicate,ap,sq,lq,bp,bq,h,eq_comm]
  | top | single | zero => simp [levelPlan,useCount_append,useCount_replicate,ap,sq,lq,bp,bq]

theorem plan_range_inventory (ell b n : ℕ) (g : Kind) :
    useCount ((List.range n).flatMap (fun k => levelPlan ell b (k+1))) g =
      ∑ k ∈ Finset.range n, useCount (levelPlan ell b (k+1)) g := by
  induction n with
  | zero => simp [useCount,tally]
  | succ n ih =>
    simp only [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [useCount_append,Finset.sum_range_succ,ih]

theorem sum_succ_indicator (n j : ℕ) (v : ℕ → ℕ) :
    (∑ k ∈ Finset.range n, if j=k+1 then v (k+1) else 0) =
      if 1 ≤ j ∧ j ≤ n then v j else 0 := by
  by_cases h : 1 ≤ j ∧ j ≤ n
  · have hj : j-1 < n := by omega
    have hs : j-1+1 = j := by omega
    rw [if_pos h,Finset.sum_eq_single (j-1)]
    · simp [hs]
    · intro k _ hn
      rw [if_neg (by omega)]
    · exact fun hn => (hn (Finset.mem_range.mpr hj)).elim
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun k hk => if_neg (by have := Finset.mem_range.mp hk; omega))

theorem sum_child_indicator (n j : ℕ) (v : ℕ → ℕ) :
    (∑ k ∈ Finset.range n, if j=k+1+1 then v (k+1) else 0) =
      if 2 ≤ j ∧ j ≤ n+1 then v (j-1) else 0 := by
  by_cases h : 2 ≤ j ∧ j ≤ n+1
  · have hj : j-2 < n := by omega
    have h₁ : j-2+1=j-1 := by omega
    have h₂ : j-2+1+1=j := by omega
    rw [if_pos h,Finset.sum_eq_single (j-2)]
    · simp [h₂,h₁]
    · intro k _ hn
      rw [if_neg (by omega)]
    · exact fun hn => (hn (Finset.mem_range.mpr hj)).elim
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun k hk => if_neg (by have := Finset.mem_range.mp hk; omega))

def originalHeader (g : Kind) : List Planned :=
  [(some false,[.top,.A 0,.A 0,.A 0]),
   (some false,[.inter 0,.S 0,.S 1,.L 1]),
   (some true,if g = .S 0 then [.inter 0,.S 0,.A 1,.A 1] else [.inter 0,.A 1,.A 1]),
   (some true,[.inter 0,.L 0,.S 1,.A 1])]

def originalsPlan (ell b Δ : ℕ) (g : Kind) : List Planned :=
  originalHeader g ++ (List.range ell).flatMap (fun k => levelPlan ell b (k+1)) ++
    List.replicate Δ (none,[Kind.single])

theorem openP_used (ell b j : ℕ) (hj : 2 ≤ j) (hb : b ≤ 2^ell) :
    openP ell b j+2*takeP ell b (j-1) = 2*carryCount ell b (j-1) := by
  have h := carry_capacity ell b (j-2) hb
  have hs : j-2+1=j-1 := by omega
  rw [hs] at h
  have hp : takeP ell b (j-1) ≤ carryCount ell b (j-1) := by
    unfold takeP
    split <;> split <;> split <;> simp_all [show j-1-1=j-2 by omega] <;> omega
  simp only [openP,if_neg (by omega : j ≠ 1)]
  omega

theorem openQ_used (ell b j : ℕ) (hj : 2 ≤ j) (hb : b ≤ 2^ell) :
    openQ ell b j+2*takeQ ell b (j-1) = 2*carryCount ell b (j-1) := by
  have h := carry_capacity ell b (j-2) hb
  have hs : j-2+1=j-1 := by omega
  rw [hs] at h
  have hq : takeQ ell b (j-1) ≤ carryCount ell b (j-1) := by
    unfold takeQ
    split <;> split <;> split <;> simp_all [show j-1-1=j-2 by omega] <;> omega
  simp only [openQ,if_neg (by omega : j ≠ 1)]
  omega

/-- The number of copies needed by the planned repair is exactly
the designated extra request: all regular main goods fit their
original inventories. -/
theorem planned_main_inventory (ell b Δ : ℕ) (g : Kind) (j : ℕ)
    (hj : 1 ≤ j) (hj' : j ≤ ell)
    (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell) :
    useCount (originalsPlan ell b Δ g) (.A j) = 3*(2*carryCount ell b (j-1)) ∧
    useCount (originalsPlan ell b Δ g) (.S j) = 2*(2*carryCount ell b (j-1)) ∧
    useCount (originalsPlan ell b Δ g) (.L j) = 2*carryCount ell b (j-1) := by
  classical
  have hl (a : Kind) : useCount (originalsPlan ell b Δ g) a =
      useCount (originalHeader g) a +
      (∑ k ∈ Finset.range ell, useCount (levelPlan ell b (k+1)) a) +
      Δ*[Kind.single].count a := by
    rw [originalsPlan,useCount_append,useCount_append,plan_range_inventory,useCount_replicate]
  have he : ∀ a, (∑ k ∈ Finset.range ell, useCount (levelPlan ell b (k+1)) a) =
      ∑ k ∈ Finset.range ell, match a with
        | .A v => (if v=k+1 then 3*openP ell b (k+1) else 0) +
            (if v=k+1+1 then 6*takeP ell b (k+1) else 0)
        | .S v => (if v=k+1 then 2*openQ ell b (k+1) else 0) +
            (if v=k+1+1 then 4*takeQ ell b (k+1) else 0)
        | .L v => (if v=k+1 then openQ ell b (k+1) else 0) +
            (if v=k+1+1 then 2*takeQ ell b (k+1) else 0)
        | .inter v => if v=k+1 then 3*carryCount ell b (k+1) else 0
        | .bottom v => if v=k+1 then 2*carryCount ell b (k+1-1)-carryCount ell b (k+1) else 0
        | _ => 0 := by
    intro a
    refine Finset.sum_congr rfl (fun k hk => ?_)
    exact level_inventory ell b (k+1) (by omega) (by have := Finset.mem_range.mp hk; omega) hb₁ hb₂ a
  have hA : useCount (originalHeader g) (.A j) = if j=1 then 3 else 0 := by
    by_cases h : j=1 <;> by_cases h' : g=Kind.S 0 <;>
      simp [originalHeader,useCount,tally,h,h',show j ≠ 0 by omega,eq_comm]
  have hS : useCount (originalHeader g) (.S j) = if j=1 then 2 else 0 := by
    by_cases h : j=1 <;> by_cases h' : g=Kind.S 0 <;>
      simp [originalHeader,useCount,tally,h,h',show j ≠ 0 by omega,eq_comm]
  have hL : useCount (originalHeader g) (.L j) = if j=1 then 1 else 0 := by
    by_cases h : j=1 <;> by_cases h' : g=Kind.S 0 <;>
      simp [originalHeader,useCount,tally,h,h',show j ≠ 0 by omega,eq_comm]
  rw [hl,hl,hl,he,he,he,hA,hS,hL]
  simp only [List.count_cons,List.count_nil,Kind.reduceCtorEq,if_false,add_zero,mul_zero,Finset.sum_add_distrib]
  rw [sum_succ_indicator,sum_succ_indicator,sum_succ_indicator,
    sum_child_indicator,sum_child_indicator,sum_child_indicator]
  simp only [hj,hj',and_self,if_true]
  by_cases h : j = 1
  · subst j
    have hcarry := carry_first ell b (by omega) hb₁ hb₂
    norm_num [openP,openQ,hcarry]
  · have H : 2 ≤ j ∧ j ≤ ell+1 := by omega
    simp only [if_neg h,if_pos H,zero_add]
    have hp := openP_used ell b j H.1 hb₂
    have hq := openQ_used ell b j H.1 hb₂
    omega

end MMS.FG
