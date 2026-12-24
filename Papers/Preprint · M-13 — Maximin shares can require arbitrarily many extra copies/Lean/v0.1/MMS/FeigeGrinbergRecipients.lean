import MMS.FeigeGrinbergSupply

open scoped BigOperators

namespace MMS.FG

def fixedCount (B : List Planned) (τ : Bool) :=
  (B.filter (fun r => r.1 == some τ)).length

def flexibleCount (B : List Planned) :=
  (B.filter (fun r => r.1 == none)).length

theorem plan_count_partition (B : List Planned) :
    fixedCount B false + fixedCount B true + flexibleCount B = B.length := by
  induction B with
  | nil => simp [fixedCount,flexibleCount]
  | cons b bs ih =>
    rcases b with ⟨(_ | (_ | _)),g⟩ <;>
      simp [fixedCount,flexibleCount] at ih ⊢ <;> omega

private theorem fixedCount_append (B C : List Planned) (τ : Bool) :
    fixedCount (B++C) τ = fixedCount B τ + fixedCount C τ := by
  simp [fixedCount]

private theorem flexCount_append (B C : List Planned) :
    flexibleCount (B++C) = flexibleCount B + flexibleCount C := by
  simp [flexibleCount]

private theorem level_fixed_count (ell b k : ℕ) (τ : Bool) :
    fixedCount (levelPlan ell b k) τ =
      if τ = groupForP k then 3*takeP ell b k else 3*takeQ ell b k := by
  cases h : groupForP k <;> cases τ <;> simp [levelPlan,fixedCount,h] <;> omega

private theorem level_flex_count (ell b k : ℕ) :
    flexibleCount (levelPlan ell b k) = bottomP ell b k+bottomQ ell b k := by
  simp [levelPlan,flexibleCount]

private theorem plan_fixed_sum (ell b Δ : ℕ) (g : Kind) (τ : Bool) :
    fixedCount (prescribedPlan ell b Δ g) τ =
      2+∑ k ∈ Finset.range ell, fixedCount (levelPlan ell b (k+1)) τ := by
  have h : ∀ n, fixedCount ((List.range n).flatMap (fun j => levelPlan ell b (j+1))) τ =
        ∑ k ∈ Finset.range n, fixedCount (levelPlan ell b (k+1)) τ := by
    intro n
    induction n with
    | zero => simp [fixedCount]
    | succ n ih =>
      simp only [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,Finset.sum_range_succ]
      rw [fixedCount_append,ih]
  rw [prescribedPlan,fixedCount_append,fixedCount_append,h]
  cases τ <;> simp [fixedCount]

theorem plan_flexible (ell b Δ : ℕ) (g : Kind) (he : 1 ≤ ell)
    (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell) :
    flexibleCount (prescribedPlan ell b Δ g) = b+Δ := by
  have h : ∀ n ≤ ell, flexibleCount ((List.range n).flatMap (fun j => levelPlan ell b (j+1))) =
        ∑ k ∈ Finset.range n, (2*carryCount ell b k-carryCount ell b (k+1)) := by
    intro n
    induction n with
    | zero => intro _; simp [flexibleCount]
    | succ n ih =>
      intro hn
      simp only [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,Finset.sum_range_succ]
      rw [flexCount_append,ih (by omega),level_flex_count,
        actual_bottom_counts ell b (n+1) (by omega) hn hb₁ hb₂,Nat.add_sub_cancel]
  rw [prescribedPlan,flexCount_append,flexCount_append,h ell le_rfl,(filler_totals ell b he hb₁ hb₂).1]
  simp [flexibleCount]

theorem plan_fixed_balance (ell b Δ : ℕ) (g : Kind) (he : 1 ≤ ell)
    (hb : b ≤ 2^ell) :
    fixedCount (prescribedPlan ell b Δ g) false ≤ fixedCount (prescribedPlan ell b Δ g) true+3 ∧
    fixedCount (prescribedPlan ell b Δ g) true ≤ fixedCount (prescribedPlan ell b Δ g) false+3 := by
  let d (k : ℕ) : ℤ := (fixedCount (levelPlan ell b (k+1)) false : ℤ) -
    fixedCount (levelPlan ell b (k+1)) true
  have hzero (k : ℕ) (hk : k < ell) (hn : k ≠ ell-2 ∨ ell=1) : d k = 0 := by
    by_cases hf : k+1=ell
    · have hz := (parent_counts ell b (k+1) (by omega) (by omega) hb).1
      rw [hf,carry_final] at hz
      have hp : takeP ell b (k+1) = 0 := by omega
      have hq : takeQ ell b (k+1) = 0 := by omega
      simp [d,level_fixed_count,hp,hq]
    · have hReg : k+1+1 < ell := by
        rcases hn with hn | he₀ <;> omega
      simp [d,level_fixed_count,takeP,takeQ,hReg]
  have hpos (k : ℕ) (hk : k < ell) : -3 ≤ d k ∧ d k ≤ 3 := by
    obtain ⟨_,_,_,hp,hq⟩ := parent_counts ell b (k+1) (by omega) (by omega) hb
    dsimp [d]
    rw [level_fixed_count,level_fixed_count]
    cases h : groupForP (k+1) <;> simp [h] <;> omega
  have hSum : -3 ≤ (∑ k ∈ Finset.range ell,d k) ∧ (∑ k ∈ Finset.range ell,d k) ≤ 3 := by
    by_cases he₀ : ell = 1
    · have hz := Finset.sum_eq_zero (fun k hk => hzero k (Finset.mem_range.mp hk) (Or.inr he₀))
      rw [hz]
      norm_num
    · have hk : ell-2 < ell := by omega
      rw [Finset.sum_eq_single (ell-2)]
      · exact hpos _ hk
      · exact fun k hK hn => hzero k (Finset.mem_range.mp hK) (Or.inl hn)
      · exact fun hn => (hn (Finset.mem_range.mpr hk)).elim
  rw [plan_fixed_sum,plan_fixed_sum]
  simp only [d,Finset.sum_sub_distrib,← Nat.cast_sum] at hSum
  omega

/-- Extend the prescribed group slots to both full recipient groups
by dividing the flexible slots between their remaining capacities. -/
theorem fill_group_slots {I : Type*} [Fintype I] [DecidableEq I]
    (force : I → Option Bool) (x₀ x₁ : ℕ)
    (hcap : x₀+x₁ = Fintype.card I)
    (h₀ : (Finset.univ.filter (fun i => force i = some false)).card ≤ x₀)
    (h₁ : (Finset.univ.filter (fun i => force i = some true)).card ≤ x₁) :
    ∃ groups : I → Bool, (∀ i g, force i = some g → groups i = g) ∧
      (Finset.univ.filter (fun i => groups i = false)).card = x₀ ∧
      (Finset.univ.filter (fun i => groups i = true)).card = x₁ := by
  classical
  let A := Finset.univ.filter (fun i => force i = some false)
  let B := Finset.univ.filter (fun i => force i = some true)
  let C := Finset.univ.filter (fun i => force i = none)
  have hAB : Disjoint A B := Finset.disjoint_left.mpr (fun i hi hj => by
    have a := (Finset.mem_filter.mp hi).2
    have b := (Finset.mem_filter.mp hj).2
    rw [a] at b
    contradiction)
  have hC : C = Finset.univ \ (A ∪ B) := by
    ext i
    cases h : force i with
    | none => simp [A,B,C,h]
    | some g => cases g <;> simp [A,B,C,h]
  have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ B))
  rw [← hC,Finset.card_union_of_disjoint hAB,Finset.card_univ] at hcard
  have hFree : x₀-A.card ≤ C.card := by omega
  obtain ⟨T,hT,ht⟩ := Finset.exists_subset_card_eq hFree
  let D := A ∪ T
  let groups (i : I) := if i ∈ D then false else true
  have hd : Disjoint A T := Finset.disjoint_left.mpr (fun i ha ht => by
    have a := (Finset.mem_filter.mp ha).2
    have b := (Finset.mem_filter.mp (hT ht)).2
    rw [a] at b
    contradiction)
  have hb : Disjoint B D := Finset.disjoint_left.mpr (fun i hi hj => by
    rcases Finset.mem_union.mp hj with hj | hj
    · exact Finset.disjoint_left.mp hAB hj hi
    · have a := (Finset.mem_filter.mp hi).2
      have b := (Finset.mem_filter.mp (hT hj)).2
      rw [a] at b
      contradiction)
  have hD : D.card = x₀ := by rw [Finset.card_union_of_disjoint hd,ht]; omega
  have h₁' : (Finset.univ.filter (fun i => groups i = false)) = D := by
    ext i
    by_cases hi : i ∈ D <;> simp [groups,hi]
  have h₂' : (Finset.univ.filter (fun i => groups i = true)) = Finset.univ \ D := by
    ext i
    by_cases hi : i ∈ D <;> simp [groups,hi]
  refine ⟨groups,?_,h₁' ▸ hD,?_⟩
  · intro i g hi
    cases g
    · have h := Finset.mem_union_left T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩ : i ∈ A)
      simp [groups,D,h]
    · have h : i ∉ D := fun hh => Finset.disjoint_left.mp hb
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩) hh
      simp [groups,h]
  · rw [h₂',Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,hD]
    omega

end MMS.FG
