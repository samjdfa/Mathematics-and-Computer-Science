import MMS.FeigeGrinbergExact

open scoped BigOperators

namespace MMS.FG

private def soloP (ell b : ℕ) (τ : Bool) (k : ℕ) :=
  if parity τ k = 1 then carryCount ell b k else 0

private def soloQ (ell b : ℕ) (τ : Bool) (k : ℕ) :=
  if parity τ k = 1 then 0 else carryCount ell b k

private def soloBP (ell b : ℕ) (τ : Bool) (k : ℕ) :=
  if parity τ (k+1) = 1 then 2*carryCount ell b k-carryCount ell b (k+1) else 0

private def soloBQ (ell b : ℕ) (τ : Bool) (k : ℕ) :=
  if parity τ (k+1) = 1 then 0 else 2*carryCount ell b k-carryCount ell b (k+1)

private theorem solo_step_tally (ell b : ℕ) (τ : Bool) (k : ℕ) (a : Kind) :
    tally (soloInter ell b τ k ++ soloBottom ell b τ k) a =
      match a with
      | .A j => (if j=k then 3*soloP ell b τ k else 0) +
          (if j=k+1 then 3*(2*soloP ell b τ k+soloBP ell b τ k) else 0)
      | .S j => (if j=k then 2*soloQ ell b τ k else 0) +
          (if j=k+1 then 2*(2*soloQ ell b τ k+soloBQ ell b τ k) else 0)
      | .L j => (if j=k then soloQ ell b τ k else 0) +
          (if j=k+1 then 2*soloQ ell b τ k+soloBQ ell b τ k else 0)
      | .inter j => if j=k then 3*carryCount ell b k else 0
      | .bottom j => if j=k+1 then 2*carryCount ell b k-carryCount ell b (k+1) else 0
      | _ => 0 := by
  cases a <;>
    simp only [soloInter,soloBottom,soloP,soloQ,soloBP,soloBQ] <;> split_ifs <;>
    simp_all [tally,interBundles,bottomBundles,ap,sq,lq,bp,bq,List.count_flatten,
      show k ≠ k+1 by omega,show k+1 ≠ k by omega,eq_comm] <;> omega

private theorem solo_list_tally (n : ℕ) (f : ℕ → List (List Kind)) (a : Kind) :
    tally ((List.range n).flatMap f) a = ∑ k ∈ Finset.range n, tally (f k) a := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,Finset.sum_range_succ]
    simp only [tally,List.flatten_append,List.count_append,List.flatMap_singleton] at ih ⊢
    rw [ih]

private theorem solo_sum_indicator (ell j : ℕ) (v : ℕ → ℕ) :
    (∑ k ∈ Finset.range ell, if j=k then v k else 0) = if j < ell then v j else 0 := by
  by_cases h : j < ell
  · rw [if_pos h,Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk.symm]
    · exact fun H => (H (Finset.mem_range.mpr h)).elim
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun k hk => if_neg (fun he => h (he.symm ▸ Finset.mem_range.mp hk)))

private theorem solo_carry_tally (ell b : ℕ) (τ : Bool) (k : ℕ) (hb : b ≤ 2^ell) :
    2*soloP ell b τ k + soloBP ell b τ k + soloP ell b τ (k+1) = 2*carryCount ell b k ∧
    2*soloQ ell b τ k + soloBQ ell b τ k + soloQ ell b τ (k+1) = 2*carryCount ell b k := by
  have hc := carry_capacity ell b k hb
  have hh := parity_next τ k
  unfold parity at hh
  unfold soloP soloQ soloBP soloBQ parity
  split_ifs at hh ⊢ <;> omega

theorem carry_outside (ell b j : ℕ) (hj : ell ≤ j) : carryCount ell b j = 0 := by
  simp [carryCount,show ¬ j+1 < ell by omega,show j+1 ≠ ell by omega]

/-- The exact individual division uses each positive original,
with the prescribed multiplicity. The zero-valued goods may be
adjoined to any one bundle. -/
theorem solo_division_inventory (ell b Δ : ℕ) (τ : Bool) (he : 1 ≤ ell)
    (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell) (a : Kind) :
    tally (soloDivision ell b Δ τ) a = if a = .zero then 0 else supply ell b Δ a := by
  classical
  have hsum : tally (soloDivision ell b Δ τ) a =
      (soloTop τ).count a + (∑ k ∈ Finset.range ell, tally
        (soloInter ell b τ k ++ soloBottom ell b τ k) a) + Δ*[Kind.single].count a := by
    unfold soloDivision
    simp only [tally,List.flatten_cons,List.flatten_append,List.count_append]
    rw [← show tally ((List.range ell).flatMap (fun k => soloInter ell b τ k ++ soloBottom ell b τ k)) a =
      _ from solo_list_tally ell _ a]
    induction Δ with
    | zero => simp
    | succ Δ ih => simp [List.replicate_succ,List.count_append] at *; omega
  rw [hsum]
  have hrs (k : ℕ) := solo_carry_tally ell b τ k hb₂
  cases a with
  | A j =>
    simp only [solo_step_tally,Finset.sum_add_distrib]
    rw [solo_sum_indicator,sum_succ_indicator]
    by_cases h : j=0
    · subst j
      cases τ <;> simp [soloTop,soloP,parity,supply,show 0<ell by omega,carry_first ell b he hb₁ hb₂]
    · cases j with
      | zero => exact (h rfl).elim
      | succ j =>
        by_cases hj : j+1 ≤ ell
        · have H := (hrs j).1
          by_cases hEq : j+1=ell
          · have hp : soloP ell b τ (j+1) = 0 := by simp [soloP,carry_outside ell b _ (by omega),hEq]
            cases τ <;> simp [soloTop,supply,hj,hEq,hp] at * <;> omega
          · cases τ <;> simp [soloTop,supply,hj,show j+1<ell by omega] <;> omega
        · cases τ <;> simp [soloTop,supply,hj,show ¬ j+1<ell by omega]
  | S j =>
    simp only [solo_step_tally,Finset.sum_add_distrib]
    rw [solo_sum_indicator,sum_succ_indicator]
    by_cases h : j=0
    · subst j
      cases τ <;> simp [soloTop,soloQ,parity,supply,show 0<ell by omega,carry_first ell b he hb₁ hb₂]
    · cases j with
      | zero => exact (h rfl).elim
      | succ j =>
        by_cases hj : j+1 ≤ ell
        · have H := (hrs j).2
          by_cases hEq : j+1=ell
          · have hp : soloQ ell b τ (j+1) = 0 := by simp [soloQ,carry_outside ell b _ (by omega),hEq]
            cases τ <;> simp [soloTop,supply,hj,hEq,hp] at * <;> omega
          · cases τ <;> simp [soloTop,supply,hj,show j+1<ell by omega] <;> omega
        · cases τ <;> simp [soloTop,supply,hj,show ¬ j+1<ell by omega]
  | L j =>
    simp only [solo_step_tally,Finset.sum_add_distrib]
    rw [solo_sum_indicator,sum_succ_indicator]
    by_cases h : j=0
    · subst j
      cases τ <;> simp [soloTop,soloQ,parity,supply,show 0<ell by omega,carry_first ell b he hb₁ hb₂]
    · cases j with
      | zero => exact (h rfl).elim
      | succ j =>
        by_cases hj : j+1 ≤ ell
        · have H := (hrs j).2
          by_cases hEq : j+1=ell
          · have hp : soloQ ell b τ (j+1) = 0 := by simp [soloQ,carry_outside ell b _ (by omega),hEq]
            cases τ <;> simp [soloTop,supply,hj,hEq,hp] at * <;> omega
          · cases τ <;> simp [soloTop,supply,hj,show j+1<ell by omega] <;> omega
        · cases τ <;> simp [soloTop,supply,hj,show ¬ j+1<ell by omega]
  | inter j =>
    simp only [solo_step_tally]
    rw [solo_sum_indicator]
    by_cases hj : j < ell
    · cases τ <;> simp [soloTop,supply,hj]
    · cases τ <;> simp [soloTop,supply,hj,carry_outside ell b j (by omega)]
  | bottom j =>
    simp only [solo_step_tally]
    rw [sum_succ_indicator]
    cases j <;> cases τ <;> simp [soloTop,supply]
  | top | single | zero =>
    cases τ <;> simp [solo_step_tally,soloTop,supply]

/-- Appending all zero-valued goods to the top bundle gives an exact
partition of the entire inventory at the kind level. -/
def completeSolo (ell b Δ : ℕ) (τ : Bool) : List (List Kind) :=
  (List.replicate (3*Δ) .zero ++ soloTop τ) ::
    ((List.range ell).flatMap (fun k => soloInter ell b τ k ++ soloBottom ell b τ k)) ++
      List.replicate Δ [.single]

theorem completeSolo_inventory (ell b Δ : ℕ) (τ : Bool) (he : 1 ≤ ell)
    (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell) (a : Kind) :
    tally (completeSolo ell b Δ τ) a = supply ell b Δ a := by
  have h := solo_division_inventory ell b Δ τ he hb₁ hb₂ a
  have h' : tally (completeSolo ell b Δ τ) a =
      (List.replicate (3*Δ) Kind.zero).count a + tally (soloDivision ell b Δ τ) a := by
    simp [tally,completeSolo,soloDivision,List.count_append,add_assoc]
  rw [h',h]
  by_cases he : a = .zero
  · subst a
    simp [supply]
  · simp [he]

end MMS.FG
