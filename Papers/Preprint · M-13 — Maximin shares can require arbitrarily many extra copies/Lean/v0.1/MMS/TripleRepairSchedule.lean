import MMS.TripleRepairGreedy

open scoped BigOperators

namespace MMS.Rounding

variable {n : ℕ}

private noncomputable def allocationLoad {m : ℕ} (B : Fin m → Finset (Fin (3*n))) (g : Fin (3*n)) : ℕ :=
  (MMS.Ordered.recipients B g).card

theorem total_triple_load {m : ℕ} (B : Fin m → Finset (Fin (3*n)))
    (h : ∀ i, (B i).card=3) : (∑ g, allocationLoad B g)=3*m := by
  classical
  simp only [allocationLoad,MMS.Ordered.recipients,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]
  have hS (i : Fin m) : (∑ g, if g ∈ B i then (1:ℕ) else 0)=3 := by
    rw [← Finset.sum_filter,show Finset.univ.filter (fun g => g ∈ B i)=B i by ext g; simp]
    simp [h]
  simp [hS,mul_comm]

private theorem append_load {m : ℕ} (B : Fin m → Finset (Fin (3*n))) (C : Finset (Fin (3*n)))
    (g : Fin (3*n)) : allocationLoad (Fin.lastCases C B) g =
      allocationLoad B g + if g ∈ C then 1 else 0 := by
  classical
  simp only [allocationLoad,MMS.Ordered.recipients,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Fin.sum_univ_castSucc]
  simp

private theorem copies_eq_doubled {m : ℕ} (B : Fin m → Finset (Fin (3*n)))
    (h : ∀ g, allocationLoad B g≤2) :
    MMS.Ordered.copies B=((Finset.univ : Finset (Fin (3*n))).filter
      (fun g => allocationLoad B g=2)).card := by
  classical
  unfold MMS.Ordered.copies
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  exact Finset.sum_congr rfl (fun g _ => by
    change allocationLoad B g-1=(if allocationLoad B g=2 then 1 else 0)
    have hG := h g
    split_ifs <;> omega)

/-- With fewer busy goods than choices, at least one triple is
admissible. If every original has load at most two, adding an
admissible triple costs at most its cardinality. -/
theorem choose_available_triple (B : Fin n → Finset (Fin (3*n))) (load : Fin (3*n) → ℕ)
    (hSize : ∀ i, (B i).card=3) (hLoad : ∀ g, load g≤2)
    (hDis : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hRoom : ((Finset.univ : Finset (Fin (3*n))).filter (fun g => load g=2)).card<n) :
    ∃ j, (∀ g ∈ B j, load g≠2) ∧ tripleLoad load (B j)≤3 := by
  classical
  let blocked := (Finset.univ : Finset (Fin n)).filter (fun j => ∃ g ∈ B j, load g=2)
  have hBlocked : blocked.card<n := (busy_triple_count B load hDis).trans_lt hRoom
  obtain ⟨j,hj⟩ : ∃ j, j ∉ blocked := by
    by_contra hn
    push_neg at hn
    have he : blocked=Finset.univ := Finset.eq_univ_of_forall hn
    rw [he,Finset.card_univ,Fintype.card_fin] at hBlocked
    omega
  have hFree (g : Fin (3*n)) (hg : g ∈ B j) : load g≠2 :=
    fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g,hg,h⟩)
  refine ⟨j,hFree,?_⟩
  calc
    _ ≤ ∑ g ∈ B j, 1 := Finset.sum_le_sum (fun g hg => by have := hLoad g; have := hFree g hg; omega)
    _ = _ := by simp [hSize]

/-- Iterate the exact greedy load criterion. The supplied
arithmetic reserve bounds the true number of copies after each
recipient; carries and repeat copies cannot occur. -/
theorem rounding_from_greedy_schedule
    (v : Fin n → Fin (3*n) → ℚ) (target : Fin n → ℚ) (h : TriplePartitions v target)
    (c bound : ℕ → ℕ) (hStart : bound 0=0)
    (hBudget : ∀ j<n, bound j+c j≤bound (j+1))
    (hRoom : ∀ j<n, 3*j+(c j-1)*bound j<(c j+1)*n ∨
      (bound j<n ∧ 3≤c j)) :
    ∃ B : MMS.Ordered.Allocation (Fin n) (Fin (3*n)),
      (∀ a, target a≤∑ g ∈ B a, v a g) ∧
      MMS.Ordered.copies B≤bound n ∧
      ∀ g, (MMS.Ordered.recipients B g).card≤2 := by
  classical
  have hp (m : ℕ) (hm : m≤n) :
      ∃ B : Fin m → Finset (Fin (3*n)),
        (∀ a, (B a).card=3) ∧
        (∀ a : Fin m, target (Fin.castLE hm a)≤∑ g ∈ B a, v (Fin.castLE hm a) g) ∧
        (∀ g, allocationLoad B g≤2) ∧
        ((Finset.univ : Finset (Fin (3*n))).filter (fun g => allocationLoad B g=2)).card≤bound m := by
    induction m with
    | zero =>
      let B : Fin 0 → Finset (Fin (3*n)) := Fin.elim0
      exact ⟨B,Fin.elim0,Fin.elim0,by simp [allocationLoad,MMS.Ordered.recipients],
        by simp [allocationLoad,MMS.Ordered.recipients,hStart]⟩
    | succ m ih =>
      obtain ⟨B,hSize,hValue,hCap,hBound⟩ := ih (by omega)
      let a : Fin n := ⟨m,by omega⟩
      obtain ⟨P,hPSize,hCover,hPV⟩ := h a
      have hd : Pairwise (fun i j => Disjoint (P i) (P j)) := by
        intro i j he
        apply Finset.disjoint_left.mpr
        intro g hi hj
        obtain ⟨s,_,hs⟩ := hCover g
        exact he ((hs i hi).trans (hs j hj).symm)
      have hChoice : ∃ j, (∀ g ∈ P j, allocationLoad B g≠2) ∧
          tripleLoad (allocationLoad B) (P j)≤c m := by
        rcases hRoom m a.isLt with h | ⟨hAvailable,hC⟩
        · apply choose_low_load_triple P (allocationLoad B) (c m) hd
            (fun g => (hCover g).exists)
          rw [total_triple_load B hSize,Fintype.card_fin]
          exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hBound) _).trans_lt h
        · obtain ⟨j,hFree,hLow⟩ := choose_available_triple P (allocationLoad B) hPSize hCap hd
            (hBound.trans_lt hAvailable)
          exact ⟨j,hFree,hLow.trans hC⟩
      obtain ⟨j,hFree,hLow⟩ := hChoice
      let C := Fin.lastCases (P j) B
      have hLoads := doubled_goods_after_triple (allocationLoad B) (P j) hCap hFree
      have hSame : allocationLoad C =
          fun g => allocationLoad B g + if g ∈ P j then 1 else 0 := funext (append_load B _)
      rw [← hSame] at hLoads
      refine ⟨C,?_,?_,hLoads.1,hLoads.2.trans ?_⟩
      · exact Fin.lastCases (by simpa [C] using hPSize j) (fun i => by simpa [C] using hSize i)
      · exact Fin.lastCases (by simpa [C,a,Fin.last] using hPV j) (fun i => by
          simpa [C,Fin.castLE,Fin.castSucc] using hValue i)
      · exact (Nat.add_le_add hBound hLow).trans (hBudget m a.isLt)
  obtain ⟨B,_,hV,hCap,hC⟩ := hp n le_rfl
  exact ⟨B,by simpa using hV,by rwa [copies_eq_doubled B hCap],hCap⟩

def shortLoadCap (n j busy : ℕ) : ℕ :=
  if 3*j<n then 0 else if 3*j<2*n then 1 else if 3*j+busy<3*n then 2 else 3

def shortLoadBudget (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => shortLoadBudget n j+shortLoadCap n j (shortLoadBudget n j)

theorem shortLoadBudget_available (n j : ℕ) (hn : n≤14) (hj : j<n) :
    shortLoadBudget n j<n := by
  interval_cases n <;> interval_cases j <;> decide

theorem shortLoadBudget_total (n : ℕ) (hn : n≤14) : shortLoadBudget n n≤18 := by
  interval_cases n <;> decide

/-- The directly realizable short schedules establish the same
18-roundBudget cap and one-copy-per-good statement without an
external augmentation theorem for populations through fourteen. -/
theorem rounding_short_population (hn : 0<n) (hSmall : n≤14)
    (v : Fin n → Fin (3*n) → ℚ) (target : Fin n → ℚ) (h : TriplePartitions v target) :
    ∃ b : MMS.Ordered.Allocation (Fin n) (Fin (3*n)),
      (∀ a, target a≤∑ g ∈ b a, v a g) ∧
      MMS.Ordered.copies b≤18*roundBudget n ∧
      ∀ g, (MMS.Ordered.recipients b g).card≤2 := by
  have hR : 1≤roundBudget n := by
    by_contra h
    have hZ : roundBudget n=0 := by omega
    have hh := roundBudget_spec n hn
    simp [hZ] at hh
    omega
  let budget := shortLoadBudget n
  let cost (j : ℕ) := shortLoadCap n j (budget j)
  have hRoom (j : ℕ) (hj : j<n) :
      3*j+(cost j-1)*budget j<(cost j+1)*n ∨ (budget j<n ∧ 3≤cost j) := by
    unfold cost shortLoadCap
    split_ifs with h₀ h₁ h₂
    · exact Or.inl (by simpa using h₀)
    · exact Or.inl (by simpa using h₁)
    · exact Or.inl (by simpa [mul_comm] using h₂)
    · exact Or.inr ⟨shortLoadBudget_available n j hSmall hj,le_rfl⟩
  obtain ⟨B,hV,hCost,hCap⟩ := rounding_from_greedy_schedule v target h cost budget rfl
    (fun _ _ => le_rfl) hRoom
  exact ⟨B,hV,hCost.trans ((shortLoadBudget_total n hSmall).trans (by omega)),hCap⟩

end MMS.Rounding
