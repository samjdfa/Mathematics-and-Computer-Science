import MMS.RetainedSplit

open scoped BigOperators

namespace MMS

open Trees List

private noncomputable def mark (pred : Item → Prop) (t : Item) : ℤ := by
  classical
  exact if pred t then 1 else 0

private theorem tot_range_sum (m : ℕ) (f : ℕ → ℤ) :
    tot (List.range m) f = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ,tot_append,ih,Finset.sum_range_succ]; simp

theorem inventory_moment (I : Good → Item) (m : ℕ) (pred : Item → Prop) :
    ((inventory I m pred).card : ℤ) = tot ((List.range m).map I) (mark pred) := by
  classical
  rw [tot_map,tot_range_sum,Finset.card_eq_sum_ones]
  push_cast
  simp [inventory,Finset.sum_filter,mark]

variable {A : Frame} {T U : Forest} {q : Quota} {d e m : ℕ}
  (L : Plan A T q d e) (K : Plan A U q d 0) (ht : Tree A.h T) (hu : Tree A.h U)
  (I : Good → Item) (hBook : (List.range m).map I = (book L K true).flatten)

include L K ht hu hBook in
theorem book_tree_stock (s : Bool) (u : ℕ) (hU : u ≤ A.M)
    (hPoint : u ∈ points A (if s then T else U)) :
    (inventory I m (treeZPrefix A s u)).card =
      (inventory I m (treeXPrefix A s u)).card+d := by
  classical
  have h := book_treePrefixGap L K ht hu s u hU hPoint
  have he : treePrefixGap A s u = fun t => mark (treeZPrefix A s u) t - mark (treeXPrefix A s u) t := by
    funext t
    cases t <;> simp [treePrefixGap,treeZPrefix,treeXPrefix,mark,below] <;> split_ifs <;> simp_all
  rw [he,tsub,← hBook,← inventory_moment,← inventory_moment] at h
  omega

include L K ht hu hBook in
theorem book_index_stocks (s : Bool) (j : ℕ) (hj : j < A.R) :
    (inventory I m (FirstPrefix s j)).card = (inventory I m (XEarlier s j)).card+d ∧
      (inventory I m (SecondPrefix s j)).card = (inventory I m (XEarlier s j)).card+2*d := by
  classical
  have h (second : Bool) :
      indexPrefixGap s j second = fun t =>
        mark (if second then SecondPrefix s j else FirstPrefix s j) t -
          mark (XEarlier s j) t := by
    funext t
    cases t <;> cases second <;>
      simp [indexPrefixGap,FirstPrefix,SecondPrefix,XEarlier,mark] <;> split_ifs <;> simp_all <;> omega
  have hstock (second : Bool) := book_indexPrefixGap L K ht hu s second j hj
  refine ⟨?_,?_⟩
  · have h₁ := hstock false
    rw [h,tsub,← hBook,← inventory_moment,← inventory_moment] at h₁
    simp only [Bool.false_eq_true,if_false,one_mul] at h₁
    omega
  · have h₁ := hstock true
    rw [h,tsub,← hBook,← inventory_moment,← inventory_moment] at h₁
    simp only [↓reduceIte] at h₁
    omega

include L K ht hu hBook in
theorem book_best_stock : (inventory I m (fun t => t = .boost .best)).card = d := by
  have h := book_best L K ht hu
  have he : isBest = mark (fun t => t = .boost .best) := by
    funext t
    cases t with
    | boost d => cases d <;> rfl
    | _ => rfl
  rw [he,← hBook,← inventory_moment] at h
  exact_mod_cast h

include L K ht hu hBook in
theorem book_mid_stock (k : ℕ) (hk : k < A.h) :
    (inventory I m (fun t => t = .boost (.mid k))).card = q k := by
  have h := book_coin L K ht hu k hk
  have he : Item.coin k = mark (fun t => t = .boost (.mid k)) := by
    classical
    funext t
    cases t with
    | boost d => cases d <;> simp [Item.coin,mark]
    | _ => rfl
  rw [he,← hBook,← inventory_moment] at h
  exact_mod_cast h

private theorem portion_index_plus {T : Forest} {e : ℕ} (L : Plan A T q d e) (ht : Tree A.h T)
    (t own s : Bool) (j : ℕ) (hj : j < A.R) :
    portion L t own (mark (XPlus s j)) = if t=s then d else 0 := by
  classical
  let f := mark (XPlus s j)
  rw [portion_formula,column_cost L ht _ (fun _ => 0)
    (by intro k x; simp [term,f,mark,XPlus,Slot.partner])]
  have hi (k : ℕ) : term t own f (.index k) = if t=s ∧ k=j then 1 else 0 := by
    cases own <;> simp [term,f,mark,XPlus,Slot.partner] <;> split_ifs <;> simp_all
  have ht' : tot (List.range A.R) (fun k => if t=s ∧ k=j then (1:ℤ) else 0) =
      if t=s then 1 else 0 := by
    rw [tot_range_sum]
    by_cases hs : t=s
    · simp only [hs,true_and,if_true]
      rw [Finset.sum_eq_single j]
      · simp
      · exact fun k _ hk => if_neg hk
      · exact fun h => (h (Finset.mem_range.mpr hj)).elim
    · simp [hs]
  simp only [hi,ht',term,f,mark,XPlus,Slot.partner,↓reduceIte,add_zero,
    mul_zero,zero_add,tot_const]
  split <;> simp

include L K ht hu hBook in
theorem book_plus_stock (s : Bool) (j : ℕ) (hj : j < A.R) :
    (inventory I m (XPlus s j)).card = d := by
  have h := inventory_moment I m (XPlus s j)
  rw [hBook,book_tot,portion_index_plus L ht _ _ _ j hj,portion_index_plus K hu _ _ _ j hj] at h
  cases s <;> simp [mark,XPlus] at h <;> omega

private theorem portion_preferred {T : Forest} {e : ℕ} (L : Plan A T q d e) (ht : Tree A.h T)
    (t own s : Bool) :
    portion L t own (mark (fun u => u = .p s true)) = if t=s then A.R*d else 0 := by
  classical
  let f := mark (fun u => u = .p s true)
  have hi (k : ℕ) : term t own f (.index k) = if t=s then 1 else 0 := by
    cases own <;> simp [term,f,mark,Slot.partner]
  rw [portion_formula,column_cost L ht _ (fun _ => 0)
    (by intro k u; simp [term,f,mark])]
  simp [hi,term,f,mark]
  split <;> push_cast <;> ring

include L K ht hu hBook in
theorem book_preferred_stock (s : Bool) :
    (inventory I m (fun t => t = .p s true)).card = A.R*d := by
  have h := inventory_moment I m (fun t => t = .p s true)
  rw [hBook,book_tot,portion_preferred L ht,portion_preferred K hu] at h
  cases s <;> simp [mark] at h <;> exact_mod_cast h

include L K hBook in
theorem book_W_stock : (inventory I m HighW).card = A.R*d := by
  classical
  have h := inventory_moment I m HighW
  rw [hBook,book_tot] at h
  have hz {F : Forest} {f : ℕ} (Q : Plan A F q d f) (s own : Bool) :
      portion Q s own (mark HighW) = 0 := by
    rw [portion_formula]
    have H (x : Slot) : term s own (mark HighW) x = 0 := by
      cases x <;> simp [term,mark,HighW]
    simp [H,mark,HighW]
  rw [hz,hz] at h
  simp [mark,HighW] at h
  exact_mod_cast h

include L K hBook in
theorem book_high_stock :
    (originalHigh I m).card = (book L K true).length := by
  classical
  have h := inventory_moment I m High
  have hT : ∀ b ∈ book L K true, tot b (mark High) = 1 := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · unfold side at hb
        rcases List.mem_append.mp hb with hb | hb
        · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hb
          simp [zTriple,mark,High]
        · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
          simp [yTriple,mark,High]
      · unfold side at hb
        rcases List.mem_append.mp hb with hb | hb
        · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hb
          simp [zTriple,mark,High]
        · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
          simp [yTriple,mark,High]
    · obtain rfl := List.eq_of_mem_replicate hb
      simp [wTriple,mark,High]
  rw [hBook,sum_flatten,tcongr hT,tot_const,mul_one] at h
  exact_mod_cast h

end MMS
