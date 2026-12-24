import MMS.RetainedRoles
import MMS.Mass

namespace MMS

open Trees List
open scoped Classical
noncomputable section

variable {A : Frame} {d e : ℕ} {T U : Forest} {q : Quota}

/-- Before allocation losses the tree prefix has d more Z bounds
than unreduced X requirements at each leaf point. -/
def treePrefixGap (A : Frame) (s : Bool) (u : ℕ) : Item → ℤ
  | .z t r => if t = s then below u (Slot.bound A r.1) else 0
  | .x t x => if t = s then -(below u (X.low A x)) else 0
  | _ => 0

private theorem portion_treePrefixGap (L : Plan A T q d e) (ht : Tree A.h T)
    (s t own : Bool) (u : ℕ) (hu : u ≤ A.M) :
    portion L t own (treePrefixGap A s u) =
      if t = s ∧ u ∈ points A T then d else 0 := by
  let f := treePrefixGap A s u
  let z (r : Slot) := if t = s then below u (Slot.bound A r) else 0
  have hz : tot L.rows (fun r => f (.z t r)) = tot (columnOf L) z := by
    simpa [f,z,treePrefixGap,tot_map] using tperm L.bounds z
  have hlarge : ¬ A.F ≤ u := by have := A.cap_min; have := A.mpos; omega
  have hbase (j : ℕ) : ¬ A.base j ≤ u := by have := A.base_min j; have := A.mpos; omega
  rw [portion_formula,hz,← tadd]
  rw [column_cost L ht _ (fun _ => 0) (by intro k y; simp [z,term,f,treePrefixGap,Slot.partner,X.low,Slot.bound])]
  have hleaf (v : ℕ) : z (.leaf v) + term t own f (.leaf v) =
      if t = s ∧ v = u then 1 else 0 := by
    simp [z,term,f,treePrefixGap,Slot.partner,Slot.bound,X.low,below]
    split_ifs <;> omega
  have hindex (j : ℕ) : z (.index j) + term t own f (.index j) = 0 := by
    simp [z,term,f,treePrefixGap,Slot.partner,Slot.bound,X.low,below,hbase j,hlarge]
  simp only [hleaf,hindex,z,term,f,treePrefixGap,Slot.partner,Slot.bound,X.low,below,hlarge,
    ↓reduceIte,neg_zero,add_zero,ite_self,mul_zero,zero_add,tot_const]
  by_cases he : t = s
  · simp only [he,true_and]
    rw [count_tot]
    have hn := List.nodup_iff_count_le_one.mp (points A T).nodup_toList u
    by_cases hp : u ∈ points A T
    · have hpos := List.count_pos_iff.mpr (Finset.mem_toList.mpr hp)
      rw [show (points A T).toList.count u = 1 by omega]
      simp [hp]
    · rw [List.count_eq_zero.mpr (by simpa using hp)]
      simp [hp]
  · simp [he,tot_const]

theorem book_treePrefixGap (L : Plan A T q d e) (K : Plan A U q d 0)
    (ht : Tree A.h T) (hu : Tree A.h U) (s : Bool) (r : ℕ) (hr : r ≤ A.M)
    (hp : r ∈ points A (if s then T else U)) :
    tot (book L K true).flatten (treePrefixGap A s r) = d := by
  rw [book_tot,portion_treePrefixGap L ht _ _ _ hr,portion_treePrefixGap K hu _ _ _ hr]
  cases s <;> simp_all [treePrefixGap]

def ZInPrefix (j : ℕ) : Slot → Prop
  | .leaf _ | .mid _ _ => True
  | .top _ => False
  | .index k => k ≤ j

def Earlier (j : ℕ) : X → Prop
  | .small _ => True
  | .large => False
  | .ix k _ => k < j

/-- The high goods in the first prefix after subtracting earlier
partner goods. Including the current Y goods produces the second. -/
def indexPrefixGap (s : Bool) (j : ℕ) (second : Bool) : Item → ℤ
  | .z t r => if t = s ∧ ZInPrefix j r.1 then 1 else 0
  | .y t k => if t = s ∧ (k < j ∨ (second = true ∧ k = j)) then 1 else 0
  | .x t x => if t = s ∧ Earlier j x then -1 else 0
  | _ => 0

private theorem portion_indexPrefixGap (L : Plan A T q d e) (ht : Tree A.h T)
    (s t own second : Bool) (j : ℕ) (hj : j < A.R) :
    portion L t own (indexPrefixGap s j second) =
      if t=s then (if second then 2 else 1)*(d:ℤ) else 0 := by
  let f := indexPrefixGap s j second
  let z (r : Slot) := if t = s ∧ ZInPrefix j r then (1:ℤ) else 0
  have hz : tot L.rows (fun r => f (.z t r)) = tot (columnOf L) z := by
    simpa [f,z,indexPrefixGap,tot_map] using tperm L.bounds z
  rw [portion_formula,hz,← tadd]
  rw [column_cost L ht _ (fun _ => 0) (by
    intro k y
    by_cases h : t=s <;> simp [z,term,f,indexPrefixGap,Slot.partner, ZInPrefix,Earlier,h])]
  have hindex (k : ℕ) : z (.index k) + term t own f (.index k) =
      if t=s then (if second then 2 else 1)*(if k=j then (1:ℤ) else 0) else 0 := by
    by_cases h : t = s
    · rcases lt_trichotomy k j with hlt | rfl | hgt
      · have hn : k ≠ j := ne_of_lt hlt
        simp [z,term,f,indexPrefixGap,ZInPrefix,Earlier,Slot.partner,h,hlt,hn,hlt.le]
      · cases second <;> simp [z,term,f,indexPrefixGap,ZInPrefix,Earlier,Slot.partner,h]
      · simp [z,term,f,indexPrefixGap,ZInPrefix,Earlier,Slot.partner,h,
          not_lt_of_ge hgt.le,not_le_of_gt hgt,ne_of_gt hgt]
    · simp [z,term,f,indexPrefixGap,h]
  have hleaf (u : ℕ) : z (.leaf u) + term t own f (.leaf u) = 0 := by
    by_cases h : t=s <;> simp [z,term,f,indexPrefixGap,Slot.partner,ZInPrefix,Earlier,h]
  simp only [hleaf,hindex,z,term,f,indexPrefixGap,ZInPrefix,Slot.partner,Earlier,false_and,
    ↓reduceIte,add_zero,mul_zero,zero_add,tot_const]
  by_cases h : t = s
  · simp only [h,↓reduceIte,tmul,count_tot]
    have hcount := List.nodup_iff_count_le_one.mp (List.nodup_range (n := A.R)) j
    have hpos := List.count_pos_iff.mpr (List.mem_range.mpr hj)
    rw [show (List.range A.R).count j = 1 by omega]
    simp
    ring
  · simp [h,tot_const]

theorem book_indexPrefixGap (L : Plan A T q d e) (K : Plan A U q d 0)
    (ht : Tree A.h T) (hu : Tree A.h U) (s second : Bool) (j : ℕ) (hj : j < A.R) :
    tot (book L K true).flatten (indexPrefixGap s j second) = (if second then 2 else 1)*(d:ℤ) := by
  rw [book_tot,portion_indexPrefixGap L ht _ _ _ _ hj,portion_indexPrefixGap K hu _ _ _ _ hj]
  cases s <;> simp [indexPrefixGap]

def isBest : Item → ℤ
  | .boost .best => 1
  | _ => 0

private theorem portion_best (L : Plan A T q d e) (ht : Tree A.h T) (s own : Bool) :
    portion L s own isBest = if own then 0 else (d:ℤ) := by
  rw [portion_formula]
  rw [column_cost L ht _ (fun _ => 0) (by intro k y; cases own <;> simp [term,isBest,Slot.reduction])]
  cases own <;> simp [term,isBest,Slot.reduction,tot_const]

theorem book_best (L : Plan A T q d e) (K : Plan A U q d 0) (ht : Tree A.h T) (hu : Tree A.h U) :
    tot (book L K true).flatten isBest = d := by
  rw [book_tot,portion_best L ht,portion_best K hu]
  simp [isBest]

end
end MMS
