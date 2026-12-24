import MMS.Schedules
/-! # Supply of intermediate goods and the total price at each leaf -/
namespace MMS
open Trees List
open scoped Classical
noncomputable section
variable {d e : ℕ} {A : Frame} {T U : Forest} {q : Quota}

theorem range_delta (k h : ℕ) (hk : k < h) (q : Quota) :
    tot (range h) (fun j => (q j:ℤ) * if j=k then 1 else 0) = q k := by
  have he : tot (range h) (fun j => (q j:ℤ) * if j=k then 1 else 0) =
      tot (range h) (fun j => (q k:ℤ) * if j=k then 1 else 0) := by
    apply tcongr
    intro j _
    by_cases h : j = k <;> simp [h]
  have h1 := List.nodup_iff_count_le_one.mp (@List.nodup_range h) k
  have h2 := List.count_pos_iff.mpr (List.mem_range.mpr hk)
  rw [he,tmul,count_tot,show (range h).count k = 1 by omega]
  simp

theorem portion_coin (L : Plan A T q d e) (ht : Tree A.h T)
    (t own : Bool) (k : ℕ) (hk : k < A.h) :
    portion L t own (Item.coin k) = if own then (q k:ℤ) else 0 := by
  rw [portion_formula]
  let g := fun j : ℕ => if own then (if j=k then (1:ℤ) else 0) else 0
  rw [column_cost L ht _ g (by intro j y; cases own <;> simp [term,Slot.partner,Slot.reduction,Item.coin,g])]
  cases own <;> simp [term,Slot.partner,Slot.reduction,Item.coin,g]
  simpa using range_delta k A.h hk q

theorem book_coin (L : Plan A T q d e) (K : Plan A U q d 0)
    (ht : Tree A.h T) (hu : Tree A.h U) (k : ℕ) (hk : k < A.h) :
    tot (book L K true).flatten (Item.coin k) = q k := by
  rw [book_tot,portion_coin L ht _ _ k hk,portion_coin K hu _ _ k hk]
  simp [Item.coin]

def drift (A : Frame) (u : ℕ) (s t own : Bool) (z : Slot) :=
  zp A u (decide (t=s)) z + term t own (Item.price A s u) z - A.C

theorem drift_leaf (s t own : Bool) (u v : ℕ) :
    drift A u s t own (.leaf v) =
      (if t=s then -A.C else 0) * (if v=u then 1 else 0) := by
  by_cases h : t=s <;>
    simp [drift,zp,xp,term,Item.price,Slot.partner,Slot.reduction,X.low,Slot.bound,h]
  split_ifs <;> omega

theorem drift_mid (s t own : Bool) (u k y : ℕ) : drift A u s t own (.mid k y) = 0 := by
  by_cases h : t=s <;> cases own <;>
    simp [drift,zp,xp,term,Item.price,Slot.partner,Slot.reduction,X.low,Slot.bound,h] <;>
    (try split_ifs) <;> omega

theorem drift_top (s t own best : Bool) (u : ℕ) (hu : u < A.M) :
    drift A u s t own (.top best) = if !own && best then A.C else 0 := by
  have hf : ¬ A.F ≤ u := by have := A.cap_min; omega
  by_cases h : t=s <;> cases own <;> cases best <;>
    simp [drift,zp,xp,term,Item.price,Slot.partner,Slot.reduction,X.low,Slot.bound,h,hf]

theorem drift_index (s t own : Bool) (u j : ℕ) (hu : u < A.M) :
    drift A u s t own (.index j) = if t=s then A.C else A.C-2 := by
  have hf : ¬ A.F ≤ u := by have := A.cap_min; omega
  have hb : ¬ A.base j ≤ u := by have := A.base_min j; omega
  by_cases h : t=s <;> cases own <;>
    simp [drift,zp,xp,term,Item.price,Slot.partner,Slot.reduction,X.low,Slot.bound,h,hf,hb] <;> omega

theorem portion_price (L : Plan A T q d e) (ht : Tree A.h T)
    (s t own : Bool) (u : ℕ) (hu : u < A.M) (hp : t=s → u ∈ points A T) :
    portion L t own (Item.price A s u) =
      (L.rows.length:ℤ)*A.C + d * (if t=s then -A.C else 0) +
      d * (if own then 0 else A.C) + (d:ℤ)*A.R*(if t=s then A.C else A.C-2) := by
  let f := Item.price A s u
  have hrow : tot L.rows (fun r => f (.z t r)) =
      tot (columnOf L) (zp A u (decide (t=s))) := by
    have hh := tperm L.bounds (zp A u (decide (t=s)))
    rw [tot_map] at hh
    exact hh
  have hlen : (columnOf L).length = L.rows.length := by
    simpa only [columnOf, length_map] using L.bounds.length_eq.symm
  have hdr : portion L t own f - (L.rows.length:ℤ)*A.C =
      tot (columnOf L) (drift A u s t own) := by
    rw [portion_formula,hrow,← hlen]
    unfold drift
    rw [tsub,tadd,tot_const]
  rw [column_cost L ht _ (fun _ => 0) (fun k y => drift_mid s t own u k y)] at hdr
  have hleaf : tot (points A T).toList (fun v => drift A u s t own (.leaf v)) =
      if t=s then -A.C else 0 := by
    simp only [drift_leaf,tmul,count_tot]
    by_cases he : t=s
    · have h1 := List.nodup_iff_count_le_one.mp (points A T).nodup_toList u
      have h2 := List.count_pos_iff.mpr (Finset.mem_toList.mpr (hp he))
      rw [show (points A T).toList.count u = 1 by omega]
      simp [he]
    · simp [he]
  rw [hleaf,drift_top _ _ _ _ _ hu,drift_top _ _ _ _ _ hu] at hdr
  simp only [drift_index s t own u _ hu,tot_const,List.length_range,mul_zero,
    Bool.and_false,Bool.and_true,Bool.false_eq_true,↓reduceIte,add_zero] at hdr
  change portion L t own f = _
  cases own <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at hdr ⊢ <;>
    linarith

theorem book_mass (L : Plan A T q d e) (K : Plan A U q d 0)
    (ht : Tree A.h T) (hu : Tree A.h U) (s : Bool) (u : ℕ) (hl : u < A.M)
    (hp : u ∈ points A (if s then T else U)) :
    tot (book L K true).flatten (Item.price A s u) =
      3*(A.R:ℤ)*(book L K true).length - 3*(A.R:ℤ)*d := by
  rw [book_tot,portion_price L ht s true true u hl (by rintro rfl; exact hp),
      portion_price K hu s false (!true) u hl (by rintro rfl; exact hp)]
  simp only [book,side,List.length_append,length_map,length_replicate,copiesOf,
    repeated_size,length_range,Nat.cast_add,Nat.cast_mul,Item.price,Frame.C]
  cases s <;> simp <;> ring

end
end MMS
