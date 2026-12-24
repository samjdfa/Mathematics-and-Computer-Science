import MMS.Slots

namespace MMS
open Trees List
open scoped Classical
noncomputable section
variable {d : ℕ} (A : Frame) {T : Forest} {M : Marks} {q : Quota}

theorem sum_unique (l : List ℕ) (p : ℕ → Prop) [DecidablePred p]
    (hn : l.Nodup) (hu : ∀ i j, p i → p j → i = j) :
    tot l (fun i => if p i then 1 else 0) ≤ 1 := by
  by_cases he : ∃ i ∈ l, p i
  · obtain ⟨i,hi,hpi⟩ := he
    have hh : tot l (fun j => if p j then 1 else 0) = tot l (fun j => if j = i then 1 else 0) := by
      apply tcongr
      intro j _
      by_cases hj : p j
      · simp [hj,hu j i hj hpi,hpi]
      · have hne : j ≠ i := by rintro rfl; contradiction
        simp [hj,hne]
    rw [hh,count_tot]
    exact_mod_cast List.nodup_iff_count_le_one.mp hn i
  · have hh : tot l (fun j => if p j then 1 else 0) = tot l (fun _ => 0) :=
      tcongr fun j hj => if_neg (fun hp => he ⟨j,hj,hp⟩)
    simp [hh]

theorem leaf_total (i : Bool) (u : ℕ) :
    tot (repeatEach (points A T).toList d Slot.leaf) (Slot.diff A i u) =
      if u ∈ points A T then (d:ℤ) else 0 := by
  rw [repeated_total]
  simp only [Slot.diff_leaf,count_tot]
  have hn := List.nodup_iff_count_le_one.mp (points A T).nodup_toList u
  by_cases hu : u ∈ points A T
  · have hp := count_pos_iff.mpr (Finset.mem_toList.mpr hu)
    rw [show (points A T).toList.count u = 1 by omega]
    simp [hu]
  · have h0 := List.count_eq_zero.mpr (show u ∉ (points A T).toList by simpa using hu)
    simp [hu,h0]

theorem index_total (u : ℕ) :
    tot (indexes A d) (Slot.diff A false u) ≤ d := by
  rw [indexes,repeated_total]
  simp only [Slot.diff_index]
  have hu : ∀ i j, A.base i ≤ u ∧ u < A.base i + 5*A.M →
      A.base j ≤ u ∧ u < A.base j + 5*A.M → i = j := by
    intro i j hi hj
    rcases lt_trichotomy i j with h|h|h
    · have := A.base_gap h; omega
    · exact h
    · have := A.base_gap h; omega
  have hh := sum_unique (range A.R) _ List.nodup_range hu
  simpa using Int.mul_le_mul_of_nonneg_left hh (Int.ofNat_nonneg d)

theorem index_zero (u : ℕ) (hu : u < A.M ∨ A.F ≤ u) :
    tot (indexes A d) (Slot.diff A false u) = 0 := by
  have he : tot (indexes A d) (Slot.diff A false u) = tot (indexes A d) (fun _ => 0) := by
    apply tcongr
    intro z hz
    obtain ⟨j,hj,rfl⟩ := repeated_mem hz
    have := A.base_top (mem_range.mp hj)
    have := A.base_min j
    rw [Slot.diff_index,if_neg (by omega)]
  simp [he]

theorem col_diff (e u : ℕ) (i : Bool) :
    tot (column A T M q d e) (Slot.diff A i u) =
      (if u ∈ points A T then (d:ℤ) else 0) + tot (mids A T M q) (Slot.diff A i u) +
      (d:ℤ)*Slot.diff A i u (.top true) + tot (indexes A d) (Slot.diff A i u) := by
  simp only [column,tot_append,leaf_total,tot_repeat]
  have he : Slot.diff A i u (.top false) = 0 := by simp [Slot.diff,Slot.need,Slot.bound]
  rw [he,mul_zero,add_zero]

theorem comparison (hb : Bounded A.h A.B T) (hh : ∀ x ∈ T, d ≤ hits A.h M x)
    (e : ℕ) (i : Bool) (u : ℕ) :
    tot (column A T M q d e) (fun z => below u (Slot.bound A z)) ≤
    tot (column A T M q d e) (fun z => below u (Slot.need A i z)) := by
  rw [← sub_nonpos,← tsub]
  change tot _ (Slot.diff A i u) ≤ 0
  rw [col_diff]
  cases i with
  | true =>
    have hidx : tot (indexes A d) (Slot.diff A true u) = 0 := by
      simp [indexes,repeated_total,Slot.diff,Slot.need,Slot.bound]
    have htop : Slot.diff A true u (.top true) = 0 := by simp [Slot.diff,Slot.need,Slot.bound]
    rw [hidx,htop, mul_zero,add_zero,add_zero]
    split
    next he =>
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
      have h1 := cover_mids A M q hb hx
      have h2 := hh x hx
      omega
    next he =>
      have h1 : tot (mids A T M q) (Slot.diff A true u) ≤ tot (mids A T M q) (fun _ => 0) := by
        apply tle
        intro z hz
        obtain ⟨k,_,hy⟩ := mem_flatMap.mp hz
        obtain ⟨y,_,rfl⟩ := mem_map.mp hy
        exact Slot.diff_mid _ _ _ _
      simpa using h1
  | false =>
    have hmid : tot (mids A T M q) (Slot.diff A false u) = 0 := by
      simp [mids, Slot.diff,Slot.need,Slot.bound]
    have hs : u ∈ points A T → u < A.M := by
      intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      simpa [addr,width,Frame.M] using (point_in hb hx (Nat.zero_le A.h)).2
    have hcap := A.cap_min
    have hpos := A.mpos
    rw [hmid, add_zero]
    by_cases hf : A.F ≤ u
    · have hno : u ∉ points A T := fun h => by have := hs h; omega
      rw [index_zero A u (Or.inr hf)]
      simp [hno,Slot.diff,Slot.bound,Slot.need,below,hf]
    have ht : Slot.diff A false u (.top true) = -1 := by
      simp [Slot.diff,Slot.bound,Slot.need,below,hf]
    rw [ht]
    split
    next he => rw [index_zero A u (Or.inl (hs he))]; omega
    next he => have := index_total (d := d) A u; omega

/-- A row of the sorted assignment stores the slot giving the upper
bound, its partner for the divider on that side, and its partner for
the opposite divider. -/
abbrev Row := Slot × Slot × Slot
def Row.src (r : Row) (i : Bool) := if i then r.2.1 else r.2.2

structure Plan (A : Frame) (T : Forest) (q : Quota) (d e : ℕ) where
  marks : Marks
  legal : Legal A.h q marks
  rows : List Row
  bounds : (rows.map Prod.fst).Perm (column A T marks q d e)
  parts : ∀ i, (rows.map (fun r => Row.src r i)).Perm (column A T marks q d e)
  le : ∀ r ∈ rows, ∀ i, Slot.need A i (Row.src r i) ≤ Slot.bound A r.1

theorem make_plan (hb : Bounded A.h A.B T) (h : Solo d A.h q T) (e : ℕ) :
    Nonempty (Plan A T q d e) := by
  obtain ⟨M,hm,hh⟩ := h
  obtain ⟨l,hl,h1,h2,h3⟩ := match_two _ (Slot.bound A) (Slot.need A true) (Slot.need A false)
    (comparison (q := q) A hb hh e true) (comparison A hb hh e false)
  exact ⟨⟨M,hm,l,hl, by intro i; cases i; exact h2; exact h1,
    by intro r hr i; cases i; exact (h3 r hr).2; exact (h3 r hr).1⟩⟩

end
end MMS
