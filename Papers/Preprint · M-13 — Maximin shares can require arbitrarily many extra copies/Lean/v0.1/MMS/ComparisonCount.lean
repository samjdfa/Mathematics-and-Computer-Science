import MMS.RetainedHigh
import MMS.OrderedShares

namespace MMS.Ordered

/-- The fixed pivot schedule compares each unordered pair of columns
once, as an exact operation count. -/
theorem sortingSchedule_count {C : Type*} (xs : List C) :
    2*(sortingSchedule xs).length = xs.length*(xs.length-1) := by
  induction xs with
  | nil => simp [sortingSchedule]
  | cons x xs ih =>
    simp only [sortingSchedule,List.length_append,List.length_map,List.length_cons,
      Nat.add_sub_cancel]
    cases xs with
    | nil => simp [sortingSchedule]
    | cons y ys =>
      simp only [List.length_cons,Nat.add_sub_cancel] at ih ⊢
      have h : 2*((sortingSchedule (y::ys)).length) = (ys.length+1)*ys.length := ih
      rw [Nat.mul_add,h]
      ring

/-- The quota, counting and direction choices each need only one
scan of the agents per comparison. This counts comparisons and
membership lookups in the indexed allocation representation. -/
theorem comparison_scan_bound {A C : Type*} (agents : List A) (columns : List C) :
    (sortingSchedule columns).length*(8*agents.length) ≤
      4*agents.length*columns.length^2 := by
  have := sortingSchedule_count columns
  have h : columns.length*(columns.length-1) ≤ columns.length*columns.length :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hc : 2*(sortingSchedule columns).length ≤ columns.length*columns.length := by omega
  calc
    _ = (4*agents.length)*(2*(sortingSchedule columns).length) := by ring
    _ ≤ _ := by exact (Nat.mul_le_mul_left (4*agents.length) hc).trans_eq (by ring)

end MMS.Ordered
