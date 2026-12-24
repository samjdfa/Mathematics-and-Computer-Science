import MMS.Prices

namespace MMS

variable (A : Frame)

theorem nonbest_reduction_lt (g : D) (h : g ≠ .best) (hv : D.valid A g) :
    D.val A g < A.M := by
  cases g with
  | zero => exact A.mpos
  | mid k =>
    change k < A.h at hv
    exact Nat.pow_lt_pow_right A.bpos (by omega)
  | best => exact (h rfl).elim

theorem z_score_requirement (s i : Bool) (r : Row) (x : X) (g : D)
    (hr : (Item.z s r).valid A)
    (hs : 0 ≤ (Item.z s r).score A i + (Item.x s x).score A i + (Item.boost g).score A i) :
    X.r A (decide (s = i)) x ≤ Slot.bound A r.1 + D.val A g := by
  have hb := need_bound A s i r hr
  simp only [Item.score] at hs hb
  omega

/-- At a missed tree threshold, a non-best reduction cannot cause
a new requirement to enter the lower prefix. -/
theorem missed_threshold_nonbest (s i : Bool) (u : ℕ) (r : Row) (x : X) (g : D)
    (hu : u < A.M) (hr : (Item.z s r).valid A) (hg : D.valid A g)
    (hn : g ≠ .best) (hz : Slot.bound A r.1 ≤ u) (hnocross : ¬ Hit A u x g)
    (hs : 0 ≤ (Item.z s r).score A i + (Item.x s x).score A i + (Item.boost g).score A i) :
    X.low A x ≤ u := by
  have hd := nonbest_reduction_lt A g hn hg
  have hb := z_score_requirement A s i r x g hr hs
  cases x with
  | small v =>
    cases g with
    | zero => simp only [X.r,X.low,D.val] at hb ⊢; omega
    | mid k =>
      simp only [Hit,X.low,D.val,X.r] at hnocross hb ⊢
      omega
    | best => exact (hn rfl).elim
  | large =>
    have := A.cap_min
    simp only [X.r] at hb
    omega
  | ix j p =>
    have := A.base_min j
    simp only [X.r] at hb
    omega

/-- In a Z-prefix a current partner without a best reduction must
be a plus good and the recipient must be from the same group. -/
theorem z_current_plus (s i plus : Bool) (j : ℕ) (r : Row) (g : D)
    (hr : (Item.z s r).valid A) (hg : D.valid A g)
    (hn : g ≠ .best) (hz : Slot.bound A r.1 ≤ A.base j)
    (hs : 0 ≤ (Item.z s r).score A i + (Item.x s (.ix j plus)).score A i +
      (Item.boost g).score A i) : plus = true ∧ s = i := by
  have hb := z_score_requirement A s i r (.ix j plus) g hr hs
  have hd := nonbest_reduction_lt A g hn hg
  cases s <;> cases i <;> cases plus <;> simp [X.r] at hb ⊢ <;> omega

def Later (j : ℕ) : X → Prop
  | .small _ => False
  | .large => True
  | .ix k _ => j < k

theorem later_requirement (i : Bool) {j : ℕ} (hj : j < A.R) (x : X) (hx : Later j x) :
    A.base j + 7*A.M ≤ X.r A i x := by
  cases x with
  | small _ => exact hx.elim
  | large => have h := A.base_top hj; simp only [X.r]; omega
  | ix k _ => have h := A.base_gap hx; simp only [X.r]; omega

theorem z_prefix_excludes_later (s i : Bool) (j : ℕ) (r : Row) (x : X) (g : D)
    (hj : j < A.R) (hr : (Item.z s r).valid A)
    (hg : D.valid A g) (hn : g ≠ .best) (hz : Slot.bound A r.1 ≤ A.base j)
    (hs : 0 ≤ (Item.z s r).score A i + (Item.x s x).score A i + (Item.boost g).score A i) :
    ¬ Later j x := by
  intro hx
  have h := later_requirement A (decide (s=i)) hj x hx
  have h' := z_score_requirement A s i r x g hr hs
  have hd := nonbest_reduction_lt A g hn hg
  have hm := A.mpos
  omega

theorem y_score_requirement (s i p : Bool) (j : ℕ) (x : X)
    (hs : 0 ≤ (Item.y s j).score A i + (Item.x s x).score A i + (Item.p s p).score A i) :
    X.r A (decide (s=i)) x ≤ A.base j + 4*A.M := by
  cases s <;> cases i <;> cases p <;>
    simp [Item.score, pval] at hs ⊢ <;> omega

theorem y_prefix_excludes_later (s i p : Bool) (j k : ℕ) (x : X)
    (hj : j < A.R) (hk : k ≤ j)
    (hs : 0 ≤ (Item.y s k).score A i + (Item.x s x).score A i + (Item.p s p).score A i) :
    ¬ Later j x := by
  intro hx
  have h := later_requirement A (decide (s=i)) hj x hx
  have h' := y_score_requirement A s i p k x hs
  have hbase : A.base k ≤ A.base j := by
    rcases eq_or_lt_of_le hk with rfl | h
    · exact le_rfl
    · have := A.base_gap h; omega
  have := A.mpos
  omega

theorem y_earlier_excludes_current (s i p plus : Bool) (j k : ℕ) (hk : k < j)
    (hs : 0 ≤ (Item.y s k).score A i + (Item.x s (.ix j plus)).score A i +
      (Item.p s p).score A i) : False := by
  have h := y_score_requirement A s i p k (.ix j plus) hs
  have hb := A.base_gap hk
  have := A.mpos
  simp only [X.r] at h
  omega

theorem y_current_minus (s i pref : Bool) (j : ℕ)
    (hs : 0 ≤ (Item.y s j).score A i + (Item.x s (.ix j false)).score A i +
      (Item.p s pref).score A i) : s = i ∧ pref = true := by
  have := A.mpos
  cases s <;> cases i <;> cases pref <;> simp [Item.score,X.r,pval] at hs ⊢ <;> omega

theorem w_other_requires_preferred (s i p q : Bool) (hne : s ≠ i)
    (hs : 0 ≤ Item.w.score A i + (Item.p true p).score A i + (Item.p false q).score A i) :
    (if s then p else q) = true := by
  have := A.mpos
  cases s <;> cases i <;> cases p <;> cases q <;>
    simp [Item.score,pval] at hne hs ⊢ <;> omega

end MMS
