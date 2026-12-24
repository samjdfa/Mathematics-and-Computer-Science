import MMS.Matching
/-!
Each side has one slot per reduction token, d slots for each distinct
leaf point and d root slots. Redundant traces and remainders are padded
with root entries. The two sort orders determine the two scores on Z.
-/
namespace MMS
open Trees List
open scoped Classical
noncomputable section

structure Frame where
  h : ℕ
  B : ℕ
  R : ℕ
  bpos : 2 ≤ B
  rpos : 0 < R

def Frame.M (A : Frame) := A.B^A.h
def Frame.w (A : Frame) (k : ℕ) := width A.h A.B (k+1)
def Frame.base (A : Frame) (j : ℕ) := (20+7*j)*A.M
def Frame.F (A : Frame) := A.base A.R+10*A.M

namespace Frame
variable (A : Frame)
theorem mpos : 0 < A.M := Nat.pow_pos (by have := A.bpos; omega)
theorem wpos (k : ℕ) : 0 < A.w k := Nat.pow_pos (by have := A.bpos; omega)
theorem wle (k : ℕ) : A.w k ≤ A.M :=
  Nat.pow_le_pow_right (by have := A.bpos; omega) (Nat.sub_le _ _)
theorem base_min (j : ℕ) : 20*A.M ≤ A.base j := Nat.mul_le_mul_right _ (by omega)
theorem base_gap {i j : ℕ} (h : i < j) : A.base i + 7*A.M ≤ A.base j := by
  unfold base
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)
theorem cap_min : 30*A.M ≤ A.F := by unfold F; have := A.base_min A.R; omega
theorem base_top {j : ℕ} (h : j < A.R) : A.base j + 17*A.M ≤ A.F := by
  have hh := A.base_gap h
  unfold F
  omega
end Frame

inductive Slot where
  | leaf (u : ℕ)
  | mid (k y : ℕ)
  | top (best : Bool)
  | index (j : ℕ)
  deriving DecidableEq

namespace Slot
def Valid (A : Frame) : Slot → Prop
  | leaf u => u < A.M
  | mid k y => k < A.h ∧ A.w k ≤ y ∧ y ≤ A.M
  | top _ => True
  | index j => j < A.R

def bound (A : Frame) : Slot → ℕ
  | leaf u => u
  | mid _ y => y
  | top _ => A.F
  | index j => A.base j

def need (A : Frame) (own : Bool) : Slot → ℕ
  | leaf u => u+1
  | mid k y => if own then y-A.w k else y
  | top b => if !own && b then 0 else A.F
  | index j => if own then A.base j else A.base j+5*A.M

def diff (A : Frame) (i : Bool) (u : ℕ) (x : Slot) :=
  below u (bound A x) - below u (need A i x)

theorem diff_leaf (A : Frame) (i : Bool) (u v : ℕ) :
    diff A i u (leaf v) = if v = u then 1 else 0 := by
  simp only [diff, bound,need,below]
  split_ifs <;> omega

theorem diff_mid (A : Frame) (u k y : ℕ) :
    diff A true u (mid k y) ≤ 0 := by
  simp only [diff,bound,need,↓reduceIte,below]
  split_ifs <;> omega

theorem diff_index (A : Frame) (u j : ℕ) :
    diff A false u (index j) =
    if A.base j ≤ u ∧ u < A.base j + 5*A.M then 1 else 0 := by
  simp [diff,bound,need,below]
  split_ifs <;> omega

end Slot

variable {d : ℕ} (P : Trees.Pair d) (A : Frame)
def points (A : Frame) (T : Forest) := T.image (point A.h A.B)
def tip (A : Frame) (x : Trace) (k : ℕ) := addr A.h A.B x (k+1) + A.w k

def arms (A : Frame) (T : Forest) (M : Marks) (k : ℕ) :=
  (T.filter fun x => x k ∈ M k).image (fun x => tip A x k)

theorem arms_le {T : Forest} (ht : Tree A.h T) (M : Marks) (k : ℕ) (hk : k < A.h) :
    (arms A T M k).card ≤ (M k).card := by
  let S := arms A T M k
  have hw : ∀ u, u ∈ S → ∃ x ∈ T, x k ∈ M k ∧ tip A x k = u := by
    intro u hu
    obtain ⟨x,hx,h⟩ := Finset.mem_image.mp hu
    exact ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2,h⟩
  let f := fun u => if hu : u ∈ S then Classical.choose (hw u hu) else (fun _ => 0)
  have hf : ∀ u ∈ S, f u ∈ T ∧ f u k ∈ M k ∧ tip A (f u) k = u := by
    intro u hu
    simp only [f, dif_pos hu]
    exact Classical.choose_spec (hw u hu)
  apply Finset.card_le_card_of_injOn (fun u => f u k) (fun u hu => (hf u hu).2.1)
  intro u hu v hv he
  have eq : tip A (f u) k = tip A (f v) k := by
    unfold tip
    rw [addr_eq ht (hf u hu).1 (hf v hv).1 hk he]
  exact (hf u hu).2.2.symm.trans (eq.trans (hf v hv).2.2)

def targets (T : Forest) (M : Marks) (q : Quota) (k : ℕ) :=
  (arms A T M k).toList ++ replicate (q k - (arms A T M k).card) A.M

def mids (T : Forest) (M : Marks) (q : Quota) :=
  (range A.h).flatMap fun k => (targets A T M q k).map (Slot.mid k)

theorem targets_length {T : Forest} {M : Marks} {q : Quota} (ht : Tree A.h T)
    (hm : Legal A.h q M) {k : ℕ} (hk : k < A.h) :
    (targets A T M q k).length = q k := by
  have := (arms_le A ht M k hk).trans (hm k hk)
  simp [targets]
  omega

theorem targets_bounds {T : Forest} {M : Marks} {q : Quota} (hb : Bounded A.h A.B T)
    {k y : ℕ} (hk : k < A.h) (hy : y ∈ targets A T M q k) :
    A.w k ≤ y ∧ y ≤ A.M := by
  rcases mem_append.mp hy with hy | hy
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hy)
    have hh := endpoints hb (Finset.mem_filter.mp hx).1 hk
    exact ⟨Nat.le_add_left _ _,hh.2.le⟩
  · have he := (mem_replicate.mp hy).2
    subst y
    exact ⟨A.wle k,le_rfl⟩

theorem sum_range_tot (n : ℕ) (f : ℕ → ℕ) :
    tot (range n) (fun k => (f k : ℤ)) = ((∑ k ∈ Finset.range n, f k : ℕ) : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,tot_append,ih,Finset.sum_range_succ]; simp

theorem mid_cost {T : Forest} {M : Marks} {q : Quota} (ht : Tree A.h T)
    (hm : Legal A.h q M) (f : ℕ → ℤ) :
    tot (mids A T M q) (fun z => match z with | .mid k _ => f k | _ => 0) =
      tot (range A.h) (fun k => (q k:ℤ)*f k) := by
  rw [mids,tot_flat]
  apply tcongr
  intro k hk
  rw [tot_map]
  change tot _ (fun _ => f k) = _
  rw [tot_const,targets_length A ht hm (mem_range.mp hk)]

theorem mid_total {T : Forest} {M : Marks} {q : Quota} (ht : Tree A.h T)
    (hm : Legal A.h q M) (f : Slot → ℤ) (g : ℕ → ℤ)
    (hf : ∀ k y, f (.mid k y) = g k) :
    tot (mids A T M q) f = tot (range A.h) (fun k => (q k:ℤ)*g k) := by
  rw [mids,tot_flat]
  apply tcongr
  intro k hk
  rw [tot_map]
  simp only [hf, tot_const, targets_length A ht hm (mem_range.mp hk)]

theorem mid_length {T : Forest} {M : Marks} {q : Quota} (ht : Tree A.h T)
    (hm : Legal A.h q M) : (mids A T M q).length = slots A.h q := by
  have h := mid_total A ht hm (fun _ => 1) (fun _ => 1) (fun _ _ => rfl)
  simp only [tot_const,mul_one,sum_range_tot] at h
  exact_mod_cast h

theorem mid_valid {T : Forest} {M : Marks} {q : Quota} (hb : Bounded A.h A.B T) :
    ∀ z ∈ mids A T M q, Slot.Valid A z := by
  intro z hz
  obtain ⟨k,hk,hh⟩ := mem_flatMap.mp hz
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hh
  exact ⟨mem_range.mp hk,targets_bounds A hb (mem_range.mp hk) hy⟩

theorem cover_mids {T : Forest} (M : Marks) (q : Quota) (hb : Bounded A.h A.B T)
    {x : Trace} (hx : x ∈ T) :
    tot (mids A T M q) (Slot.diff A true (point A.h A.B x)) ≤ -(hits A.h M x : ℤ) := by
  let u := point A.h A.B x
  let f := Slot.diff A true u
  have goal : ∀ k ∈ range A.h, tot (targets A T M q k) (fun y => f (.mid k y))
        ≤ -((if x k ∈ M k then 1 else 0 : ℕ) : ℤ) := by
    intro k hk
    have nonpos : ∀ l : List ℕ, tot l (fun y => f (.mid k y)) ≤ 0 := by
      intro l
      have h : tot l (fun y => f (.mid k y)) ≤ tot l (fun _ => 0) :=
        tle fun y _ => Slot.diff_mid A _ _ _
      simpa using h
    by_cases he : x k ∈ M k
    · have hmem : tip A x k ∈ targets A T M q k :=
        mem_append_left _ (Finset.mem_toList.mpr
          (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,he⟩,rfl⟩))
      obtain ⟨p,r,hpr⟩ := mem_iff_append.mp hmem
      have hpt := point_in hb hx (mem_range.mp hk : k+1 ≤ A.h)
      have hv : f (.mid k (tip A x k)) = -1 := by
        have h1 : ¬ tip A x k ≤ u := not_le.mpr hpt.2
        have h2 : tip A x k - A.w k ≤ u := by
          unfold tip
          rw [Nat.add_sub_cancel]
          exact hpt.1
        simp [f,Slot.diff,Slot.need,Slot.bound,below,h1,h2]
      rw [hpr,tot_append,tot_cons,hv,if_pos he]
      have := nonpos p
      have := nonpos r
      omega
    · rw [if_neg he]
      simpa using nonpos (targets A T M q k)
  let g := fun k => if x k ∈ M k then (1:ℕ) else 0
  have h1 : tot (range A.h) (fun k => tot (targets A T M q k) (fun y => f (.mid k y)))
       ≤ tot (range A.h) (fun k => (-1:ℤ)*(g k:ℤ)) := by
    apply tle
    intro k hk
    by_cases h : x k ∈ M k <;> simpa [g,h] using goal k hk
  rw [tmul, sum_range_tot] at h1
  simp only [mids,tot_flat,tot_map]
  simpa only [neg_one_mul,hits,f,u,g] using h1

variable {α β : Type}
def repeatEach (l : List α) (d : ℕ) (f : α → β) :=
  l.flatMap fun x => replicate d (f x)

theorem repeated_total (l : List α) (d : ℕ) (f : α → β) (g : β → ℤ) :
    tot (repeatEach l d f) g = (d:ℤ)*tot l (fun x => g (f x)) := by
  simp only [repeatEach,tot_flat,tot_repeat,tmul]

theorem repeated_mem {l : List α} {f : α → β} {z : β} (hz : z ∈ repeatEach l d f) :
    ∃ x ∈ l, f x = z := by
  obtain ⟨x,hx,h⟩ := mem_flatMap.mp hz
  exact ⟨x,hx,(mem_replicate.mp h).2.symm⟩

theorem repeated_size (l : List α) (d : ℕ) (f : α → β) :
    (repeatEach l d f).length = d*l.length := by
  have hh := repeated_total l d f (fun _ => 1)
  simp only [tot_const,mul_one] at hh
  exact_mod_cast hh

def indexes (A : Frame) (d : ℕ) := repeatEach (range A.R) d Slot.index

def column (T : Forest) (M : Marks) (q : Quota) (d e : ℕ) :=
  repeatEach (points A T).toList d Slot.leaf ++
  mids A T M q ++ replicate d (Slot.top true) ++
  replicate (e + d*(T.card - (points A T).card)) (Slot.top false) ++ indexes A d

theorem column_size {T : Forest} {M : Marks} {q : Quota} (ht : Tree A.h T)
    (hm : Legal A.h q M) (e : ℕ) :
    (column A T M q d e).length = A.R*d + d*(1+T.card) + slots A.h q + e := by
  have hl : (points A T).card ≤ T.card := Finset.card_image_le
  simp only [column,indexes,length_append,repeated_size,length_replicate,length_range,
    Finset.length_toList,mid_length A ht hm]
  have he := congrArg (d*·) (Nat.sub_add_cancel hl)
  dsimp only at he
  rw [Nat.mul_add] at he
  rw [Nat.mul_add d 1,mul_one,Nat.mul_comm A.R d]
  omega

theorem column_valid {T : Forest} {M : Marks} {q : Quota} (hb : Bounded A.h A.B T)
    {e : ℕ} : ∀ z ∈ column A T M q d e, Slot.Valid A z := by
  intro z hz
  simp only [column,mem_append] at hz
  rcases hz with (((hl|hm)|hr)|he)|hi
  · obtain ⟨v,hv,rfl⟩ := repeated_mem hl
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hv)
    have h := (point_in hb hx (Nat.zero_le A.h)).2
    simpa [Slot.Valid,addr,width,Frame.M] using h
  · exact mid_valid A hb _ hm
  · rw [(mem_replicate.mp hr).2]; trivial
  · rw [(mem_replicate.mp he).2]; trivial
  · obtain ⟨j,hj,rfl⟩ := repeated_mem hi
    exact mem_range.mp hj

end
end MMS
