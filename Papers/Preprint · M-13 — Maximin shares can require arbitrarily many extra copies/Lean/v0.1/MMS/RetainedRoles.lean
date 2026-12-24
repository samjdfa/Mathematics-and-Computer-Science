import MMS.PrefixCounts
import MMS.Prices

namespace MMS

open List

variable (I : Good → Item)

/-- Retain the original good labels while reading the role of each
good from the exact label-19 test. Equal item types do not identify
two different original goods. -/
inductive Roles (I : Good → Item) : Bundle → Type
  | z {b} (high partner boost : Good) (s : Bool) (row : Row) (x : X) (g : D) :
      b.Perm [high,partner,boost] → I high = .z s row → I partner = .x s x →
      I boost = .boost g → Roles I b
  | y {b} (high partner premium : Good) (s : Bool) (index : ℕ) (x : X) (pref : Bool) :
      b.Perm [high,partner,premium] → I high = .y s index → I partner = .x s x →
      I premium = .p s pref → Roles I b
  | w {b} (high first second : Good) (p q : Bool) :
      b.Perm [high,first,second] → I high = .w → I first = .p true p →
      I second = .p false q → Roles I b

theorem roles_of_label19 (b : Bundle) (hlen : b.length = 3)
    (hlab : tot (b.map I) Item.lab = 19) : Nonempty (Roles I b) := by
  have hf := lab_form (b.map I) (by simpa using hlen) hlab
  rcases hf with ⟨s,r,x,g,hh⟩ | ⟨s,j,x,p,hh⟩ | ⟨p,q,hh⟩
  · obtain ⟨t,ht,hmap⟩ := map_lift I b _ hh
    obtain ⟨a,c,d,rfl⟩ := List.length_eq_three.mp (ht.length_eq.trans hlen)
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hmap
    exact ⟨.z a c d s r x g ht.symm hmap.1 hmap.2.1 hmap.2.2⟩
  · obtain ⟨t,ht,hmap⟩ := map_lift I b _ hh
    obtain ⟨a,c,d,rfl⟩ := List.length_eq_three.mp (ht.length_eq.trans hlen)
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hmap
    exact ⟨.y a c d s j x p ht.symm hmap.1 hmap.2.1 hmap.2.2⟩
  · obtain ⟨t,ht,hmap⟩ := map_lift I b _ hh
    obtain ⟨a,c,d,rfl⟩ := List.length_eq_three.mp (ht.length_eq.trans hlen)
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hmap
    exact ⟨.w a c d p q ht.symm hmap.1 hmap.2.1 hmap.2.2⟩

def Roles.high {I : Good → Item} {b : Bundle} : Roles I b → Good
  | .z h .. | .y h .. | .w h .. => h

def Roles.xPartner {I : Good → Item} {b : Bundle} : Roles I b → Option Good
  | .z _ x .. | .y _ x .. => some x
  | .w .. => none

def Roles.dPartner {I : Good → Item} {b : Bundle} : Roles I b → Option Good
  | .z _ _ g .. => some g
  | .y .. | .w .. => none

def Roles.pPartner {I : Good → Item} {b : Bundle} (side : Bool) : Roles I b → Option Good
  | .z .. => none
  | .y _ _ p s .. => if side = s then some p else none
  | .w _ p q .. => if side then some p else some q

theorem Roles.high_mem {I : Good → Item} {b : Bundle} (r : Roles I b) : r.high ∈ b := by
  cases r with
  | z _ _ _ _ _ _ _ hp _ _ _ => exact hp.mem_iff.mpr (by simp [Roles.high])
  | y _ _ _ _ _ _ _ hp _ _ _ => exact hp.mem_iff.mpr (by simp [Roles.high])
  | w _ _ _ _ _ hp _ _ _ => exact hp.mem_iff.mpr (by simp [Roles.high])

theorem Roles.x_mem {I : Good → Item} {b : Bundle} (r : Roles I b) {g : Good}
    (h : r.xPartner = some g) : g ∈ b := by
  cases r with
  | z _ _ _ _ _ _ _ hp _ _ _ =>
    obtain rfl := Option.some.inj h
    exact hp.mem_iff.mpr (by simp)
  | y _ _ _ _ _ _ _ hp _ _ _ =>
    obtain rfl := Option.some.inj h
    exact hp.mem_iff.mpr (by simp)
  | w => contradiction

theorem Roles.d_mem {I : Good → Item} {b : Bundle} (r : Roles I b) {g : Good}
    (h : r.dPartner = some g) : g ∈ b := by
  cases r with
  | z _ _ _ _ _ _ _ hp _ _ _ =>
    obtain rfl := Option.some.inj h
    exact hp.mem_iff.mpr (by simp)
  | y => contradiction
  | w => contradiction

theorem Roles.p_mem {I : Good → Item} {b : Bundle} (r : Roles I b) {g : Good} (side : Bool)
    (h : r.pPartner side = some g) : g ∈ b := by
  cases r with
  | z => contradiction
  | y _ _ _ s _ _ _ hp _ _ _ =>
    by_cases he : side = s
    · simp only [Roles.pPartner,if_pos he,Option.some.injEq] at h
      exact hp.mem_iff.mpr (by simp [← h])
    · simp [Roles.pPartner,he] at h
  | w _ _ _ _ _ hp _ _ _ =>
    cases side <;> simp only [Roles.pPartner,Bool.false_eq_true, ↓reduceIte,Option.some.injEq] at h <;>
      exact hp.mem_iff.mpr (by simp [← h])

/-- Distinct positions in a retained disjoint allocation cannot
carry the same original good. This is the capacity premise for
every charged partner in the three counts. -/
theorem retained_position_unique (p : Allocation) (hn : (flatten p).Nodup)
    {i j : Fin p.length} {g : Good} (hi : g ∈ p.get i) (hj : g ∈ p.get j) : i = j := by
  induction p with
  | nil => exact Fin.elim0 i
  | cons b p ih =>
    obtain ⟨_,hrest,hdis⟩ := List.nodup_append.mp hn
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        have htail : g ∈ flatten p := by
          rw [flat_std]
          exact List.mem_flatten.mpr ⟨p.get j,List.get_mem _ _,hj⟩
        exact (hdis hi htail).elim
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        have htail : g ∈ flatten p := by
          rw [flat_std]
          exact List.mem_flatten.mpr ⟨p.get i,List.get_mem _ _,hi⟩
        exact (hdis hj htail).elim
      | succ j => exact congrArg Fin.succ (ih hrest hi hj)

theorem retained_role_injections (p : Allocation) (hn : (flatten p).Nodup)
    (r : ∀ j : Fin p.length, Roles I (p.get j)) :
    (∀ i j g, (r i).xPartner = some g → (r j).xPartner = some g → i = j) ∧
      (∀ i j g, (r i).dPartner = some g → (r j).dPartner = some g → i = j) ∧
      (∀ s i j g, (r i).pPartner s = some g → (r j).pPartner s = some g → i = j) := by
  exact ⟨fun i j g hi hj => retained_position_unique p hn ((r i).x_mem hi) ((r j).x_mem hj),
    fun i j g hi hj => retained_position_unique p hn ((r i).d_mem hi) ((r j).d_mem hj),
    fun s i j g hi hj => retained_position_unique p hn ((r i).p_mem s hi) ((r j).p_mem s hj)⟩

end MMS
