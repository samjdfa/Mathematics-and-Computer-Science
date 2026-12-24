import MMS.Finite
/-! # The exact minimum for the 58-agent example -/
namespace MMS.Finite
open FiftyEightDual List
set_option maxHeartbeats 500000

def Safe (s : Bool) (l : Bundle) := 146 ∈ l → ∀ g ∈ l, lab g ≠ zlab s

theorem one_safe (l : Bundle) (hv : validBundle 174 l = true) (hp : Proper lab l) :
    ∃ s, Safe s l := by
  obtain ⟨x,y,z,hp',ht⟩ := view l hv hp
  have h : ∃ s, lab x ≠ zlab s ∧ lab y ≠ zlab s ∧ lab z ≠ zlab s := by
    suffices ∀ t ∈ triples, ∃ s, t.1 ≠ zlab s ∧ t.2.1 ≠ zlab s ∧ t.2.2 ≠ zlab s from
      this _ ht
    simp only [triples,forall_mem_cons,not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    decide
  obtain ⟨s,hx,hy,hz⟩ := h
  refine ⟨s,?_⟩
  intro _ g hg
  have hh := hp'.mem_iff.mp hg
  simp only [mem_cons,not_mem_nil,or_false] at hh
  rcases hh with rfl|rfl|rfl <;> assumption

theorem safe_side (p : Allocation) (hd : (flatten p).Nodup)
    (hv : ∀ l ∈ p, validBundle 174 l = true) (hp : ∀ l ∈ p, Proper lab l) :
    ∃ s, ∀ l ∈ p, Safe s l := by
  induction p with
  | nil => exact ⟨true,by simp⟩
  | cons l p ih =>
    obtain ⟨_,hn,hdis⟩ := List.nodup_append.mp hd
    obtain ⟨vl,vp⟩ := forall_mem_cons.mp hv
    obtain ⟨pl,pp⟩ := forall_mem_cons.mp hp
    by_cases h : 146 ∈ l
    · obtain ⟨s,hs⟩ := one_safe l vl pl
      refine ⟨s,forall_mem_cons.mpr ⟨hs,?_⟩⟩
      intro t ht ht'
      exact False.elim (hdis h (by rw [flat_std]; exact mem_flatten.mpr ⟨t,ht,ht'⟩))
    · obtain ⟨s,hs⟩ := ih hn vp pp
      exact ⟨s,forall_mem_cons.mpr ⟨fun he => False.elim (h he),hs⟩⟩

theorem exactly (s : Bool) (g : Good) : (row g).weight s = dual s g := by
  cases s <;> rfl

theorem single (s i : Bool) (l : Bundle) (hv : validBundle 174 l = true)
    (hp : Proper lab l) (hs : Safe s l) (ha : FiftyEight.unit ≤ worth (group i) l) :
    worth (dual s) l ≤ (if s = i then 1 else 0) := by
  have nonneg : 0 ≤ worth (score i) l := by
    have he := (facts_bundle l i (valid_mem hv).2).2.2.2
    rw [hp.1,hp.2] at he
    unfold FiftyEight.unit at ha
    omega
  obtain ⟨x,y,z,he,ht⟩ := view l hv hp
  have member : ∀ g ∈ [x,y,z], row g ∈ bucket (lab g) := fun g hg =>
    (info ((valid_mem hv).2 g (he.mem_iff.mpr hg))).2.2.2.1
  have hz : row z ∈ allowed s (lab x) (lab z) := by
    unfold allowed
    split
    · rename_i h
      have hn : z ≠ 146 := by
        intro heq
        subst z
        exact hs (he.mem_iff.mpr (by simp)) x (he.mem_iff.mpr (by simp)) h
      exact List.mem_filter.mpr ⟨member _ (by simp),by simp [row,hn]⟩
    · exact member _ (by simp)
  have hh := checkForm_sound s i _ _ _ (List.all_eq_true.mp (table s i) _ ht)
    (row x) (row y) (row z) (member _ (by simp)) (member _ (by simp)) hz
  rw [worth_perm _ he] at nonneg ⊢
  simp only [worth,Int.add_zero,← Int.add_assoc,score] at nonneg ⊢
  have hb := hh nonneg
  simp only [exactly] at hb
  exact hb

theorem total_cap (s i : Bool) (p : Allocation) (hv : ∀ l ∈ p, validBundle 174 l = true)
    (hp : ∀ l ∈ p, Proper lab l) (hs : ∀ l ∈ p, Safe s l)
    (ha : allAtLeast (group i) FiftyEight.unit p = true) :
    allAtMost (dual s) (if s = i then 1 else 0) p = true := by
  induction p with
  | nil => rfl
  | cons l p ih =>
    obtain ⟨vl,vp⟩ := forall_mem_cons.mp hv
    obtain ⟨pl,pp⟩ := forall_mem_cons.mp hp
    obtain ⟨sl,sp⟩ := forall_mem_cons.mp hs
    obtain ⟨al,ap⟩ := forall_mem_cons.mp ((all_iff _ _ _).mp ha)
    rw [allAtMost,Bool.and_eq_true]
    exact ⟨decide_eq_true (single s i l vl pl sl al),ih vp pp sp ((all_iff _ _ _).mpr ap)⟩

theorem full_length (p : Allocation) (hp : ∀ l ∈ p, Proper lab l) :
    (flatten p).length = 3*p.length := by
  induction p with
  | nil => rfl
  | cons l p ih =>
    obtain ⟨hl,hr⟩ := forall_mem_cons.mp hp
    rw [flatten,length_append,hl.1,ih hr,length_cons]
    omega

theorem minimum : FiftyEightLowerTarget := by
  intro p q h
  by_contra! hc
  obtain ⟨hlen,hlen',hv,ha,hb⟩ := h
  have hl : (p++q).length = 58 := by rw [length_append,hlen,hlen']
  have v := List.all_eq_true.mp hv
  have sh : ∀ l ∈ p++q, Shape lab l := by
    intro l hh
    have hvt := v l hh
    rcases mem_append.mp hh with hp|hq
    · exact shape l true hvt ((all_iff _ _ _).mp ha l hp)
    · exact shape l false hvt ((all_iff _ _ _).mp hb l hq)
  obtain ⟨r,hr,hd,hp,hrl⟩ := retain lab 58 (p++q) hl hv
    (fun _ hg => ⟨(info hg).2.1,(info hg).2.2.1⟩) label_total sh
  have hz : copyCost (3*58) (p++q) = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hc)
  rw [hz] at hrl
  have he := hr.eq_of_length_le (by omega)
  subst r
  have part : (flatten (p++q)).Perm (List.range 174) := by
    apply (hd.subperm (fun _ hg => mem_range.mpr (flat_valid hv _ hg))).perm_of_length_le
    rw [length_range,full_length _ hp,hl]
  obtain ⟨s,hs⟩ := safe_side _ hd v hp
  have left := total_cap s true p (fun _ h => v _ (mem_append_left q h))
    (fun _ h => hp _ (mem_append_left q h)) (fun _ h => hs _ (mem_append_left q h)) ha
  have right := total_cap s false q (fun _ h => v _ (mem_append_right p h))
    (fun _ h => hp _ (mem_append_right p h)) (fun _ h => hs _ (mem_append_right p h)) hb
  apply dual_obstruction (dual s) 174 p q _ _ part left right
  have ht : worth (dual s) (range 174) = 30 := by
    cases s
    · exact weight2_total
    · exact weight1_total
  rw [ht,hlen,hlen']
  cases s <;> decide

end MMS.Finite
