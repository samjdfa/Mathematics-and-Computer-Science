import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Tauto

open scoped BigOperators

namespace MMS.Ordered

variable {A C W : Type*} [Fintype A] [Fintype C] [DecidableEq C] [LinearOrder W]

abbrev Allocation (A C : Type*) := A → Finset C

noncomputable def recipients (b : Allocation A C) (c : C) : Finset A := by
  classical
  exact Finset.univ.filter (fun a => c ∈ b a)

noncomputable def copies (b : Allocation A C) : ℕ :=
  ∑ c : C, ((recipients b c).card - 1)

def compare (v : A → C → W) (x y : C) : A → C → W := fun a c =>
  if c = x then max (v a x) (v a y)
  else if c = y then min (v a x) (v a y)
  else v a c

def run (v : A → C → W) (s : List (C × C)) : A → C → W :=
  s.foldl (fun w p => compare w p.1 p.2) v

/-- An injective correspondence between each agent's promised and
delivered goods, preserving both copy measures. -/
structure Lift (v w : A → C → W) (p b : Allocation A C) where
  deliver : A → C ≃ C
  bundles : ∀ a, b a = (p a).map (deliver a).toEmbedding
  values : ∀ a c, c ∈ p a → w a c ≤ v a (deliver a c)
  cost : copies b ≤ copies p
  cap : ∀ k, (∀ c, (recipients p c).card ≤ k) → ∀ c, (recipients b c).card ≤ k

private theorem copies_two_columns (p b : Allocation A C) {x y : C} (hxy : x ≠ y)
    (hrest : ∀ c, c ≠ x → c ≠ y → recipients b c = recipients p c)
    (hmin : min (recipients p x).card (recipients p y).card ≤ (recipients b x).card)
    (hmax : (recipients b x).card ≤ max (recipients p x).card (recipients p y).card)
    (htotal : (recipients b x).card + (recipients b y).card =
      (recipients p x).card + (recipients p y).card) : copies b ≤ copies p := by
  classical
  let s := ((Finset.univ : Finset C).erase x).erase y
  have split (a : Allocation A C) : copies a =
      (∑ c ∈ s, ((recipients a c).card - 1)) +
        ((recipients a y).card - 1) + ((recipients a x).card - 1) := by
    let f := fun c => (recipients a c).card - 1
    change (∑ c : C, f c) = (∑ c ∈ s, f c) + f y + f x
    calc
      _ = (∑ c ∈ (Finset.univ : Finset C).erase x, f c) + f x :=
        (Finset.sum_erase_add (Finset.univ : Finset C) f (Finset.mem_univ x)).symm
      _ = _ := by
        have hy : y ∈ (Finset.univ : Finset C).erase x :=
          Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
        exact congrArg (fun n => n + f x)
          (Finset.sum_erase_add ((Finset.univ : Finset C).erase x) f hy).symm
  have heq : (∑ c ∈ s, ((recipients b c).card - 1)) =
      ∑ c ∈ s, ((recipients p c).card - 1) := by
    apply Finset.sum_congr rfl
    intro c hc
    simp only [s, Finset.mem_erase, Finset.mem_univ, and_true] at hc
    rw [hrest c hc.2 hc.1]
  rw [split b, split p, heq]
  by_cases h : (recipients p x).card ≤ (recipients p y).card
  · rw [min_eq_left h] at hmin
    rw [max_eq_right h] at hmax
    omega
  · have h' := le_of_not_ge h
    rw [min_eq_right h'] at hmin
    rw [max_eq_left h'] at hmax
    omega

/-- The low-entry agents can be selected by taking a prefix of the
available list. No search among subsets is needed. -/
theorem quota_prefix {T : Type*} [DecidableEq T] (Q : Finset T) (k : ℕ)
    (hk : k ≤ Q.card) :
    (Q.toList.take k).toFinset ⊆ Q ∧ (Q.toList.take k).toFinset.card = k := by
  have hs := List.take_sublist k Q.toList
  have hn := Q.nodup_toList.sublist hs
  refine ⟨fun _ ha => Finset.mem_toList.mp (hs.subset
    (List.mem_toFinset.mp ha)),?_⟩
  rw [List.toFinset_card_of_nodup hn,List.length_take,Finset.length_toList,min_eq_left hk]

/-- Undo one comparison. The agents retaining both columns can
exchange the promises within their bundles. Among the agents owed
only the larger entry, first count how many prefer the left column.
Agents owed only the smaller entry can fill either column. -/
theorem undo_compare (v : A → C → W) (x y : C) (hxy : x ≠ y)
    (p : Allocation A C) : ∃ b, Nonempty (Lift v (compare v x y) p b) := by
  classical
  let T := (recipients p x).filter (fun a => y ∈ p a)
  let P := (recipients p x).filter (fun a => y ∉ p a)
  let Q := (recipients p y).filter (fun a => x ∉ p a)
  let L := P.filter (fun a => v a y ≤ v a x)
  have hL : L ⊆ P := Finset.filter_subset _ _
  let k := min Q.card (P.card - L.card)
  let J := (Q.toList.take k).toFinset
  obtain ⟨hJ,hJcard⟩ := quota_prefix Q k (min_le_left _ _)
  let delivery (a : A) : C ≃ C :=
    if (x ∈ p a ∧ v a x < v a y) ∨ a ∈ J then Equiv.swap x y else Equiv.refl C
  let b : Allocation A C := fun a => (p a).map (delivery a).toEmbedding
  have ht (a : A) : a ∈ T ↔ x ∈ p a ∧ y ∈ p a := by
    simp [T, recipients]
  have hp (a : A) : a ∈ P ↔ x ∈ p a ∧ y ∉ p a := by
    simp [P, recipients]
  have hq (a : A) : a ∈ Q ↔ y ∈ p a ∧ x ∉ p a := by
    simp [Q, recipients]
  have hl (a : A) : a ∈ L ↔ (x ∈ p a ∧ y ∉ p a) ∧ v a y ≤ v a x := by
    simp [L, hp]
  have hj (a : A) (ha : a ∈ J) : y ∈ p a ∧ x ∉ p a := (hq a).mp (hJ ha)
  have hx : recipients p x = T ∪ P := by
    ext a
    simp only [recipients, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, ht, hp]
    tauto
  have hy : recipients p y = T ∪ Q := by
    ext a
    simp only [recipients, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, ht, hq]
    tauto
  have memDelivery (a : A) (c : C) : delivery a c ∈ b a ↔ c ∈ p a := by
    constructor
    · intro hm
      obtain ⟨d, hd, he⟩ := Finset.mem_map.mp hm
      have hdc : d = c := (delivery a).injective he
      simpa only [hdc] using hd
    · intro hm
      exact Finset.mem_map.mpr ⟨c, hm, rfl⟩
  have hx' : recipients b x = T ∪ (L ∪ J) := by
    ext a
    simp only [recipients, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, ht, hl]
    by_cases h : (x ∈ p a ∧ v a x < v a y) ∨ a ∈ J
    · have hmem : x ∈ b a ↔ y ∈ p a := by
        have he : delivery a y = x := by simp [delivery, h]
        simpa only [he] using memDelivery a y
      rw [hmem]
      rcases h with ⟨hax, hv⟩ | hj'
      · have hn : a ∉ J := fun ha => (hj a ha).2 hax
        simp [hax, hn, not_le_of_gt hv]
      · simp [(hj a hj').1, hj']
    · have hmem : x ∈ b a ↔ x ∈ p a := by
        have he : delivery a x = x := by simp [delivery, h]
        simpa only [he] using memDelivery a x
      rw [hmem]
      push_neg at h
      by_cases hax : x ∈ p a
      · simp [hax, h.1 hax, h.2] <;> tauto
      · simp [hax, h.2]
  have hy' : recipients b y = T ∪ ((P \ L) ∪ (Q \ J)) := by
    ext a
    simp only [recipients, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_sdiff, ht, hp, hq, hl]
    by_cases h : (x ∈ p a ∧ v a x < v a y) ∨ a ∈ J
    · have hmem : y ∈ b a ↔ x ∈ p a := by
        have he : delivery a x = y := by simp [delivery, h]
        simpa only [he] using memDelivery a x
      rw [hmem]
      rcases h with ⟨hax, hv⟩ | hj'
      · simp [hax, not_le_of_gt hv] <;> tauto
      · simp [(hj a hj').2, hj']
    · have hmem : y ∈ b a ↔ y ∈ p a := by
        have he : delivery a y = y := by simp [delivery, h]
        simpa only [he] using memDelivery a y
      rw [hmem]
      push_neg at h
      by_cases hax : x ∈ p a
      · simp [hax, h.1 hax]
      · simp [hax, h.2]
  have disTP : Disjoint T P := Finset.disjoint_left.mpr
    (fun a ha hb => ((hp a).mp hb).2 ((ht a).mp ha).2)
  have disTQ : Disjoint T Q := Finset.disjoint_left.mpr
    (fun a ha hb => ((hq a).mp hb).2 ((ht a).mp ha).1)
  have disPQ : Disjoint P Q := Finset.disjoint_left.mpr
    (fun a ha hb => ((hq a).mp hb).2 ((hp a).mp ha).1)
  have hpx : (recipients p x).card = T.card + P.card := by
    rw [hx, Finset.card_union_of_disjoint disTP]
  have hpy : (recipients p y).card = T.card + Q.card := by
    rw [hy, Finset.card_union_of_disjoint disTQ]
  have disUnion {S U V : Finset A} (hU : Disjoint S U) (hV : Disjoint S V) :
      Disjoint S (U ∪ V) := by
    apply Finset.disjoint_left.mpr
    intro a ha hu
    rcases Finset.mem_union.mp hu with hm | hm
    · exact Finset.disjoint_left.mp hU ha hm
    · exact Finset.disjoint_left.mp hV ha hm
  have hbx : (recipients b x).card = T.card + (L.card + J.card) := by
    rw [hx', Finset.card_union_of_disjoint (disUnion (disTP.mono_right hL) (disTQ.mono_right hJ)), Finset.card_union_of_disjoint (disPQ.mono hL hJ)]
  have sp : P \ L ⊆ P := Finset.sdiff_subset
  have sq : Q \ J ⊆ Q := Finset.sdiff_subset
  have hby : (recipients b y).card = T.card + ((P.card - L.card) + (Q.card - J.card)) := by
    rw [hy', Finset.card_union_of_disjoint (disUnion (disTP.mono_right sp) (disTQ.mono_right sq)), Finset.card_union_of_disjoint (disPQ.mono sp sq),
      Finset.card_sdiff hL, Finset.card_sdiff hJ]
  have ha := Finset.card_le_card hL
  have hjn := Finset.card_le_card hJ
  have hmin : min (recipients p x).card (recipients p y).card ≤ (recipients b x).card := by
    rw [hpx, hpy, hbx, hJcard]
    omega
  have hmax : (recipients b x).card ≤ max (recipients p x).card (recipients p y).card := by
    rw [hpx, hpy, hbx, hJcard]
    omega
  have htotal : (recipients b x).card + (recipients b y).card =
      (recipients p x).card + (recipients p y).card := by
    have hjle : J.card ≤ Q.card := Finset.card_le_card hJ
    rw [hpx, hpy, hbx, hby]
    calc
      _ = (T.card + (P.card - L.card + L.card)) + (T.card + (Q.card - J.card + J.card)) := by ac_rfl
      _ = _ := by rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hjle]
  have hrest (c : C) (hcx : c ≠ x) (hcy : c ≠ y) : recipients b c = recipients p c := by
    apply Finset.ext
    intro a
    simp only [recipients, Finset.mem_filter, Finset.mem_univ, true_and]
    have hfix : delivery a c = c := by
      unfold delivery
      split <;> simp [Equiv.swap_apply_of_ne_of_ne, hcx, hcy]
    simpa only [hfix] using memDelivery a c
  refine ⟨b, ⟨delivery, fun _ => rfl, ?_, copies_two_columns p b hxy hrest hmin hmax htotal, ?_⟩⟩
  · intro a c hc
    have hcJ (ha : a ∈ J) := hj a ha
    by_cases h : (x ∈ p a ∧ v a x < v a y) ∨ a ∈ J
    · rcases eq_or_ne c x with he | hcx
      · subst c
        have hv : v a x < v a y := h.elim (fun h => h.2) (fun h => ((hcJ h).2 hc).elim)
        simp [compare, delivery, h, max_eq_right hv.le]
      · rcases eq_or_ne c y with he | hcy
        · subst c
          simp [compare, delivery, h, hxy.symm, min_le_left]
        · simp [compare, delivery, h, hcx, hcy, Equiv.swap_apply_of_ne_of_ne]
    · rcases eq_or_ne c x with he | hcx
      · subst c
        have hv : v a y ≤ v a x := le_of_not_gt (fun hv => h (Or.inl ⟨hc, hv⟩))
        simp [compare, delivery, h, max_eq_left hv]
      · rcases eq_or_ne c y with he | hcy
        · subst c
          simp [compare, delivery, h, hxy.symm, min_le_right]
        · simp [compare, delivery, h, hcx, hcy]
  · intro k hk c
    rcases eq_or_ne c x with he | hcx
    · subst c
      exact hmax.trans (max_le (hk x) (hk y))
    · rcases eq_or_ne c y with he | hcy
      · subst c
        have hxk := hk x
        have hyk := hk y
        omega
      · simpa only [hrest c hcx hcy] using hk c

/-- Undo a fixed list of comparisons, carrying the correspondence
for every promise all the way back to its original column. -/
theorem undo_schedule (v : A → C → W) (s : List (C × C))
    (hs : ∀ p ∈ s, p.1 ≠ p.2) (p : Allocation A C) :
    ∃ b, Nonempty (Lift v (run v s) p b) := by
  induction s generalizing v with
  | nil =>
    exact ⟨p, ⟨fun _ => Equiv.refl C, by simp, fun _ _ _ => le_rfl, le_rfl, fun _ h => h⟩⟩
  | cons c cs ih =>
    obtain ⟨a, ⟨l⟩⟩ := ih (compare v c.1 c.2) (fun d hd => hs d (List.mem_cons_of_mem _ hd))
    obtain ⟨b, ⟨r⟩⟩ := undo_compare v c.1 c.2 (hs c (by simp)) a
    refine ⟨b, ⟨fun i => (l.deliver i).trans (r.deliver i), ?_, ?_,
      r.cost.trans l.cost, fun k hk => r.cap k (l.cap k hk)⟩⟩
    · intro i
      rw [r.bundles i, l.bundles i, Finset.map_map]
      rfl
    · intro i d hd
      exact (l.values i d hd).trans
        (r.values i (l.deliver i d) (by rw [l.bundles i]; exact Finset.mem_map.mpr ⟨d,hd,rfl⟩))

/-- A fixed comparison schedule. Sweep a pivot across all remaining
columns to place their largest entry at the pivot, then repeat. -/
def sortingSchedule : List C → List (C × C)
  | [] => []
  | x :: xs => xs.map (fun y => (x,y)) ++ sortingSchedule xs

private theorem run_append (v : A → C → W) (s t : List (C × C)) :
    run v (s ++ t) = run (run v s) t := List.foldl_append

private theorem run_fixed (v : A → C → W) (s : List (C × C)) (a : A) {x : C}
    (h : ∀ p ∈ s, x ≠ p.1 ∧ x ≠ p.2) : run v s a x = v a x := by
  induction s generalizing v with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p (by simp)
    change run (compare v p.1 p.2) ps a x = v a x
    rw [ih _ (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    simp [compare, hp.1, hp.2]

private theorem run_bounded (v : A → C → W) (s : List (C × C)) (a : A)
    (S : List C) (w : W) (hs : ∀ p ∈ s, p.1 ∈ S ∧ p.2 ∈ S)
    (hv : ∀ c ∈ S, v a c ≤ w) :
    ∀ c ∈ S, run v s a c ≤ w := by
  induction s generalizing v with
  | nil => exact hv
  | cons p ps ih =>
    have hp := hs p (by simp)
    change ∀ c ∈ S, run (compare v p.1 p.2) ps a c ≤ w
    refine ih _ (fun b hb => hs b (List.mem_cons_of_mem _ hb)) ?_
    intro c hc
    unfold compare
    split
    · exact max_le (hv _ hp.1) (hv _ hp.2)
    · split
      · exact le_trans (min_le_left _ _) (hv _ hp.1)
      · exact hv c hc

private theorem schedule_columns (xs : List C) :
    ∀ p ∈ sortingSchedule xs, p.1 ∈ xs ∧ p.2 ∈ xs := by
  induction xs with
  | nil => simp [sortingSchedule]
  | cons x xs ih =>
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
      exact ⟨by simp, List.mem_cons_of_mem _ hy⟩
    · obtain ⟨h₁,h₂⟩ := ih p hp
      exact ⟨List.mem_cons_of_mem _ h₁, List.mem_cons_of_mem _ h₂⟩

theorem schedule_distinct (xs : List C) (hn : xs.Nodup) :
    ∀ p ∈ sortingSchedule xs, p.1 ≠ p.2 := by
  induction xs with
  | nil => simp [sortingSchedule]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
      change x ≠ y
      intro he
      subst y
      exact hx hy
    · exact ih hxs p hp

private theorem sweep_pivot (v : A → C → W) (a : A) (x : C) (xs : List C)
    (hn : (x :: xs).Nodup) :
    let w := run v (xs.map (fun y => (x,y)))
    v a x ≤ w a x ∧ ∀ y ∈ xs, w a y ≤ w a x := by
  induction xs generalizing v with
  | nil => simp [run]
  | cons y ys ih =>
    obtain ⟨hx, hys⟩ := List.nodup_cons.mp hn
    obtain ⟨hy, htail⟩ := List.nodup_cons.mp hys
    have hxy : x ≠ y := fun h => hx (by simp [h])
    let u := compare v x y
    let s := ys.map (fun z => (x,z))
    have hu : u a x = max (v a x) (v a y) := by simp [u, compare]
    have hv : u a y = min (v a x) (v a y) := by simp [u, compare, hxy.symm]
    have hub := ih u (List.nodup_cons.mpr ⟨fun hm => hx (List.mem_cons_of_mem _ hm),htail⟩)
    change u a x ≤ run u s a x ∧ _ at hub
    change v a x ≤ run u s a x ∧ ∀ z ∈ y :: ys, run u s a z ≤ run u s a x
    refine ⟨?_, ?_⟩
    · exact (show v a x ≤ u a x by rw [hu]; exact le_max_left _ _).trans hub.1
    · intro z hz
      rcases List.mem_cons.mp hz with he | hz
      · subst z
        have hy' := run_fixed u s a (x := y) (by
          intro p hp
          obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
          exact ⟨hxy.symm,fun he => hy (he.symm ▸ hc)⟩)
        rw [hy', hv]
        exact ((min_le_left _ _).trans (show v a x ≤ u a x by rw [hu]; exact le_max_left _ _)).trans hub.1
      · exact hub.2 z hz

theorem schedule_sorted (v : A → C → W) (xs : List C) (hn : xs.Nodup) (a : A) :
    xs.Pairwise (fun i j => run v (sortingSchedule xs) a j ≤ run v (sortingSchedule xs) a i) := by
  induction xs generalizing v with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    let w := run v (xs.map (fun y => (x,y)))
    have hw := (sweep_pivot v a x xs hn).2
    have hfix : run w (sortingSchedule xs) a x = w a x :=
      run_fixed w _ a (fun p hp => by
        obtain ⟨h₁,h₂⟩ := schedule_columns xs p hp
        exact ⟨fun h => hx (h.symm ▸ h₁), fun h => hx (h.symm ▸ h₂)⟩)
    rw [sortingSchedule, run_append]
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih w hxs⟩
    intro y hy
    rw [show run w (sortingSchedule xs) a x = w a x from hfix]
    exact run_bounded w _ a xs (w a x) (schedule_columns xs) hw y hy

/-- The ordered instance on the chosen list of columns can be lifted
with both copy bounds and the bundlewise correspondence. -/
theorem lift_ordered (v : A → C → W) (xs : List C) (hn : xs.Nodup)
    (p : Allocation A C) :
    ∃ b, Nonempty (Lift v (run v (sortingSchedule xs)) p b) ∧
      ∀ a, xs.Pairwise (fun i j => run v (sortingSchedule xs) a j ≤
        run v (sortingSchedule xs) a i) := by
  obtain ⟨b, hb⟩ := undo_schedule v _ (schedule_distinct xs hn) p
  exact ⟨b, hb, schedule_sorted v xs hn⟩

end MMS.Ordered
